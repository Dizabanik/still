#include "still/mir_build.h"
#include "still/diagnostics.h"
#include "still/lexer.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint32_t resolve_src_line(int raw_line) {
    if (raw_line <= 0) return 0;
    const char *file = NULL;
    int mapped = raw_line;
    still_diag_location(raw_line, &file, &mapped);
    return mapped > 0 ? (uint32_t)mapped : (uint32_t)raw_line;
}

typedef struct LocalBind {
    const char *name;
    uint32_t local_id;
    uint32_t scope_depth;
    struct LocalBind *next;
} LocalBind;

typedef struct ErrDeferEntry {
    ASTNode *stmt;
    uint32_t scope_depth;
    struct ErrDeferEntry *next;
} ErrDeferEntry;

typedef struct {
    Arena *arena;
    MirModule *mod;
    MirFunc *fn;
    uint32_t cur_bb;
    uint32_t break_bb;
    uint32_t continue_bb;
    uint32_t loop_scope_depth;
    uint32_t scope_depth;
    int has_loop;
    int in_unsafe;
    int in_errdefer;
    LocalBind *binds;
    ErrDeferEntry *errdefers;
    MirDiagList *diags;
    uint32_t temp_seq;
} BuildCtx;

static MirType *lower_type(MirModule *m, const Type *t) {
    if (!t) return mir_type_prim(m, MIR_TY_I32);
    MirType *res = NULL;
    switch (t->kind) {
    case TYPE_VOID:   res = mir_type_prim(m, MIR_TY_VOID); break;
    case TYPE_BOOL:   res = mir_type_prim(m, MIR_TY_BOOL); break;
    case TYPE_CHAR:   res = mir_type_prim(m, MIR_TY_CHAR); break;
    case TYPE_I8:     res = mir_type_prim(m, MIR_TY_I8); break;
    case TYPE_I16:    res = mir_type_prim(m, MIR_TY_I16); break;
    case TYPE_I32:    res = mir_type_prim(m, MIR_TY_I32); break;
    case TYPE_I64:    res = mir_type_prim(m, MIR_TY_I64); break;
    case TYPE_U8:     res = mir_type_prim(m, MIR_TY_U8); break;
    case TYPE_U16:    res = mir_type_prim(m, MIR_TY_U16); break;
    case TYPE_U32:    res = mir_type_prim(m, MIR_TY_U32); break;
    case TYPE_U64:    res = mir_type_prim(m, MIR_TY_U64); break;
    case TYPE_F16:
    case TYPE_BF16:
    case TYPE_F32:    res = mir_type_prim(m, MIR_TY_F32); break;
    case TYPE_F64:    res = mir_type_prim(m, MIR_TY_F64); break;
    case TYPE_OWNER:  res = mir_type_owner(m, lower_type(m, t->inner)); break;
    case TYPE_HEAP:   res = mir_type_heap(m, lower_type(m, t->inner)); break;
    case TYPE_SHARED: res = mir_type_shared(m, lower_type(m, t->inner), 0); break;
    case TYPE_ATOMIC_SHARED: res = mir_type_shared(m, lower_type(m, t->inner), 1); break;
    case TYPE_VEC:    res = mir_type_vec(m, lower_type(m, t->inner)); break;
    case TYPE_REF:
        res = mir_type_view_ref(m, t->origin_access == 2 ? MIR_ORIGIN_MUT : MIR_ORIGIN_READ,
                                lower_type(m, t->inner));
        break;
    case TYPE_SLICE:
        res = mir_type_view_slice(m, t->origin_access == 2 ? MIR_ORIGIN_MUT : MIR_ORIGIN_READ,
                                  lower_type(m, t->inner));
        break;
    case TYPE_ARRAY:
        res = mir_type_array(m, lower_type(m, t->inner),
                             t->array_len > 0 ? (uint64_t)t->array_len : 0);
        break;
    case TYPE_OPTION: res = mir_type_option(m, lower_type(m, t->inner)); break;
    case TYPE_RESULT: res = mir_type_result(m, lower_type(m, t->inner), lower_type(m, t->error)); break;
    case TYPE_PTR:
    case TYPE_AMP:
        if (t->borrowed)
            res = mir_type_view_ref(m, MIR_ORIGIN_MUT, lower_type(m, t->inner));
        else
            res = mir_type_prim(m, MIR_TY_RAW_PTR);
        break;
    case TYPE_STRUCT:
    case TYPE_ALIAS: {
        MirStruct *s = t->name ? mir_find_struct(m, t->name) : NULL;
        res = mir_type_struct(m, t->name ? t->name : "anon", s ? s->is_view : 0);
        break;
    }
    case TYPE_ENUM:
        res = mir_type_prim(m, MIR_TY_ENUM);
        res->name = t->name ? arena_strdup(m->arena, t->name) : "enum";
        break;
    case TYPE_CALLBACK: {
        uint32_t cnt = (t->arguments && t->argument_count > 0) ? (uint32_t)t->argument_count : 0;
        MirCallbackParam *ps = cnt ? arena_alloc(m->arena, sizeof(*ps) * cnt) : NULL;
        for (uint32_t i = 0; i < cnt; ++i) {
            ps[i].type = lower_type(m, t->arguments[i]);
            ps[i].mode = (t->arguments[i] && t->arguments[i]->borrowed) ? MIR_MODE_MUT : MIR_MODE_COPY;
        }
        res = mir_type_callback(m, ps, cnt, lower_type(m, t->inner), NULL, 0);
        break;
    }
    default:
        res = mir_type_prim(m, MIR_TY_I64);
        break;
    }
    if (res && t->is_secret) res->is_secret = 1;
    return res;
}

static void mir_record_build_error(MirModule *m, MirDiagCode code, uint32_t line,
                                   const char *fn_name, const char *msg) {
    if (!m || m->has_build_error) return;
    m->has_build_error = 1;
    m->build_err_code = code;
    m->build_err_line = line;
    m->build_err_fn = fn_name ? arena_strdup(m->arena, fn_name) : "<module>";
    m->build_err_msg = msg ? arena_strdup(m->arena, msg) : "MIR build error";
}

static const MirGlobal *mir_find_global(const MirModule *m, const char *name) {
    if (!m || !name) return NULL;
    for (const MirGlobal *g = m->globals; g; g = g->next)
        if (!strcmp(g->name, name)) return g;
    return NULL;
}

static uint32_t lookup_local(BuildCtx *ctx, const char *name) {
    if (!name) return MIR_NO_LOCAL;
    for (LocalBind *b = ctx->binds; b; b = b->next) {
        if (!strcmp(b->name, name)) return b->local_id;
    }
    return MIR_NO_LOCAL;
}

static uint32_t lookup_or_bind_global(BuildCtx *ctx, const char *name, uint32_t line) {
    uint32_t id = lookup_local(ctx, name);
    if (id != MIR_NO_LOCAL) return id;
    const MirGlobal *g = mir_find_global(ctx->mod, name);
    if (!g) return MIR_NO_LOCAL;
    id = mir_add_local(ctx->mod, ctx->fn, g->name, g->type, 0, MIR_MODE_COPY, (int)line);
    ctx->fn->locals[id].is_global = 1;
    LocalBind *b = arena_alloc(ctx->arena, sizeof(*b));
    b->name = arena_strdup(ctx->arena, g->name);
    b->local_id = id;
    b->scope_depth = 0;
    b->next = ctx->binds;
    ctx->binds = b;
    return id;
}

static void bind_local(BuildCtx *ctx, const char *name, uint32_t id) {
    LocalBind *b = arena_alloc(ctx->arena, sizeof(*b));
    b->name = arena_strdup(ctx->arena, name);
    b->local_id = id;
    b->scope_depth = ctx->scope_depth;
    b->next = ctx->binds;
    ctx->binds = b;
}

static void emit_scope_drops_down_to(BuildCtx *ctx, uint32_t min_depth, uint32_t line) {
    for (LocalBind *b = ctx->binds; b && b->scope_depth >= min_depth; b = b->next) {
        uint32_t id = b->local_id;
        if (id >= ctx->fn->local_count) continue;
        const MirLocal *l = &ctx->fn->locals[id];
        if (l->is_param || l->is_global || l->is_ghost) continue;
        /* Emit END_SCOPE for heap-owning locals, views, and scoped `mut` borrows
         * (so origin locks and suspended outer `mut` bindings are released). */
        if (!mir_type_has_heap_drop(ctx->mod, l->type) &&
            !mir_type_is_unique(ctx->mod, l->type) &&
            !mir_type_is_view(ctx->mod, l->type))
            continue;
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_END_SCOPE, .line = line, .dst_local = id
        });
    }
}

static void lower_stmt(BuildCtx *ctx, ASTNode *n);

static void emit_errdefers_lifo(BuildCtx *ctx) {
    if (ctx->in_errdefer || !ctx->errdefers) return;
    ctx->in_errdefer = 1;
    for (ErrDeferEntry *e = ctx->errdefers; e; e = e->next) {
        lower_stmt(ctx, e->stmt);
        if (ctx->fn->blocks[ctx->cur_bb].term.kind != MIR_TERM_NONE) break;
    }
    ctx->in_errdefer = 0;
}

static uint32_t new_temp(BuildCtx *ctx, MirType *type, uint32_t line) {
    char name[32];
    snprintf(name, sizeof(name), "_t%u", ctx->temp_seq++);
    uint32_t id = mir_add_local(ctx->mod, ctx->fn, name, type, 0, MIR_MODE_COPY, (int)line);
    ctx->fn->locals[id].is_temp = 1;
    return id;
}

static int field_index_of(const MirModule *m, const MirType *base, const char *field) {
    if (!base || !field || base->kind != MIR_TY_STRUCT) return -1;
    const MirStruct *s = mir_find_struct(m, base->name);
    if (!s) return -1;
    for (uint32_t i = 0; i < s->field_count; ++i) {
        if (!strcmp(s->fields[i].name, field)) return (int)i;
    }
    return -1;
}

static int tok_to_subop(int op, int *is_cmp, int *is_wrap) {
    *is_cmp = 0;
    *is_wrap = 0;
    switch (op) {
    case TOK_PLUS:    return MIR_BIN_ADD;
    case TOK_MINUS:   return MIR_BIN_SUB;
    case TOK_STAR:    return MIR_BIN_MUL;
    case TOK_SLASH:   return MIR_BIN_DIV;
    case TOK_PERCENT: return MIR_BIN_MOD;
    case TOK_AMP:     *is_wrap = 1; return MIR_BIN_AND;
    case TOK_PIPE:    *is_wrap = 1; return MIR_BIN_OR;
    case TOK_CARET:   *is_wrap = 1; return MIR_BIN_XOR;
    case TOK_SHL:     *is_wrap = 1; return MIR_BIN_SHL;
    case TOK_SHR:     *is_wrap = 1; return MIR_BIN_SHR;
    case TOK_ISEQ:    *is_cmp = 1; return MIR_CMP_EQ;
    case TOK_NOTEQ:   *is_cmp = 1; return MIR_CMP_NE;
    case TOK_LANGLE:  *is_cmp = 1; return MIR_CMP_LT;
    case TOK_LEQ:     *is_cmp = 1; return MIR_CMP_LE;
    case TOK_RANGLE:  *is_cmp = 1; return MIR_CMP_GT;
    case TOK_REQ:     *is_cmp = 1; return MIR_CMP_GE;
    default:          return MIR_BIN_ADD;
    }
}

static int lower_path(BuildCtx *ctx, ASTNode *n, MirPath *out_path);
static uint32_t lower_expr(BuildCtx *ctx, ASTNode *n);
static void lower_stmt(BuildCtx *ctx, ASTNode *n);

static MirSymExpr lower_sym_index(BuildCtx *ctx, ASTNode *idx) {
    if (!idx) return mir_sym_unknown();
    if (idx->type == NODE_LITERAL) return mir_sym_const((int64_t)idx->data.literal.i64_val);
    if (idx->type == NODE_VAR_REF) {
        uint32_t id = lookup_local(ctx, idx->data.var_ref.name);
        if (id != MIR_NO_LOCAL) return mir_sym_local(id);
    }
    if (idx->type == NODE_BINARY_OP && idx->data.bin_op.op == TOK_PLUS &&
        idx->data.bin_op.left && idx->data.bin_op.right &&
        idx->data.bin_op.right->type == NODE_LITERAL) {
        MirSymExpr *lhs = arena_alloc(ctx->arena, sizeof(*lhs));
        *lhs = lower_sym_index(ctx, idx->data.bin_op.left);
        if (lhs->kind == MIR_SYM_LOCAL)
            return mir_sym_affine(lhs->local_id, 1, (int64_t)idx->data.bin_op.right->data.literal.i64_val);
        return (MirSymExpr){ .kind = MIR_SYM_ADD_CONST, .lhs = lhs,
                             .value = (int64_t)idx->data.bin_op.right->data.literal.i64_val };
    }
    uint32_t id = lower_expr(ctx, idx);
    return id != MIR_NO_LOCAL ? mir_sym_local(id) : mir_sym_unknown();
}

static int lower_path(BuildCtx *ctx, ASTNode *n, MirPath *out_path) {
    if (!n) return 0;
    if (n->type == NODE_VAR_REF) {
        uint32_t line = resolve_src_line(n->line);
        uint32_t id = lookup_or_bind_global(ctx, n->data.var_ref.name, line);
        if (id == MIR_NO_LOCAL) return 0;
        *out_path = mir_path_local(id);
        return 1;
    }
    if (n->type == NODE_MEMBER_ACCESS) {
        MirPath base;
        if (!lower_path(ctx, n->data.member_access.object, &base)) return 0;
        const MirType *bt = ctx->fn->locals[base.root_local].type;
        int fi = field_index_of(ctx->mod, bt, n->data.member_access.member);
        if (fi < 0) fi = 0;
        *out_path = mir_path_field(ctx->arena, base, (uint32_t)fi);
        return 1;
    }
    if (n->type == NODE_INDEX) {
        MirPath base;
        if (!lower_path(ctx, n->data.index.object, &base)) return 0;
        MirSymExpr sym = lower_sym_index(ctx, n->data.index.index);
        *out_path = mir_path_index(ctx->arena, base, sym);
        return 1;
    }
    if (n->type == NODE_DEREF) {
        MirPath base;
        if (!lower_path(ctx, n->data.deref.expr, &base)) return 0;
        *out_path = mir_path_deref(ctx->arena, base);
        return 1;
    }
    return 0;
}

static MirFact *extract_cond_fact(BuildCtx *ctx, ASTNode *cond, int *negated) {
    *negated = 0;
    if (!cond || cond->type != NODE_BINARY_OP) return NULL;
    int op = cond->data.bin_op.op;
    MirFactKind fk;
    if (op == TOK_NOTEQ) fk = MIR_FACT_NE;
    else if (op == TOK_LANGLE) fk = MIR_FACT_LT;
    else if (op == TOK_LEQ) fk = MIR_FACT_LE;
    else return NULL;
    if (!cond->data.bin_op.left || !cond->data.bin_op.right) return NULL;
    if (cond->data.bin_op.left->type != NODE_VAR_REF ||
        (cond->data.bin_op.right->type != NODE_VAR_REF &&
         cond->data.bin_op.right->type != NODE_LITERAL)) return NULL;
    uint32_t lid = lookup_local(ctx, cond->data.bin_op.left->data.var_ref.name);
    if (lid == MIR_NO_LOCAL) return NULL;
    MirSymExpr rhs = (cond->data.bin_op.right->type == NODE_LITERAL)
                         ? mir_sym_const((int64_t)cond->data.bin_op.right->data.literal.i64_val)
                         : mir_sym_unknown();
    if (cond->data.bin_op.right->type == NODE_VAR_REF) {
        uint32_t rid = lookup_local(ctx, cond->data.bin_op.right->data.var_ref.name);
        if (rid == MIR_NO_LOCAL) return NULL;
        rhs = mir_sym_local(rid);
    }
    MirFact *f = arena_alloc(ctx->arena, sizeof(*f));
    *f = (MirFact){ .kind = fk, .lhs = mir_sym_local(lid), .rhs = rhs };
    return f;
}

static int node_writes_var(const ASTNode *n, const char *name) {
    if (!n || !name) return 0;
    switch (n->type) {
    case NODE_ASSIGN:
        if (n->data.assign.target && n->data.assign.target->type == NODE_VAR_REF &&
            !strcmp(n->data.assign.target->data.var_ref.name, name)) return 1;
        return node_writes_var(n->data.assign.value, name);
    case NODE_BLOCK:
    case NODE_UNSAFE_BLOCK:
    case NODE_UNCHECKED_BLOCK:
        for (const ASTNode *s = n->data.block.stmts; s; s = s->next)
            if (node_writes_var(s, name)) return 1;
        return 0;
    case NODE_IF:
        return node_writes_var(n->data.if_stmt.then_block, name) ||
               node_writes_var(n->data.if_stmt.else_block, name);
    case NODE_WHILE:
        return node_writes_var(n->data.while_stmt.body, name);
    case NODE_FOR:
        return node_writes_var(n->data.for_stmt.body, name) ||
               node_writes_var(n->data.for_stmt.step, name);
    case NODE_MATCH:
        for (const ASTNode *a = n->data.match_stmt.arms; a; a = a->next)
            if (node_writes_var(a->data.match_arm.body, name)) return 1;
        return 0;
    default:
        return 0;
    }
}

static MirType *mir_path_type(const BuildCtx *ctx, const MirPath *p) {
    if (!p || p->root_local >= ctx->fn->local_count) return NULL;
    MirType *t = ctx->fn->locals[p->root_local].type;
    for (uint32_t i = 0; i < p->proj_count && t; ++i) {
        if (p->projs[i].kind == MIR_PROJ_FIELD && t->kind == MIR_TY_STRUCT) {
            const MirStruct *s = mir_find_struct(ctx->mod, t->name);
            if (!s || p->projs[i].field_index >= s->field_count) return NULL;
            t = s->fields[p->projs[i].field_index].type;
        } else if (p->projs[i].kind == MIR_PROJ_INDEX || p->projs[i].kind == MIR_PROJ_DEREF) {
            t = t->inner;
        } else {
            return NULL;
        }
    }
    return t;
}

static uint32_t lower_expr_as(BuildCtx *ctx, ASTNode *n, MirType *expected_ty);
static uint32_t lower_expr(BuildCtx *ctx, ASTNode *n) {
    return lower_expr_as(ctx, n, NULL);
}

static uint32_t lower_expr_as_impl(BuildCtx *ctx, ASTNode *n, MirType *expected_ty);
static uint32_t lower_expr_as(BuildCtx *ctx, ASTNode *n, MirType *expected_ty) {
    if (!n) return MIR_NO_LOCAL;
    uint32_t saved_col = ctx->mod->cur_build_col;
    if (n->column > 0) ctx->mod->cur_build_col = (uint32_t)n->column;
    uint32_t r = lower_expr_as_impl(ctx, n, expected_ty);
    ctx->mod->cur_build_col = saved_col;
    return r;
}

static uint32_t lower_expr_as_impl(BuildCtx *ctx, ASTNode *n, MirType *expected_ty) {
    if (!n) return MIR_NO_LOCAL;
    uint32_t line = resolve_src_line(n->line);
    MirType *ty = n->data_type ? lower_type(ctx->mod, n->data_type)
                               : (expected_ty ? expected_ty : mir_type_prim(ctx->mod, MIR_TY_I32));

    switch (n->type) {
    case NODE_LITERAL: {
        uint32_t dst = new_temp(ctx, ty, line);
        MirInst in = { .op = MIR_OP_CONST_INT, .line = line, .dst_local = dst,
                       .int_imm = (int64_t)n->data.literal.i64_val };
        if (n->data_type && (n->data_type->kind == TYPE_F32 || n->data_type->kind == TYPE_F64)) {
            in.op = MIR_OP_CONST_FLOAT;
            in.float_imm = n->data.literal.f_val;
        } else if (n->data_type && n->data_type->kind == TYPE_BOOL) {
            in.op = MIR_OP_CONST_BOOL;
        }
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, in);
        return dst;
    }
    case NODE_STRING_LIT: {
        MirType *st = mir_type_view_slice(ctx->mod, MIR_ORIGIN_READ,
                                          mir_type_prim(ctx->mod, MIR_TY_U8));
        uint32_t dst = new_temp(ctx, st, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_CONST_NULL, .line = line, .dst_local = dst, .is_static_origin = 1
        });
        return dst;
    }
    case NODE_VAR_REF: {
        uint32_t id = lookup_or_bind_global(ctx, n->data.var_ref.name, line);
        if (id == MIR_NO_LOCAL) {
            id = mir_add_local(ctx->mod, ctx->fn, n->data.var_ref.name, ty, 0, MIR_MODE_COPY, (int)line);
            ctx->fn->locals[id].is_global = 1;
            bind_local(ctx, n->data.var_ref.name, id);
        }
        return id;
    }
    case NODE_STRUCT_LITERAL: {
        uint32_t dst = new_temp(ctx, ty, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_CONST_NULL, .line = line, .dst_local = dst, .is_static_origin = 1
        });
        uint32_t pos_idx = 0;
        for (StructInitItem *it = n->data.struct_lit.items; it; it = it->next) {
            if (it->spread_from) {
                uint32_t sp = lower_expr(ctx, it->spread_from);
                if (sp != MIR_NO_LOCAL) {
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = MIR_OP_ORIGIN_JOIN, .line = line, .dst_local = MIR_NO_LOCAL,
                        .has_dst_path = 1, .dst_path = mir_path_local(dst),
                        .has_src_path = 1, .src_path = mir_path_local(sp)
                    });
                }
                continue;
            }
            uint32_t val = lower_expr(ctx, it->value);
            if (val == MIR_NO_LOCAL) { pos_idx++; continue; }
            int fi = it->field_name ? field_index_of(ctx->mod, ty, it->field_name) : (int)pos_idx;
            if (fi < 0) fi = (int)pos_idx;
            pos_idx++;
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_field(ctx->arena, mir_path_local(dst), (uint32_t)fi),
                .has_src_path = 1, .src_path = mir_path_local(val)
            });
        }
        return dst;
    }
    case NODE_MEMBER_ACCESS:
    case NODE_INDEX:
    case NODE_DEREF: {
        MirPath p;
        if (!lower_path(ctx, n, &p)) {
            uint32_t obj = lower_expr(ctx, n->type == NODE_MEMBER_ACCESS ? n->data.member_access.object :
                                           n->type == NODE_INDEX ? n->data.index.object : n->data.deref.expr);
            if (obj == MIR_NO_LOCAL) return MIR_NO_LOCAL;
            p = mir_path_local(obj);
        }
        uint32_t dst = new_temp(ctx, ty, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = mir_type_is_view(ctx->mod, ty) ? MIR_OP_SUBVIEW : MIR_OP_LOAD,
            .line = line, .dst_local = dst, .has_src_path = 1, .src_path = p
        });
        return dst;
    }
    case NODE_SLICE_INDEX: {
        MirPath p;
        if (!lower_path(ctx, n->data.slice_index.object, &p)) {
            uint32_t obj = lower_expr(ctx, n->data.slice_index.object);
            if (obj == MIR_NO_LOCAL) return MIR_NO_LOCAL;
            p = mir_path_local(obj);
        }
        if (n->data.slice_index.start) (void)lower_expr(ctx, n->data.slice_index.start);
        if (n->data.slice_index.end) (void)lower_expr(ctx, n->data.slice_index.end);
        MirType *sty = (ty->kind == MIR_TY_VIEW_SLICE || ty->kind == MIR_TY_VIEW_REF)
                           ? ty
                           : mir_type_view_slice(ctx->mod, MIR_ORIGIN_READ,
                                                 mir_type_prim(ctx->mod, MIR_TY_U8));
        uint32_t dst = new_temp(ctx, sty, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_SUBVIEW, .line = line, .dst_local = dst,
            .has_src_path = 1, .src_path = p
        });
        return dst;
    }
    case NODE_AMP: {
        MirPath p;
        if (!lower_path(ctx, n->data.deref.expr, &p)) return MIR_NO_LOCAL;
        uint32_t dst = new_temp(ctx, mir_type_view_ref(ctx->mod, MIR_ORIGIN_MUT, ty), line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_LOAN_MUT, .line = line, .dst_local = dst, .has_src_path = 1, .src_path = p
        });
        return dst;
    }
    case NODE_BINARY_OP: {
        int op = n->data.bin_op.op;
        if (op == TOK_ANDAND || op == TOK_OROR) {
            MirType *bool_ty = mir_type_prim(ctx->mod, MIR_TY_BOOL);
            uint32_t dst = new_temp(ctx, bool_ty, line);
            uint32_t lhs = lower_expr(ctx, n->data.bin_op.left);
            uint32_t rhs_bb = mir_add_block(ctx->mod, ctx->fn, op == TOK_ANDAND ? "and_rhs" : "or_rhs");
            uint32_t short_bb = mir_add_block(ctx->mod, ctx->fn, op == TOK_ANDAND ? "and_false" : "or_true");
            uint32_t merge_bb = mir_add_block(ctx->mod, ctx->fn, "logic_merge");
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
                .kind = MIR_TERM_COND_BR, .line = line,
                .cond_local = lhs != MIR_NO_LOCAL ? lhs : 0,
                .target = (op == TOK_ANDAND) ? rhs_bb : short_bb,
                .else_target = (op == TOK_ANDAND) ? short_bb : rhs_bb
            };
            ctx->cur_bb = short_bb;
            uint32_t cval = new_temp(ctx, bool_ty, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CONST_BOOL, .line = line, .dst_local = cval,
                .int_imm = (op == TOK_OROR) ? 1 : 0
            });
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_local(dst),
                .has_src_path = 1, .src_path = mir_path_local(cval), .has_dst_overwrite = 1
            });
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
            ctx->cur_bb = rhs_bb;
            uint32_t rhs = lower_expr(ctx, n->data.bin_op.right);
            if (rhs != MIR_NO_LOCAL) {
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                    .has_dst_path = 1, .dst_path = mir_path_local(dst),
                    .has_src_path = 1, .src_path = mir_path_local(rhs), .has_dst_overwrite = 1
                });
            }
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
            ctx->cur_bb = merge_bb;
            return dst;
        }
        uint32_t l = lower_expr(ctx, n->data.bin_op.left);
        uint32_t r = lower_expr(ctx, n->data.bin_op.right);
        int is_cmp = 0, is_wrap = 0;
        MirSubOp sub = (MirSubOp)tok_to_subop(op, &is_cmp, &is_wrap);
        MirType *res_ty = is_cmp ? mir_type_prim(ctx->mod, MIR_TY_BOOL) : ty;
        uint32_t dst = new_temp(ctx, res_ty, line);
        MirInst in = {
            .op = is_cmp ? MIR_OP_CMP : (is_wrap ? MIR_OP_WRAP_BINOP : MIR_OP_CHECKED_BINOP),
            .sub_op = sub, .line = line, .dst_local = dst
        };
        if (l != MIR_NO_LOCAL) { in.has_src_path = 1; in.src_path = mir_path_local(l); }
        if (r != MIR_NO_LOCAL) { in.has_src2_path = 1; in.src2_path = mir_path_local(r); }
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, in);
        return dst;
    }
    case NODE_TERNARY: {
        uint32_t cond = lower_expr(ctx, n->data.ternary.cond);
        uint32_t dst = new_temp(ctx, ty, line);
        uint32_t then_bb = mir_add_block(ctx->mod, ctx->fn, "tern_then");
        uint32_t else_bb = mir_add_block(ctx->mod, ctx->fn, "tern_else");
        uint32_t merge_bb = mir_add_block(ctx->mod, ctx->fn, "tern_merge");
        int neg = 0;
        MirFact *fact = extract_cond_fact(ctx, n->data.ternary.cond, &neg);
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
            .kind = MIR_TERM_COND_BR, .line = line,
            .cond_local = cond != MIR_NO_LOCAL ? cond : 0,
            .target = then_bb, .else_target = else_bb, .then_fact = fact
        };
        ctx->cur_bb = then_bb;
        uint32_t tv = lower_expr(ctx, n->data.ternary.then_expr);
        if (tv != MIR_NO_LOCAL)
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_local(dst),
                .has_src_path = 1, .src_path = mir_path_local(tv), .has_dst_overwrite = 1
            });
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
        ctx->cur_bb = else_bb;
        uint32_t ev = lower_expr(ctx, n->data.ternary.else_expr);
        if (ev != MIR_NO_LOCAL)
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_local(dst),
                .has_src_path = 1, .src_path = mir_path_local(ev), .has_dst_overwrite = 1
            });
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
        ctx->cur_bb = merge_bb;
        return dst;
    }
    case NODE_CAST: {
        uint32_t src = lower_expr(ctx, n->data.cast.val);
        uint32_t dst = new_temp(ctx, ty, line);
        MirInst in = { .op = MIR_OP_CAST, .line = line, .dst_local = dst, .cast_type = ty };
        if (src != MIR_NO_LOCAL) { in.has_src_path = 1; in.src_path = mir_path_local(src); }
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, in);
        return dst;
    }
    case NODE_SEND: {
        uint32_t val = lower_expr(ctx, n->data.send.value);
        if (n->data.send.chan) (void)lower_expr(ctx, n->data.send.chan);
        MirInst in = { .op = MIR_OP_SEND, .line = line, .dst_local = MIR_NO_LOCAL };
        if (val != MIR_NO_LOCAL) { in.has_src_path = 1; in.src_path = mir_path_local(val); }
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, in);
        return MIR_NO_LOCAL;
    }
    case NODE_RECV: {
        if (n->data.recv.chan) (void)lower_expr(ctx, n->data.recv.chan);
        uint32_t dst = new_temp(ctx, ty, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_ALLOC, .line = line, .dst_local = dst
        });
        return dst;
    }
    case NODE_CALL: {
        ASTNode *callee = n->data.call.callee;
        const char *cname = (callee && callee->type == NODE_VAR_REF) ? callee->data.var_ref.name : NULL;
        if (cname && (!strcmp(cname, "move") || !strcmp(cname, "release") || !strcmp(cname, "drop")) &&
            n->data.call.args && !n->data.call.args->next) {
            MirPath p;
            if (lower_path(ctx, n->data.call.args, &p)) {
                uint32_t dst = MIR_NO_LOCAL;
                if (!strcmp(cname, "move")) {
                    dst = new_temp(ctx, ctx->fn->locals[p.root_local].type, line);
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = (p.proj_count > 0) ? MIR_OP_FIELD_MOVE : MIR_OP_MOVE,
                        .line = line, .dst_local = dst, .has_src_path = 1, .src_path = p
                    });
                } else {
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = MIR_OP_DROP, .line = line, .dst_local = MIR_NO_LOCAL,
                        .has_src_path = 1, .src_path = p
                    });
                }
                return dst;
            }
        }
        if (cname && (!strcmp(cname, "read_view") || !strcmp(cname, "mut_view")) &&
            n->data.call.args && !n->data.call.args->next) {
            MirPath p;
            if (lower_path(ctx, n->data.call.args, &p)) {
                int is_mut = !strcmp(cname, "mut_view");
                MirType *vt = mir_type_view_slice(ctx->mod, is_mut ? MIR_ORIGIN_MUT : MIR_ORIGIN_READ,
                                                  mir_type_prim(ctx->mod, MIR_TY_U8));
                uint32_t dst = new_temp(ctx, vt, line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = is_mut ? MIR_OP_LOAN_MUT : MIR_OP_SUBVIEW,
                    .line = line, .dst_local = dst, .has_src_path = 1, .src_path = p
                });
                return dst;
            }
        }
        if (cname && !strcmp(cname, "vec_new") && !n->data.call.args) {
            MirType *vt = (ty->kind == MIR_TY_VEC) ? ty : mir_type_vec(ctx->mod, mir_type_prim(ctx->mod, MIR_TY_U8));
            uint32_t dst = new_temp(ctx, vt, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_VEC_NEW, .line = line, .dst_local = dst
            });
            return dst;
        }
        if (cname && !strcmp(cname, "vec_push") && n->data.call.args && n->data.call.args->next &&
            !n->data.call.args->next->next) {
            MirPath vp, ep;
            if (lower_path(ctx, n->data.call.args, &vp)) {
                if (!lower_path(ctx, n->data.call.args->next, &ep)) {
                    uint32_t tmp = lower_expr(ctx, n->data.call.args->next);
                    ep = mir_path_local(tmp != MIR_NO_LOCAL ? tmp : 0);
                }
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_VEC_PUSH, .line = line, .dst_local = MIR_NO_LOCAL,
                    .has_dst_path = 1, .dst_path = vp, .has_src_path = 1, .src_path = ep
                });
                return MIR_NO_LOCAL;
            }
        }
        if (cname && !strcmp(cname, "vec_pop") && n->data.call.args && !n->data.call.args->next) {
            MirPath vp;
            if (lower_path(ctx, n->data.call.args, &vp)) {
                uint32_t dst = new_temp(ctx, ty, line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_VEC_POP, .line = line, .dst_local = dst,
                    .has_src_path = 1, .src_path = vp
                });
                return dst;
            }
        }
        if (cname && (!strcmp(cname, "lock_acquire") || !strcmp(cname, "lock_release")) &&
            n->data.call.args) {
            int is_acq = !strcmp(cname, "lock_acquire");
            uint32_t lvl = 1;
            if (n->data.call.args->type == NODE_LITERAL)
                lvl = (uint32_t)n->data.call.args->data.literal.i64_val;
            MirInst in = {
                .op = is_acq ? MIR_OP_LOCK_ACQUIRE : MIR_OP_LOCK_RELEASE,
                .line = line, .dst_local = MIR_NO_LOCAL, .lock_level = lvl
            };
            if (n->data.call.args->next) {
                uint32_t sh = lower_expr(ctx, n->data.call.args->next);
                if (sh != MIR_NO_LOCAL) {
                    in.has_src_path = 1;
                    in.src_path = mir_path_local(sh);
                }
            }
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, in);
            return MIR_NO_LOCAL;
        }
        if (cname && (!strcmp(cname, "atomic_load_relaxed") ||
                      !strcmp(cname, "atomic_load_acq") ||
                      !strcmp(cname, "atomic_load_seqcst")) &&
            n->data.call.args && !n->data.call.args->next) {
            WkyMemOrder ord = !strcmp(cname, "atomic_load_relaxed") ? WKY_ORD_RELAXED :
                              (!strcmp(cname, "atomic_load_acq") ? WKY_ORD_ACQUIRE : WKY_ORD_SEQ_CST);
            MirPath lp;
            if (!lower_path(ctx, n->data.call.args, &lp)) {
                uint32_t tmp = lower_expr(ctx, n->data.call.args);
                lp = mir_path_local(tmp != MIR_NO_LOCAL ? tmp : 0);
            }
            MirType *lt = (lp.root_local < ctx->fn->local_count && ctx->fn->locals[lp.root_local].type)
                              ? ctx->fn->locals[lp.root_local].type : ty;
            uint32_t dst = new_temp(ctx, lt, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ATOMIC_LOAD, .line = line, .dst_local = dst,
                .has_src_path = 1, .src_path = lp, .mem_order = ord
            });
            return dst;
        }
        if (cname && (!strcmp(cname, "atomic_store_relaxed") ||
                      !strcmp(cname, "atomic_store_rel") ||
                      !strcmp(cname, "atomic_store_seqcst")) &&
            n->data.call.args && n->data.call.args->next && !n->data.call.args->next->next) {
            WkyMemOrder ord = !strcmp(cname, "atomic_store_relaxed") ? WKY_ORD_RELAXED :
                              (!strcmp(cname, "atomic_store_rel") ? WKY_ORD_RELEASE : WKY_ORD_SEQ_CST);
            MirPath lp;
            if (!lower_path(ctx, n->data.call.args, &lp)) {
                uint32_t tmp = lower_expr(ctx, n->data.call.args);
                lp = mir_path_local(tmp != MIR_NO_LOCAL ? tmp : 0);
            }
            uint32_t val = lower_expr(ctx, n->data.call.args->next);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ATOMIC_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = lp,
                .has_src_path = (val != MIR_NO_LOCAL),
                .src_path = mir_path_local(val != MIR_NO_LOCAL ? val : 0),
                .mem_order = ord
            });
            return MIR_NO_LOCAL;
        }
        if (cname && (!strcmp(cname, "atomic_cas_relaxed") ||
                      !strcmp(cname, "atomic_cas_acqrel") ||
                      !strcmp(cname, "atomic_cas_seqcst")) &&
            n->data.call.args && n->data.call.args->next && n->data.call.args->next->next &&
            !n->data.call.args->next->next->next) {
            WkyMemOrder ord = !strcmp(cname, "atomic_cas_relaxed") ? WKY_ORD_RELAXED :
                              (!strcmp(cname, "atomic_cas_acqrel") ? WKY_ORD_ACQ_REL : WKY_ORD_SEQ_CST);
            MirPath lp;
            if (!lower_path(ctx, n->data.call.args, &lp)) {
                uint32_t tmp = lower_expr(ctx, n->data.call.args);
                lp = mir_path_local(tmp != MIR_NO_LOCAL ? tmp : 0);
            }
            uint32_t exp_l = lower_expr(ctx, n->data.call.args->next);
            uint32_t des_l = lower_expr(ctx, n->data.call.args->next->next);
            uint32_t dst = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ATOMIC_CAS, .line = line, .dst_local = dst,
                .has_dst_path = 1, .dst_path = lp,
                .has_src_path = (exp_l != MIR_NO_LOCAL),
                .src_path = mir_path_local(exp_l != MIR_NO_LOCAL ? exp_l : 0),
                .has_src2_path = (des_l != MIR_NO_LOCAL),
                .src2_path = mir_path_local(des_l != MIR_NO_LOCAL ? des_l : 0),
                .mem_order = ord
            });
            return dst;
        }
        if (cname && !strcmp(cname, "linearize")) {
            const char *step_nm = NULL;
            if (n->data.call.args && n->data.call.args->type == NODE_VAR_REF)
                step_nm = arena_strdup(ctx->arena, n->data.call.args->data.var_ref.name);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_LINEARIZE, .line = line, .dst_local = MIR_NO_LOCAL,
                .callee_name = step_nm
            });
            return MIR_NO_LOCAL;
        }
        if (cname && !strcmp(cname, "thread_send") &&
            n->data.call.args && !n->data.call.args->next) {
            if (n->data.call.args->arg_mode == 2 || n->data.call.args->arg_mode == 4) {
                mir_record_build_error(ctx->mod, MIR_ERR_SEND_ORIGIN, line, ctx->fn->name,
                                       "thread_send(...) transfers a value across threads and forbids `mut`/`out` borrow mode");
            }
            MirPath sp;
            if (!lower_path(ctx, n->data.call.args, &sp)) {
                uint32_t tmp = lower_expr(ctx, n->data.call.args);
                sp = mir_path_local(tmp != MIR_NO_LOCAL ? tmp : 0);
            }
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_SEND, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_src_path = 1, .src_path = sp
            });
            return MIR_NO_LOCAL;
        }
        if (cname && !strcmp(cname, "Err")) {
            MirType *ety = expected_ty ? expected_ty : ty;
            if (!n->data.call.args || n->data.call.args->next) {
                mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                       "Err(code) requires exactly 1 non-zero error code argument");
                return new_temp(ctx, ety, line);
            }
            ASTNode *arg = n->data.call.args;
            if (arg->type == NODE_LITERAL) {
                if (arg->data.literal.i64_val == 0) {
                    mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                           "Err(0) is forbidden: fault/error code must be non-zero");
                }
                uint32_t dst = new_temp(ctx, ety, line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_CONST_INT, .line = line, .dst_local = dst,
                    .int_imm = arg->data.literal.i64_val ? (int64_t)arg->data.literal.i64_val : 1
                });
                return dst;
            }
            /* Dynamic error code: guarantee non-zero return at runtime (0 -> 1) so
             * `return Err(x)` can never forge an Ok(0) return bypassing `out` init. */
            uint32_t v = lower_expr_as(ctx, arg, ety);
            uint32_t dst = new_temp(ctx, ety, line);
            uint32_t z = new_temp(ctx, ety, line);
            uint32_t one = new_temp(ctx, ety, line);
            uint32_t is_z = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CONST_INT, .line = line, .dst_local = z, .int_imm = 0
            });
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CONST_INT, .line = line, .dst_local = one, .int_imm = 1
            });
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CMP, .sub_op = MIR_CMP_EQ, .line = line, .dst_local = is_z,
                .has_src_path = 1, .src_path = mir_path_local(v != MIR_NO_LOCAL ? v : z),
                .has_src2_path = 1, .src2_path = mir_path_local(z)
            });
            uint32_t fix_bb = mir_add_block(ctx->mod, ctx->fn, "err_fix_zero");
            uint32_t keep_bb = mir_add_block(ctx->mod, ctx->fn, "err_keep");
            uint32_t merge_bb = mir_add_block(ctx->mod, ctx->fn, "err_merge");
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
                .kind = MIR_TERM_COND_BR, .line = line, .cond_local = is_z,
                .target = fix_bb, .else_target = keep_bb
            };
            ctx->cur_bb = fix_bb;
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_local(dst),
                .has_src_path = 1, .src_path = mir_path_local(one), .has_dst_overwrite = 1
            });
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
            ctx->cur_bb = keep_bb;
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_local(dst),
                .has_src_path = 1, .src_path = mir_path_local(v != MIR_NO_LOCAL ? v : one), .has_dst_overwrite = 1
            });
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
            ctx->cur_bb = merge_bb;
            return dst;
        }
        if (cname && (!strcmp(cname, "Fault") || !strcmp(cname, "fault"))) {
            uint32_t dst = new_temp(ctx, expected_ty ? expected_ty : ty, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_FAULT_CREATE, .line = line, .dst_local = dst,
                .callee_name = arena_strdup(ctx->arena, cname)
            });
            return dst;
        }
        if (cname && (!strcmp(cname, "own") || !strcmp(cname, "try_own") ||
                      !strcmp(cname, "heap") || !strcmp(cname, "try_heap") ||
                      !strcmp(cname, "shared") || !strcmp(cname, "atomic_shared"))) {
            uint32_t dst = new_temp(ctx, ty, line);
            MirInst alloc = { .op = MIR_OP_ALLOC, .line = line, .dst_local = dst,
                              .int_imm = 1, .callee_name = arena_strdup(ctx->arena, cname) };
            if (n->data.call.args && n->data.call.args->type == NODE_LITERAL) {
                alloc.int_imm = (int64_t)n->data.call.args->data.literal.i64_val;
            } else if (n->data.call.args) {
                uint32_t cnt_id = lower_expr(ctx, n->data.call.args);
                if (cnt_id != MIR_NO_LOCAL) {
                    alloc.int_imm = 0;
                    alloc.has_src_path = 1;
                    alloc.src_path = mir_path_local(cnt_id);
                }
            }
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, alloc);
            return dst;
        }
        uint32_t argc = 0;
        for (ASTNode *a = n->data.call.args; a; a = a->next) argc++;
        MirCallArg *args = argc ? arena_alloc(ctx->arena, sizeof(*args) * argc) : NULL;
        const MirFunc *target_fn = cname ? mir_find_func(ctx->mod, cname) : NULL;
        uint32_t ai = 0;
        for (ASTNode *a = n->data.call.args; a; a = a->next, ++ai) {
            memset(&args[ai], 0, sizeof(*args));
            if (!lower_path(ctx, a, &args[ai].path)) {
                uint32_t tmp = lower_expr(ctx, a);
                args[ai].path = mir_path_local(tmp != MIR_NO_LOCAL ? tmp : 0);
            }
            if (a->arg_mode == 2) args[ai].mode = MIR_MODE_MUT;
            else if (a->arg_mode == 3) args[ai].mode = MIR_MODE_TAKE;
            else if (a->arg_mode == 4) args[ai].mode = MIR_MODE_OUT;
            else if (target_fn && ai < target_fn->param_count) {
                args[ai].mode = target_fn->params[ai].mode;
            } else if (a->data_type && a->data_type->borrowed) {
                args[ai].mode = MIR_MODE_MUT;
            } else if (a->data_type &&
                       (a->data_type->kind == TYPE_OWNER || a->data_type->kind == TYPE_HEAP)) {
                args[ai].mode = MIR_MODE_TAKE;
            } else if (a->data_type && (a->data_type->kind == TYPE_REF || a->data_type->kind == TYPE_SLICE)) {
                args[ai].mode = (a->data_type->origin_access == 2) ? MIR_MODE_MUT : MIR_MODE_READ;
            } else {
                args[ai].mode = MIR_MODE_COPY;
            }
        }
        uint32_t dst = (ty->kind == MIR_TY_VOID) ? MIR_NO_LOCAL : new_temp(ctx, ty, line);
        MirInst call = {
            .op = cname ? MIR_OP_CALL : MIR_OP_CALL_INDIRECT,
            .line = line, .dst_local = dst,
            .callee_name = cname ? arena_strdup(ctx->arena, cname) : NULL,
            .args = args, .arg_count = argc
        };
        if (!cname && callee) {
            uint32_t cl = lower_expr(ctx, callee);
            if (cl != MIR_NO_LOCAL) { call.has_src_path = 1; call.src_path = mir_path_local(cl); }
        }
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, call);
        return dst;
    }
    case NODE_ASM: {
        ctx->fn->assurance.has_inline_asm = 1;
        ctx->fn->assurance.has_unsafe = 1;
        uint32_t dst = new_temp(ctx, ty, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_NOP, .line = line, .dst_local = dst
        });
        return dst;
    }
    case NODE_BLOCK:
    case NODE_MATCH:
        lower_stmt(ctx, n);
        return MIR_NO_LOCAL;
    default: {
        uint32_t dst = new_temp(ctx, ty, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_NOP, .line = line, .dst_local = dst
        });
        return dst;
    }
    }
}

static void lower_stmt_impl(BuildCtx *ctx, ASTNode *n);
static void lower_stmt(BuildCtx *ctx, ASTNode *n) {
    if (!n) return;
    uint32_t saved_col = ctx->mod->cur_build_col;
    if (n->column > 0) ctx->mod->cur_build_col = (uint32_t)n->column;
    lower_stmt_impl(ctx, n);
    ctx->mod->cur_build_col = saved_col;
}

static void lower_stmt_impl(BuildCtx *ctx, ASTNode *n) {
    if (!n) return;
    uint32_t line = resolve_src_line(n->line);
    switch (n->type) {
    case NODE_BLOCK: {
        LocalBind *saved = ctx->binds;
        ErrDeferEntry *saved_ed = ctx->errdefers;
        uint32_t depth = ++ctx->scope_depth;
        for (ASTNode *s = n->data.block.stmts; s; s = s->next) {
            lower_stmt(ctx, s);
            if (ctx->fn->blocks[ctx->cur_bb].term.kind != MIR_TERM_NONE) break;
        }
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
            emit_scope_drops_down_to(ctx, depth, line);
        ctx->scope_depth--;
        ctx->binds = saved;
        ctx->errdefers = saved_ed;
        break;
    }
    case NODE_ERRDEFER: {
        ErrDeferEntry *e = arena_alloc(ctx->arena, sizeof(*e));
        e->stmt = n->data.errdefer.stmt;
        e->scope_depth = ctx->scope_depth;
        e->next = ctx->errdefers;
        ctx->errdefers = e;
        break;
    }
    case NODE_WITH_MUT: {
        LocalBind *saved = ctx->binds;
        ErrDeferEntry *saved_ed = ctx->errdefers;
        uint32_t depth = ++ctx->scope_depth;
        ASTNode *pe = n->data.with_mut.expr;
        int is_pair = 0;
        ASTNode *pair_arr = NULL, *pair_i = NULL, *pair_j = NULL;
        if (pe && pe->type == NODE_CALL && pe->data.call.callee) {
            if (pe->data.call.callee->type == NODE_MEMBER_ACCESS &&
                pe->data.call.callee->data.member_access.member &&
                !strcmp(pe->data.call.callee->data.member_access.member, "pair") &&
                pe->data.call.args && pe->data.call.args->next) {
                is_pair = 1;
                pair_arr = pe->data.call.callee->data.member_access.object;
                pair_i = pe->data.call.args;
                pair_j = pe->data.call.args->next;
            } else if (pe->data.call.callee->type == NODE_VAR_REF &&
                       pe->data.call.callee->data.var_ref.name &&
                       pe->data.call.args && pe->data.call.args->next &&
                       pe->data.call.args->next->next) {
                const char *mn = pe->data.call.callee->data.var_ref.name;
                size_t ml = strlen(mn);
                if (ml >= 5 && !strcmp(mn + ml - 5, "_pair")) {
                    is_pair = 1;
                    pair_arr = pe->data.call.args;
                    pair_i = pe->data.call.args->next;
                    pair_j = pe->data.call.args->next->next;
                }
            }
        }
        if (is_pair) {
            ASTNode *arr_arg = pair_arr;
            ASTNode *i_arg = pair_i;
            ASTNode *j_arg = pair_j;
            MirPath ap;
            if (!lower_path(ctx, arr_arg, &ap)) {
                uint32_t ao = lower_expr(ctx, arr_arg);
                ap = mir_path_local(ao != MIR_NO_LOCAL ? ao : 0);
            }
            uint32_t il = lower_expr(ctx, i_arg);
            uint32_t jl = lower_expr(ctx, j_arg);
            MirType *elem_ty = ap.root_local < ctx->fn->local_count && ctx->fn->locals[ap.root_local].type
                                   ? ctx->fn->locals[ap.root_local].type->inner
                                   : mir_type_prim(ctx->mod, MIR_TY_I32);
            MirType *bt = mir_type_view_ref(ctx->mod, MIR_ORIGIN_MUT, elem_ty ? elem_ty : mir_type_prim(ctx->mod, MIR_TY_I32));
            uint32_t bid = mir_add_local(ctx->mod, ctx->fn, n->data.with_mut.name, bt, 0, MIR_MODE_MUT, (int)line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_MUT_PAIR, .line = line, .dst_local = bid,
                .has_src_path = 1, .src_path = ap,
                .has_src2_path = (il != MIR_NO_LOCAL), .src2_path = mir_path_local(il != MIR_NO_LOCAL ? il : 0),
                .int_imm = (int64_t)(jl != MIR_NO_LOCAL ? jl : 0),
                .is_scoped_suspend = 1
            });
            bind_local(ctx, n->data.with_mut.name, bid);
        } else {
            MirPath mp;
            if (!lower_path(ctx, pe, &mp)) {
                uint32_t obj = lower_expr(ctx, pe);
                mp = mir_path_local(obj != MIR_NO_LOCAL ? obj : 0);
            }
            MirType *mt = mir_path_type(ctx, &mp);
            if (!mt) mt = mir_type_prim(ctx->mod, MIR_TY_I32);
            uint32_t bid = mir_add_local(ctx->mod, ctx->fn, n->data.with_mut.name, mt, 0, MIR_MODE_MUT, (int)line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_LOAN_MUT, .line = line, .dst_local = bid,
                .has_src_path = 1, .src_path = mp,
                .is_scoped_suspend = 1
            });
            bind_local(ctx, n->data.with_mut.name, bid);
        }
        lower_stmt(ctx, n->data.with_mut.body);
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
            emit_scope_drops_down_to(ctx, depth, line);
        ctx->scope_depth--;
        ctx->binds = saved;
        ctx->errdefers = saved_ed;
        break;
    }
    case NODE_VAR_DECL: {
        MirType *ty = lower_type(ctx->mod, n->data_type);
        uint32_t id = mir_add_local(ctx->mod, ctx->fn, n->data.var_decl.name, ty, 0,
                                    MIR_MODE_COPY, (int)line);
        if (n->data.var_decl.init) {
            uint32_t val = lower_expr_as(ctx, n->data.var_decl.init, ty);
            if (val != MIR_NO_LOCAL) {
                MirInst st = {
                    .op = mir_type_is_copy(ctx->mod, ty) ? MIR_OP_COPY : MIR_OP_MOVE,
                    .line = line, .dst_local = id,
                    .has_src_path = 1, .src_path = mir_path_local(val)
                };
                if (val == id || n->data.var_decl.init->type == NODE_LITERAL)
                    st.op = MIR_OP_COPY;
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, st);
            }
        }
        bind_local(ctx, n->data.var_decl.name, id);
        break;
    }
    case NODE_ASSIGN: {
        MirPath dst;
        int has_dst = lower_path(ctx, n->data.assign.target, &dst);
        MirType *dst_ty = has_dst ? mir_path_type(ctx, &dst) : NULL;
        uint32_t val = lower_expr_as(ctx, n->data.assign.value, dst_ty);
        if (has_dst && val != MIR_NO_LOCAL) {
            int is_glob_write = (dst.root_local < ctx->fn->local_count &&
                                 ctx->fn->locals[dst.root_local].is_global);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = is_glob_write ? MIR_OP_GLOBAL_STORE
                                    : ((dst.proj_count > 0) ? MIR_OP_REINIT : MIR_OP_STORE),
                .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = dst,
                .has_src_path = 1, .src_path = mir_path_local(val),
                .has_dst_overwrite = (dst.proj_count == 0)
            });
        }
        break;
    }
    case NODE_RETURN: {
        int is_err_ret = 0;
        if (n->data.ret_stmt.expr && n->data.ret_stmt.expr->type == NODE_CALL &&
            n->data.ret_stmt.expr->data.call.callee &&
            n->data.ret_stmt.expr->data.call.callee->type == NODE_VAR_REF) {
            const char *rn = n->data.ret_stmt.expr->data.call.callee->data.var_ref.name;
            if (rn && (!strcmp(rn, "Err") || !strcmp(rn, "fault") || !strcmp(rn, "Fault")))
                is_err_ret = 1;
        }
        if (is_err_ret) emit_errdefers_lifo(ctx);
        MirTerm t = { .kind = is_err_ret ? MIR_TERM_FAULT_RET : MIR_TERM_RET,
                      .line = line, .col = ctx->mod->cur_build_col };
        if (n->data.ret_stmt.expr) {
            MirPath rp;
            if (!is_err_ret && lower_path(ctx, n->data.ret_stmt.expr, &rp) && rp.proj_count > 0 &&
                mir_type_contains_owner(ctx->mod, mir_path_type(ctx, &rp))) {
                t.has_ret_path = 1;
                t.ret_path = rp;
            } else {
                uint32_t v = lower_expr_as(ctx, n->data.ret_stmt.expr, ctx->fn->ret_type);
                if (v != MIR_NO_LOCAL) { t.has_ret_path = 1; t.ret_path = mir_path_local(v); }
            }
        }
        ctx->fn->blocks[ctx->cur_bb].term = t;
        break;
    }
    case NODE_IF: {
        uint32_t cond = lower_expr(ctx, n->data.if_stmt.cond);
        int neg = 0;
        MirFact *then_fact = extract_cond_fact(ctx, n->data.if_stmt.cond, &neg);
        uint32_t then_bb = mir_add_block(ctx->mod, ctx->fn, "if_then");
        uint32_t else_bb = n->data.if_stmt.else_block ? mir_add_block(ctx->mod, ctx->fn, "if_else") : 0;
        uint32_t merge_bb = mir_add_block(ctx->mod, ctx->fn, "if_merge");
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
            .kind = MIR_TERM_COND_BR, .line = line,
            .cond_local = cond != MIR_NO_LOCAL ? cond : 0,
            .target = then_bb,
            .else_target = n->data.if_stmt.else_block ? else_bb : merge_bb,
            .then_fact = then_fact
        };
        ctx->cur_bb = then_bb;
        lower_stmt(ctx, n->data.if_stmt.then_block);
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
        if (n->data.if_stmt.else_block) {
            ctx->cur_bb = else_bb;
            lower_stmt(ctx, n->data.if_stmt.else_block);
            if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
                ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
        }
        ctx->cur_bb = merge_bb;
        break;
    }
    case NODE_WHILE: {
        uint32_t hdr = mir_add_block(ctx->mod, ctx->fn, "while_hdr");
        uint32_t body = mir_add_block(ctx->mod, ctx->fn, "while_body");
        uint32_t exit_bb = mir_add_block(ctx->mod, ctx->fn, "while_exit");
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
        ctx->cur_bb = hdr;
        uint32_t cond = lower_expr(ctx, n->data.while_stmt.cond);
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
            .kind = MIR_TERM_COND_BR, .line = line,
            .cond_local = cond != MIR_NO_LOCAL ? cond : 0, .target = body, .else_target = exit_bb
        };
        int old_loop = ctx->has_loop;
        uint32_t old_b = ctx->break_bb, old_c = ctx->continue_bb, old_ld = ctx->loop_scope_depth;
        ctx->has_loop = 1; ctx->break_bb = exit_bb; ctx->continue_bb = hdr;
        ctx->loop_scope_depth = ctx->scope_depth + 1;
        ctx->cur_bb = body;
        lower_stmt(ctx, n->data.while_stmt.body);
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
        ctx->has_loop = old_loop; ctx->break_bb = old_b; ctx->continue_bb = old_c;
        ctx->loop_scope_depth = old_ld;
        ctx->cur_bb = exit_bb;
        break;
    }
    case NODE_FOR: {
        LocalBind *saved = ctx->binds;
        uint32_t depth = ++ctx->scope_depth;
        for (ASTNode *init = n->data.for_stmt.init; init; init = init->next) lower_stmt(ctx, init);
        const char *ind_name = NULL;
        if (n->data.for_stmt.init && !n->data.for_stmt.init->next &&
            n->data.for_stmt.init->type == NODE_VAR_DECL &&
            n->data.for_stmt.cond && n->data.for_stmt.cond->type == NODE_BINARY_OP &&
            (n->data.for_stmt.cond->data.bin_op.op == TOK_LANGLE ||
             n->data.for_stmt.cond->data.bin_op.op == TOK_LEQ) &&
            n->data.for_stmt.cond->data.bin_op.left &&
            n->data.for_stmt.cond->data.bin_op.left->type == NODE_VAR_REF &&
            n->data.for_stmt.step && n->data.for_stmt.step->type == NODE_ASSIGN &&
            n->data.for_stmt.step->data.assign.target &&
            n->data.for_stmt.step->data.assign.target->type == NODE_VAR_REF &&
            n->data.for_stmt.step->data.assign.value &&
            n->data.for_stmt.step->data.assign.value->type == NODE_BINARY_OP &&
            n->data.for_stmt.step->data.assign.value->data.bin_op.op == TOK_PLUS &&
            n->data.for_stmt.step->data.assign.value->data.bin_op.right &&
            n->data.for_stmt.step->data.assign.value->data.bin_op.right->type == NODE_LITERAL &&
            n->data.for_stmt.step->data.assign.value->data.bin_op.right->data.literal.i64_val > 0) {
            const char *cand = n->data.for_stmt.init->data.var_decl.name;
            if (!strcmp(cand, n->data.for_stmt.cond->data.bin_op.left->data.var_ref.name) &&
                !strcmp(cand, n->data.for_stmt.step->data.assign.target->data.var_ref.name) &&
                !node_writes_var(n->data.for_stmt.body, cand)) {
                ind_name = cand;
            }
        }
        uint32_t hdr = mir_add_block(ctx->mod, ctx->fn, "for_hdr");
        uint32_t body = mir_add_block(ctx->mod, ctx->fn, "for_body");
        uint32_t step = mir_add_block(ctx->mod, ctx->fn, "for_step");
        uint32_t exit_bb = mir_add_block(ctx->mod, ctx->fn, "for_exit");
        if (ind_name) {
            uint32_t ind_id = lookup_local(ctx, ind_name);
            if (ind_id != MIR_NO_LOCAL)
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_LOOP_INDEX, .line = line, .dst_local = ind_id
                });
        }
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
        ctx->cur_bb = hdr;
        if (n->data.for_stmt.cond) {
            uint32_t cond = lower_expr(ctx, n->data.for_stmt.cond);
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
                .kind = MIR_TERM_COND_BR, .line = line,
                .cond_local = cond != MIR_NO_LOCAL ? cond : 0, .target = body, .else_target = exit_bb
            };
        } else {
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = body };
        }
        int old_loop = ctx->has_loop;
        uint32_t old_b = ctx->break_bb, old_c = ctx->continue_bb, old_ld = ctx->loop_scope_depth;
        ctx->has_loop = 1; ctx->break_bb = exit_bb; ctx->continue_bb = step;
        ctx->loop_scope_depth = ctx->scope_depth + 1;
        ctx->cur_bb = body;
        lower_stmt(ctx, n->data.for_stmt.body);
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = step };
        ctx->cur_bb = step;
        if (n->data.for_stmt.step) lower_stmt(ctx, n->data.for_stmt.step);
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
        ctx->has_loop = old_loop; ctx->break_bb = old_b; ctx->continue_bb = old_c;
        ctx->loop_scope_depth = old_ld;
        ctx->cur_bb = exit_bb;
        emit_scope_drops_down_to(ctx, depth, line);
        ctx->scope_depth--;
        ctx->binds = saved;
        break;
    }
    case NODE_MATCH: {
        uint32_t tgt = lower_expr(ctx, n->data.match_stmt.target);
        uint32_t merge_bb = mir_add_block(ctx->mod, ctx->fn, "match_merge");
        uint32_t dispatch_bb = ctx->cur_bb;
        for (ASTNode *arm = n->data.match_stmt.arms; arm; arm = arm->next) {
            uint32_t arm_bb = mir_add_block(ctx->mod, ctx->fn, "match_arm");
            uint32_t next_bb = arm->next ? mir_add_block(ctx->mod, ctx->fn, "match_next") : merge_bb;
            uint32_t cond = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
            mir_emit(ctx->mod, ctx->fn, dispatch_bb, (MirInst){
                .op = MIR_OP_CONST_BOOL, .line = line, .dst_local = cond, .int_imm = 1
            });
            ctx->fn->blocks[dispatch_bb].term = (MirTerm){
                .kind = MIR_TERM_COND_BR, .line = line, .cond_local = cond,
                .target = arm_bb, .else_target = next_bb
            };
            ctx->cur_bb = arm_bb;
            LocalBind *saved = ctx->binds;
            for (ASTNode *b = arm->data.match_arm.bindings; b; b = b->next) {
                MirType *bt = lower_type(ctx->mod, b->data_type);
                uint32_t bid = mir_add_local(ctx->mod, ctx->fn, b->data.var_decl.name, bt, 0,
                                             MIR_MODE_COPY, (int)resolve_src_line(b->line));
                if (tgt != MIR_NO_LOCAL) {
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = mir_type_is_view(ctx->mod, bt) ? MIR_OP_SUBVIEW : MIR_OP_LOAD,
                        .line = line, .dst_local = bid, .has_src_path = 1, .src_path = mir_path_local(tgt)
                    });
                }
                bind_local(ctx, b->data.var_decl.name, bid);
            }
            lower_stmt(ctx, arm->data.match_arm.body);
            if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
                ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
            ctx->binds = saved;
            dispatch_bb = next_bb;
        }
        ctx->cur_bb = merge_bb;
        break;
    }
    case NODE_FILTER: {
        uint32_t try_bb = mir_add_block(ctx->mod, ctx->fn, "filter_try");
        uint32_t catch_bb = mir_add_block(ctx->mod, ctx->fn, "filter_catch");
        uint32_t merge_bb = mir_add_block(ctx->mod, ctx->fn, "filter_merge");
        uint32_t cond = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_CONST_BOOL, .line = line, .dst_local = cond, .int_imm = 1
        });
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
            .kind = MIR_TERM_COND_BR, .line = line, .cond_local = cond,
            .target = try_bb, .else_target = catch_bb
        };
        ctx->cur_bb = try_bb;
        lower_stmt(ctx, n->data.filter.try_block);
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
        ctx->cur_bb = catch_bb;
        LocalBind *saved = ctx->binds;
        if (n->data.filter.err_var) {
            uint32_t eid = mir_add_local(ctx->mod, ctx->fn, n->data.filter.err_var,
                                         lower_type(ctx->mod, n->data.filter.err_type), 0,
                                         MIR_MODE_COPY, (int)line);
            bind_local(ctx, n->data.filter.err_var, eid);
        }
        lower_stmt(ctx, n->data.filter.catch_block);
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
        ctx->binds = saved;
        ctx->cur_bb = merge_bb;
        break;
    }
    case NODE_SWITCH: {
        (void)lower_expr(ctx, n->data.switch_stmt.value);
        uint32_t merge_bb = mir_add_block(ctx->mod, ctx->fn, "sw_merge");
        uint32_t dispatch_bb = ctx->cur_bb;
        for (ASTNode *cs = n->data.switch_stmt.cases; cs; cs = cs->next) {
            uint32_t c_bb = mir_add_block(ctx->mod, ctx->fn, "sw_case");
            uint32_t next_bb = cs->next ? mir_add_block(ctx->mod, ctx->fn, "sw_next") : merge_bb;
            uint32_t cond = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
            mir_emit(ctx->mod, ctx->fn, dispatch_bb, (MirInst){
                .op = MIR_OP_CONST_BOOL, .line = line, .dst_local = cond, .int_imm = 1
            });
            ctx->fn->blocks[dispatch_bb].term = (MirTerm){
                .kind = MIR_TERM_COND_BR, .line = line, .cond_local = cond,
                .target = c_bb, .else_target = next_bb
            };
            ctx->cur_bb = c_bb;
            int old_loop = ctx->has_loop; uint32_t old_b = ctx->break_bb;
            ctx->has_loop = 1; ctx->break_bb = merge_bb;
            lower_stmt(ctx, cs->data.case_stmt.body);
            ctx->has_loop = old_loop; ctx->break_bb = old_b;
            if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
                ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
            dispatch_bb = next_bb;
        }
        ctx->cur_bb = merge_bb;
        break;
    }
    case NODE_BATCH: {
        uint32_t col = lower_expr(ctx, n->data.batch.collection);
        LocalBind *saved = ctx->binds;
        if (n->data.batch.iterator_var) {
            uint32_t it = mir_add_local(ctx->mod, ctx->fn, n->data.batch.iterator_var,
                                        mir_type_prim(ctx->mod, MIR_TY_I64), 0, MIR_MODE_COPY, (int)line);
            if (col != MIR_NO_LOCAL) {
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_LOAD, .line = line, .dst_local = it,
                    .has_src_path = 1, .src_path = mir_path_local(col)
                });
            }
            bind_local(ctx, n->data.batch.iterator_var, it);
        }
        lower_stmt(ctx, n->data.batch.body);
        ctx->binds = saved;
        break;
    }
    case NODE_BREAK:
        if (ctx->has_loop) {
            emit_scope_drops_down_to(ctx, ctx->loop_scope_depth, line);
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = ctx->break_bb };
        }
        break;
    case NODE_CONTINUE:
        if (ctx->has_loop) {
            emit_scope_drops_down_to(ctx, ctx->loop_scope_depth, line);
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = ctx->continue_bb };
        }
        break;
    case NODE_ASM:
        ctx->fn->assurance.has_inline_asm = 1;
        ctx->fn->assurance.has_unsafe = 1;
        break;
    case NODE_UNSAFE_BLOCK:
    case NODE_UNCHECKED_BLOCK: {
        int prev = ctx->in_unsafe;
        ctx->in_unsafe = 1;
        ctx->fn->assurance.has_unsafe = 1;
        for (ASTNode *s = n->data.block.stmts; s; s = s->next) lower_stmt(ctx, s);
        ctx->in_unsafe = prev;
        break;
    }
    case NODE_STABLE:
        lower_expr(ctx, n->data.stable.reference);
        lower_stmt(ctx, n->data.stable.body);
        if (n->data.stable.otherwise) lower_stmt(ctx, n->data.stable.otherwise);
        break;
    default:
        lower_expr(ctx, n);
        break;
    }
}

static MirAccessMode param_access_mode(MirModule *m, const ASTNode *arg, const MirType *pt) {
    if (arg->data.var_decl.access_mode == 2) return MIR_MODE_MUT;
    if (arg->data.var_decl.access_mode == 3) return MIR_MODE_TAKE;
    if (arg->data.var_decl.access_mode == 4) return MIR_MODE_OUT;
    if (arg->data_type && arg->data_type->borrowed) return MIR_MODE_MUT;
    if (mir_type_contains_owner(m, pt)) return MIR_MODE_TAKE;
    if (mir_type_is_view(m, pt)) return (pt->access == MIR_ORIGIN_MUT) ? MIR_MODE_MUT : MIR_MODE_READ;
    return MIR_MODE_COPY;
}

static void register_function_signature(MirModule *m, Arena *arena, ASTNode *node) {
    uint32_t ln = resolve_src_line(node->line);
    const char *fname = node->data.func.name;
    if (fname && (!strcmp(fname, "Err") || !strcmp(fname, "Fault") || !strcmp(fname, "fault"))) {
        char msg[192];
        snprintf(msg, sizeof(msg),
                 "cannot define user function '%s': reserved built-in fault/error constructor", fname);
        mir_record_build_error(m, MIR_ERR_HYGIENE, ln, fname, msg);
        return;
    }
    if (mir_find_func(m, fname)) {
        char msg[192];
        snprintf(msg, sizeof(msg),
                 "duplicate function definition '%s' in MIR module (redefinition/symbol collision forbidden)",
                 fname);
        mir_record_build_error(m, MIR_ERR_STRUCTURAL, ln, fname, msg);
        return;
    }
    MirFunc *fn = mir_add_func(m, fname, lower_type(m, node->data.func.ret_type), ln);
    fn->col = node->column > 0 ? (uint32_t)node->column : 1u;
    fn->is_pub = node->is_pub;
    fn->is_unsafe = node->data.func.is_unsafe;
    fn->is_pure = node->data.func.is_pure;
    fn->is_noalloc = node->data.func.is_noalloc;
    fn->assurance.is_pure = node->data.func.is_pure;
    fn->assurance.has_unsafe = node->data.func.is_unsafe;
    fn->assurance.is_draft = node->data.func.is_draft;
    fn->assurance.experiment_expires = node->data.func.experiment_expires
        ? arena_strdup(arena, node->data.func.experiment_expires) : NULL;
    fn->requires_expr = node->data.func.requires_expr
        ? arena_strdup(arena, node->data.func.requires_expr) : NULL;
    fn->ensures_expr = node->data.func.ensures_expr
        ? arena_strdup(arena, node->data.func.ensures_expr) : NULL;
    fn->inv_expr = node->data.func.inv_expr
        ? arena_strdup(arena, node->data.func.inv_expr) : NULL;
    fn->decreases_expr = node->data.func.decreases_expr
        ? arena_strdup(arena, node->data.func.decreases_expr) : NULL;
    fn->unique_mod_expr = node->data.func.unique_mod_expr
        ? arena_strdup(arena, node->data.func.unique_mod_expr) : NULL;
    fn->assurance.is_secret = node->data.func.is_secret;
    fn->assurance.is_lemma = node->data.func.is_lemma;
    fn->assurance.fuel = node->data.func.fuel;
    fn->assurance.max_depth = node->data.func.max_depth;
    fn->assurance.max_stack_bytes = node->data.func.max_stack_bytes;
    fn->assurance.logical_size_fn = node->data.func.logical_size_fn
        ? arena_strdup(arena, node->data.func.logical_size_fn) : NULL;
    fn->assurance.proof_shard = node->data.func.proof_shard
        ? arena_strdup(arena, node->data.func.proof_shard) : NULL;
    fn->assurance.has_lock_level = node->data.func.has_lock_level;
    fn->assurance.lock_level = node->data.func.lock_level;
    fn->assurance.linearizable_state = node->data.func.linearizable_state
        ? arena_strdup(arena, node->data.func.linearizable_state) : NULL;
    fn->assurance.is_noalloc = node->data.func.is_noalloc;
    fn->assurance.has_space_bounds = node->data.func.has_space_bounds;
    fn->assurance.progress_class = (WkyProgressClass)node->data.func.progress_class;
    fn->assurance.progress_shards = node->data.func.progress_shards;
    fn->assurance.shard_struct_name = node->data.func.shard_struct_name
        ? arena_strdup(arena, node->data.func.shard_struct_name) : NULL;
    fn->assurance.is_certified_binary = node->data.func.is_certified_binary;
    fn->assurance.is_asm_verified = node->data.func.is_asm_verified;
    fn->assurance.asm_verified_arch = node->data.func.asm_verified_arch
        ? arena_strdup(arena, node->data.func.asm_verified_arch) : NULL;
    fn->assurance.asm_verified_hex = node->data.func.asm_verified_hex
        ? arena_strdup(arena, node->data.func.asm_verified_hex) : NULL;
    if (node->data.func.is_boundary) {
        /* Zero-boilerplate strict defaults on `@boundary`. */
        fn->assurance.is_boundary = 1;
        fn->assurance.is_deterministic = !node->data.func.is_nondeterministic &&
                                         !node->data.func.linearizable_state;
        fn->assurance.is_nondeterministic = node->data.func.is_nondeterministic;
        fn->assurance.is_total = !node->data.func.is_partial;
        fn->assurance.is_no_abort = 1;
        fn->assurance.is_fallible_alloc = !node->data.func.is_abort_on_oom;
        fn->assurance.is_abort_on_oom = node->data.func.is_abort_on_oom;
        fn->assurance.is_strong_fault_rollback = 1;
        if (node->data.func.has_explicit_effects) {
            fn->assurance.has_explicit_effects = 1;
            fn->assurance.effect_mask = node->data.func.effect_mask;
            fn->assurance.is_pure = (node->data.func.effect_mask == WKY_EFF_PURE);
        } else {
            fn->assurance.effect_mask = WKY_EFF_PURE;
            fn->assurance.is_pure = 1;
        }
        fn->is_pure = fn->assurance.is_pure;
        if (node->data.func.has_space_bounds) {
            fn->assurance.space_c1 = node->data.func.space_c1;
            fn->assurance.space_c2 = node->data.func.space_c2;
            fn->assurance.space_c0 = node->data.func.space_c0;
        } else {
            fn->assurance.space_c1 = 1;
            fn->assurance.space_c2 = 0;
            fn->assurance.space_c0 = 64;
        }
    } else {
        fn->assurance.is_deterministic = node->data.func.is_deterministic;
        fn->assurance.is_nondeterministic = node->data.func.is_nondeterministic;
        fn->assurance.is_total = node->data.func.is_total;
        fn->assurance.is_no_abort = node->data.func.is_no_abort;
        fn->assurance.is_fallible_alloc = node->data.func.is_fallible_alloc;
        fn->assurance.is_abort_on_oom = node->data.func.is_abort_on_oom;
        fn->assurance.is_strong_fault_rollback = node->data.func.is_strong_fault_rollback;
        fn->assurance.has_explicit_effects = node->data.func.has_explicit_effects;
        fn->assurance.effect_mask = node->data.func.has_explicit_effects
            ? node->data.func.effect_mask
            : (node->data.func.is_pure ? WKY_EFF_PURE : WKY_EFF_ALLOC);
        fn->assurance.is_pure = (fn->assurance.effect_mask == WKY_EFF_PURE);
        if (node->data.func.has_space_bounds) {
            fn->assurance.space_c1 = node->data.func.space_c1;
            fn->assurance.space_c2 = node->data.func.space_c2;
            fn->assurance.space_c0 = node->data.func.space_c0;
        }
    }
    for (ASTNode *arg = node->data.func.args; arg; arg = arg->next) {
        MirType *pt = lower_type(m, arg->data_type);
        MirAccessMode mode = param_access_mode(m, arg, pt);
        m->cur_build_col = arg->column > 0 ? (uint32_t)arg->column : 1u;
        mir_add_local(m, fn, arg->data.var_decl.name, pt, 1, mode, (int)resolve_src_line(arg->line));
    }
    m->cur_build_col = 0;
    if (node->data.func.has_explicit_from) {
        uint32_t cnt = node->data.func.from_dep_count > 0 ? (uint32_t)node->data.func.from_dep_count : 0;
        MirFromDep *deps = cnt ? arena_alloc(arena, sizeof(*deps) * cnt) : NULL;
        for (uint32_t i = 0; i < cnt; ++i) {
            deps[i].param_index = (uint32_t)node->data.func.from_deps[i].param_index;
        }
        mir_set_from_deps(m, fn, deps, cnt);
    }
    if (node->data.func.holds_dep_count > 0) {
        uint32_t cnt = (uint32_t)node->data.func.holds_dep_count;
        MirHoldsDep *deps = arena_alloc(arena, sizeof(*deps) * cnt);
        for (uint32_t i = 0; i < cnt; ++i) {
            deps[i].dst_param = (uint32_t)node->data.func.holds_deps[i].dst_param;
            deps[i].src_param = (uint32_t)node->data.func.holds_deps[i].src_param;
        }
        mir_set_holds_deps(m, fn, deps, cnt);
    }
}

static void lower_function_body(MirModule *m, Arena *arena, ASTNode *node, MirDiagList *diags) {
    MirFunc *fn = mir_find_func(m, node->data.func.name);
    if (!fn || fn->block_count > 0) return;
    BuildCtx ctx = { .arena = arena, .mod = m, .fn = fn, .diags = diags };
    for (uint32_t i = 0; i < fn->param_count; ++i)
        bind_local(&ctx, fn->params[i].name, fn->params[i].local_id);
    ctx.cur_bb = mir_add_block(m, fn, "entry");
    lower_stmt(&ctx, node->data.func.body);
    if (fn->blocks[ctx.cur_bb].term.kind == MIR_TERM_NONE)
        fn->blocks[ctx.cur_bb].term = (MirTerm){ .kind = MIR_TERM_RET, .line = fn->line };
}

MirModule *mir_build_from_ast(Arena *arena, const char *module_name,
                              ASTNode *root, MirDiagList *diags) {
    MirModule *m = mir_module_new(arena, module_name);
    m->source_file = module_name ? arena_strdup(arena, module_name) : NULL;
    if (!root) return m;
    /* Pass 1: register structs (`view struct`, `unique struct`, `@inv`). */
    for (ASTNode *n = root->next; n; n = n->next) {
        if (n->type != NODE_STRUCT_DECL) continue;
        if (mir_find_struct(m, n->data.struct_decl.name)) {
            char msg[192];
            snprintf(msg, sizeof(msg), "duplicate struct declaration '%s' in MIR module",
                     n->data.struct_decl.name);
            mir_record_build_error(m, MIR_ERR_STRUCTURAL,
                                   resolve_src_line(n->line),
                                   n->data.struct_decl.name, msg);
            continue;
        }
        uint32_t fc = 0;
        for (ASTNode *f = n->data.struct_decl.fields; f; f = f->next) fc++;
        MirField *fields = fc ? arena_alloc(arena, sizeof(*fields) * fc) : NULL;
        uint32_t i = 0;
        for (ASTNode *f = n->data.struct_decl.fields; f; f = f->next, ++i) {
            fields[i].name = f->data.var_decl.name;
            fields[i].type = lower_type(m, f->data_type);
        }
        MirStruct *s = mir_add_struct(m, n->data.struct_decl.name,
                                      n->data.struct_decl.is_view,
                                      n->data.struct_decl.is_unique,
                                      fields, fc);
        s->is_opaque = n->data.struct_decl.is_opaque;
        s->is_c_layout = n->data.struct_decl.is_c_layout;
        s->align_bytes = (uint32_t)n->data.struct_decl.align_bytes;
        s->inv_expr = n->data.struct_decl.inv_expr
            ? arena_strdup(arena, n->data.struct_decl.inv_expr) : NULL;
    }
    mir_compute_struct_flags(m);

    /* Pass 1b: register top-level module globals so reads/writes emit explicit
     * MIR global accesses (`MIR_OP_GLOBAL_STORE`) instead of silently dropping! */
    for (ASTNode *n = root->next; n; n = n->next) {
        if (n->type != NODE_VAR_DECL || !n->data.var_decl.name) continue;
        if (mir_find_global(m, n->data.var_decl.name)) {
            char msg[192];
            snprintf(msg, sizeof(msg), "duplicate global variable '%s' in MIR module",
                     n->data.var_decl.name);
            mir_record_build_error(m, MIR_ERR_STRUCTURAL,
                                   resolve_src_line(n->line),
                                   n->data.var_decl.name, msg);
            continue;
        }
        MirGlobal *g = arena_alloc(arena, sizeof(*g));
        g->name = arena_strdup(arena, n->data.var_decl.name);
        g->type = lower_type(m, n->data_type);
        g->line = resolve_src_line(n->line);
        g->next = m->globals;
        m->globals = g;
        m->global_count++;
    }

    /* Pass 2: pre-register all extern and user function signatures so forward
     * calls resolve exact access modes, `from(...)`, and `holds(...)`. */
    for (ASTNode *n = root->next; n; n = n->next) {
        if (n->type == NODE_EXTERN_FN) {
            MirFunc *fn = mir_add_func(m, n->data.extern_fn.name,
                                       lower_type(m, n->data.extern_fn.ret_type),
                                       resolve_src_line(n->line));
            fn->is_extern = 1;
            fn->assurance.has_unverified_ffi = 1;
            fn->assurance.effect_mask |= WKY_EFF_FFI;
            for (ASTNode *arg = n->data.extern_fn.args; arg; arg = arg->next) {
                MirType *pt = lower_type(m, arg->data_type);
                MirAccessMode mode = param_access_mode(m, arg, pt);
                mir_add_local(m, fn, arg->data.var_decl.name, pt, 1, mode, (int)resolve_src_line(arg->line));
            }
        } else if (n->type == NODE_FUNC_DECL && !n->data.func.type_param_count && n->data.func.body) {
            register_function_signature(m, arena, n);
        } else if (n->type == NODE_IMPL_BLOCK && !n->data.impl.type_param_count) {
            for (ASTNode *meth = n->data.impl.methods; meth; meth = meth->next) {
                if (meth->type == NODE_FUNC_DECL && meth->data.func.body)
                    register_function_signature(m, arena, meth);
            }
        }
    }

    /* Pass 3: lower concrete function and impl-method bodies. */
    for (ASTNode *n = root->next; n; n = n->next) {
        if (n->type == NODE_FUNC_DECL && !n->data.func.type_param_count && n->data.func.body) {
            lower_function_body(m, arena, n, diags);
        } else if (n->type == NODE_IMPL_BLOCK && !n->data.impl.type_param_count) {
            for (ASTNode *meth = n->data.impl.methods; meth; meth = meth->next) {
                if (meth->type == NODE_FUNC_DECL && meth->data.func.body)
                    lower_function_body(m, arena, meth, diags);
            }
        }
    }
    return m;
}
