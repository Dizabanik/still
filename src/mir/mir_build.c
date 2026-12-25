#include "still/mir_build.h"
#include "still/diagnostics.h"
#include "still/lexer.h"
#include "still/members.h"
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

static const char *resolve_src_file(Arena *a, int raw_line, const char *fallback) {
    const char *file = fallback;
    int mapped = raw_line;
    if (raw_line > 0) still_diag_location(raw_line, &file, &mapped);
    return file ? arena_strdup(a, file) : fallback;
}

typedef struct AliasEntry {
    const char *name;
    Type *target;
    struct AliasEntry *next;
} AliasEntry;

typedef struct StructAstEntry {
    const char *name;
    ASTNode *decl;
    struct StructAstEntry *next;
} StructAstEntry;

typedef struct OverloadEntry {
    const char *source_name;
    const char *mir_name;
    MirFunc *fn;
    ASTNode *decl;
    struct OverloadEntry *next;
} OverloadEntry;

typedef struct {
    Arena *arena;
    MirModule *mod;
    AliasEntry *aliases;
    StructAstEntry *struct_asts;
    OverloadEntry *overloads;
    struct LocalBind *global_orbits;
    uint32_t overload_seq;
} BuildMod;

typedef struct LocalBind {
    const char *name;
    uint32_t local_id;
    uint32_t scope_depth;
    ASTNode *orbit;
    struct LocalBind *orbit_scope;
    int evaluating;
    struct LocalBind *next;
} LocalBind;

typedef struct ErrDeferEntry {
    ASTNode *stmt;
    uint32_t scope_depth;
    struct ErrDeferEntry *next;
} ErrDeferEntry;

typedef struct DeferCapture {
    const char *name;
    uint32_t snap_local;
    struct DeferCapture *next;
} DeferCapture;

typedef struct DeferEntry {
    ASTNode *stmt;
    uint32_t scope_depth;
    DeferCapture *captures;
    struct DeferEntry *next;
} DeferEntry;

typedef struct {
    Arena *arena;
    BuildMod *bm;
    MirModule *mod;
    MirFunc *fn;
    uint32_t cur_bb;
    uint32_t break_bb;
    uint32_t continue_bb;
    uint32_t loop_scope_depth;
    uint32_t scope_depth;
    int has_loop;
    int in_unsafe;
    int in_unchecked;
    int in_errdefer;
    int in_defer;
    LocalBind *binds;
    const char *module_name;
    const ASTNode *evaluated_place;
    MirPath evaluated_path;
    ErrDeferEntry *errdefers;
    DeferEntry *defers;
    MirDiagList *diags;
    uint32_t temp_seq;
} BuildCtx;

static void mir_record_build_error(MirModule *m, MirDiagCode code, uint32_t line,
                                   const char *fn_name, const char *msg) {
    if (!m || m->has_build_error) return;
    m->has_build_error = 1;
    m->build_err_code = code;
    m->build_err_line = line;
    m->build_err_col = m->cur_build_col ? m->cur_build_col : 1u;
    m->build_err_file = m->cur_build_file ? m->cur_build_file : m->source_file;
    m->build_err_fn = fn_name ? arena_strdup(m->arena, fn_name) : "<module>";
    m->build_err_msg = msg ? arena_strdup(m->arena, msg) : "MIR build error";
}

static const Type *resolve_alias_type(const BuildMod *bm, const Type *t) {
    uint32_t guard = 0;
    while (t && t->kind == TYPE_ALIAS && guard++ < 32) {
        if (t->inner) {
            t = t->inner;
            continue;
        }
        if (bm && t->name) {
            int found = 0;
            for (const AliasEntry *a = bm->aliases; a; a = a->next) {
                if (!strcmp(a->name, t->name)) {
                    t = a->target;
                    found = 1;
                    break;
                }
            }
            if (found) continue;
        }
        break;
    }
    return t;
}

static ASTNode *find_struct_ast(const BuildMod *bm, const char *name) {
    if (!bm || !name) return NULL;
    for (const StructAstEntry *e = bm->struct_asts; e; e = e->next)
        if (!strcmp(e->name, name)) return e->decl;
    return NULL;
}

static MirType *lower_type_bm(BuildMod *bm, const Type *t, uint32_t line, const char *fn_name) {
    MirModule *m = bm->mod;
    t = resolve_alias_type(bm, t);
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
    case TYPE_F16:    res = mir_type_prim(m, MIR_TY_F16); break;
    case TYPE_BF16:   res = mir_type_prim(m, MIR_TY_BF16); break;
    case TYPE_F32:    res = mir_type_prim(m, MIR_TY_F32); break;
    case TYPE_F64:    res = mir_type_prim(m, MIR_TY_F64); break;
    case TYPE_OWNER:  res = mir_type_owner(m, lower_type_bm(bm, t->inner, line, fn_name)); break;
    case TYPE_HEAP:   res = mir_type_heap(m, lower_type_bm(bm, t->inner, line, fn_name)); break;
    case TYPE_SHARED: res = mir_type_shared(m, lower_type_bm(bm, t->inner, line, fn_name), 0); break;
    case TYPE_ATOMIC_SHARED: res = mir_type_shared(m, lower_type_bm(bm, t->inner, line, fn_name), 1); break;
    case TYPE_VEC:    res = mir_type_vec(m, lower_type_bm(bm, t->inner, line, fn_name)); break;
    case TYPE_REF:
        res = mir_type_view_ref(m, t->origin_access == 2 ? MIR_ORIGIN_MUT : MIR_ORIGIN_READ,
                                lower_type_bm(bm, t->inner, line, fn_name));
        break;
    case TYPE_SLICE:
        res = mir_type_view_slice(m, t->origin_access == 2 ? MIR_ORIGIN_MUT : MIR_ORIGIN_READ,
                                  lower_type_bm(bm, t->inner, line, fn_name));
        break;
    case TYPE_ARRAY:
        res = mir_type_array(m, lower_type_bm(bm, t->inner, line, fn_name),
                             t->array_len > 0 ? (uint64_t)t->array_len : 0);
        break;
    case TYPE_OPTION: res = mir_type_option(m, lower_type_bm(bm, t->inner, line, fn_name)); break;
    case TYPE_RESULT:
        res = mir_type_result(m, lower_type_bm(bm, t->inner, line, fn_name),
                              lower_type_bm(bm, t->error, line, fn_name));
        break;
    case TYPE_PTR:
    case TYPE_AMP:
        if (t->borrowed) {
            res = mir_type_view_ref(m, MIR_ORIGIN_MUT, lower_type_bm(bm, t->inner, line, fn_name));
        } else {
            res = mir_type_prim(m, MIR_TY_RAW_PTR);
            res->inner = t->inner ? lower_type_bm(bm, t->inner, line, fn_name) : mir_type_prim(m, MIR_TY_U8);
        }
        break;
    case TYPE_STRUCT: {
        MirStruct *s = t->name ? mir_find_struct(m, t->name) : NULL;
        res = mir_type_struct(m, t->name ? t->name : "anon", s ? s->is_view : 0);
        break;
    }
    case TYPE_ALIAS: {
        /* Fallback if unresolved alias names a struct or enum. */
        if (t->name && mir_find_enum(m, t->name)) {
            res = mir_type_prim(m, MIR_TY_ENUM);
            res->name = arena_strdup(m->arena, t->name);
        } else {
            MirStruct *s = t->name ? mir_find_struct(m, t->name) : NULL;
            res = mir_type_struct(m, t->name ? t->name : "anon", s ? s->is_view : 0);
        }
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
            ps[i].type = lower_type_bm(bm, t->arguments[i], line, fn_name);
            ps[i].mode = (t->arguments[i] && t->arguments[i]->borrowed) ? MIR_MODE_MUT : MIR_MODE_COPY;
        }
        res = mir_type_callback(m, ps, cnt, lower_type_bm(bm, t->inner, line, fn_name), NULL, 0);
        break;
    }
    case TYPE_CHAN:
        mir_record_build_error(m, MIR_ERR_STRUCTURAL, line, fn_name,
                               "legacy `chan<T>` type has been removed; use verified OS-thread `thread_send` channels");
        res = mir_type_prim(m, MIR_TY_I64);
        break;
    case TYPE_ARENA:
        mir_record_build_error(m, MIR_ERR_STRUCTURAL, line, fn_name,
                               "legacy `arena` type has been removed; use `unique struct` with deterministic drops");
        res = mir_type_prim(m, MIR_TY_I64);
        break;
    case TYPE_INTERFACE_BOX:
    case TYPE_INTERFACE_VIEW:
        mir_record_build_error(m, MIR_ERR_STRUCTURAL, line, fn_name,
                               "legacy dynamic `dyn<I>`/`view<I>` interface types have been removed; use concrete generics or `callback<...>`");
        res = mir_type_prim(m, MIR_TY_I64);
        break;
    case TYPE_SET:
        mir_record_build_error(m, MIR_ERR_STRUCTURAL, line, fn_name,
                               "legacy `set<T>` type has been removed; use `vec(T)` or fixed arrays");
        res = mir_type_prim(m, MIR_TY_I64);
        break;
    case TYPE_HANDLE:
    case TYPE_RESOURCE:
        mir_record_build_error(m, MIR_ERR_STRUCTURAL, line, fn_name,
                               "legacy `handle`/`resource` descriptor types have been removed; use `unique struct`");
        res = mir_type_prim(m, MIR_TY_I64);
        break;
    }
    if (res && t->is_secret) res->is_secret = 1;
    return res;
}

static MirType *lower_type(BuildCtx *ctx, const Type *t, uint32_t line) {
    return lower_type_bm(ctx->bm, t, line, ctx->fn ? ctx->fn->name : "<module>");
}

static const MirGlobal *mir_find_global(const MirModule *m, const char *name) {
    if (!m || !name) return NULL;
    for (const MirGlobal *g = m->globals; g; g = g->next)
        if (!strcmp(g->name, name)) return g;
    return NULL;
}

static LocalBind *lookup_binding(BuildCtx *ctx, const char *name) {
    if (!name) return NULL;
    for (LocalBind *b = ctx->binds; b; b = b->next) {
        if (b->name && !strcmp(b->name, name)) return b;
    }
    return NULL;
}

static uint32_t lookup_local(BuildCtx *ctx, const char *name) {
    const LocalBind *b = lookup_binding(ctx, name);
    return b ? b->local_id : MIR_NO_LOCAL;
}

static LocalBind *lookup_orbit(BuildCtx *ctx, const char *name) {
    LocalBind *b = lookup_binding(ctx, name);
    if (b) return b->orbit ? b : NULL;
    for (b = ctx->bm->global_orbits; b; b = b->next)
        if (!strcmp(b->name, name)) return b;
    return NULL;
}

static uint32_t lookup_or_bind_global(BuildCtx *ctx, const char *name, uint32_t line) {
    uint32_t id = lookup_local(ctx, name);
    if (id != MIR_NO_LOCAL) return id;
    const MirGlobal *g = mir_find_global(ctx->mod, name);
    if (!g) return MIR_NO_LOCAL;
    for (uint32_t i = 0; i < ctx->fn->local_count; ++i)
        if (ctx->fn->locals[i].is_global && !strcmp(ctx->fn->locals[i].name, g->name)) return i;
    id = mir_add_local(ctx->mod, ctx->fn, g->name, g->type, 0, MIR_MODE_COPY, (int)line);
    ctx->fn->locals[id].is_global = 1;
    ctx->fn->locals[id].is_const = g->is_const;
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
    b->name = name ? arena_strdup(ctx->arena, name) : NULL;
    b->local_id = id;
    b->scope_depth = ctx->scope_depth;
    b->next = ctx->binds;
    ctx->binds = b;
}

static uint32_t new_temp(BuildCtx *ctx, MirType *type, uint32_t line) {
    char name[32];
    snprintf(name, sizeof(name), "_t%u", ctx->temp_seq++);
    uint32_t id = mir_add_local(ctx->mod, ctx->fn, name, type, 0, MIR_MODE_COPY, (int)line);
    ctx->fn->locals[id].is_temp = 1;
    if (ctx->mod && ctx->mod->emitting_ghost) ctx->fn->locals[id].is_ghost = 1;
    if (mir_type_has_destructor(ctx->mod, type)) bind_local(ctx, NULL, id);
    return id;
}

static int is_int_type(const MirType *t) {
    if (!t) return 0;
    return t->kind == MIR_TY_I8 || t->kind == MIR_TY_I16 || t->kind == MIR_TY_I32 || t->kind == MIR_TY_I64 ||
           t->kind == MIR_TY_U8 || t->kind == MIR_TY_U16 || t->kind == MIR_TY_U32 || t->kind == MIR_TY_U64 ||
           t->kind == MIR_TY_CHAR;
}

static int is_float_type(const MirType *t) {
    if (!t) return 0;
    return t->kind == MIR_TY_F16 || t->kind == MIR_TY_BF16 ||
           t->kind == MIR_TY_F32 || t->kind == MIR_TY_F64;
}

static int is_byte_slice_type(const MirType *t) {
    return t && t->kind == MIR_TY_VIEW_SLICE && t->inner &&
           (t->inner->kind == MIR_TY_U8 || t->inner->kind == MIR_TY_CHAR);
}

static int int_rank(const MirType *t) {
    if (!t) return 0;
    switch (t->kind) {
    case MIR_TY_BOOL: return 1;
    case MIR_TY_I8: case MIR_TY_U8: case MIR_TY_CHAR: return 2;
    case MIR_TY_I16: case MIR_TY_U16: return 3;
    case MIR_TY_I32: case MIR_TY_U32: case MIR_TY_ENUM: return 4;
    case MIR_TY_I64: case MIR_TY_U64: return 5;
    case MIR_TY_F16: case MIR_TY_BF16: return 6;
    case MIR_TY_F32: return 7;
    case MIR_TY_F64: return 8;
    default: return 0;
    }
}

static int signed_integer_type(const MirType *t) {
    return t->kind == MIR_TY_I8 || t->kind == MIR_TY_I16 ||
           t->kind == MIR_TY_I32 || t->kind == MIR_TY_I64;
}

static unsigned integer_width(const MirType *t) {
    return 8u << (int_rank(t) - 2);
}

static int integer_fits(const MirType *t, __int128 value) {
    int is_signed = signed_integer_type(t);
    __int128 limit = (__int128)1 << (integer_width(t) - (unsigned)is_signed);
    return value >= (is_signed ? -limit : 0) && value < limit;
}

static __int128 literal_integer_value(const MirType *t, int64_t bits) {
    return signed_integer_type(t) ? (__int128)bits : (__int128)(uint64_t)bits;
}

static int requires_checked_conversion(const MirType *src, const MirType *dst) {
    if (!src || !is_int_type(dst)) return 0;
    if (is_float_type(src)) return 1;
    if (!is_int_type(src)) return 0;
    int from_signed = signed_integer_type(src);
    int to_signed = signed_integer_type(dst);
    int from_rank = int_rank(src), to_rank = int_rank(dst);
    return to_rank < from_rank || (from_signed && !to_signed) ||
        (!from_signed && to_signed && to_rank == from_rank);
}

static uint32_t checked_conversion(BuildCtx *ctx, MirPath source, MirType *dst, uint32_t line) {
    uint32_t local = new_temp(ctx, dst, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CAST, .line = line, .dst_local = local, .cast_type = dst,
        .int_imm = MIR_CAST_CHECKED, .has_src_path = 1, .src_path = source
    });
    return local;
}

static MirType *promote_numeric(MirModule *m, MirType *a, MirType *b) {
    if (!a) return b ? b : mir_type_prim(m, MIR_TY_I32);
    if (!b) return a;
    if (a->kind == b->kind) return a;
    int ra = int_rank(a), rb = int_rank(b);
    if (ra > rb) return a;
    if (rb > ra) return b;
    /* Same rank: prefer unsigned if one is unsigned and one is signed? In C/Whisky,
     * unsigned wins at same width (e.g. u64 & 15 where 15 is i32 -> u64; u32 + i32 -> u32). */
    if (a->kind == MIR_TY_U64 || b->kind == MIR_TY_U64) return mir_type_prim(m, MIR_TY_U64);
    if (a->kind == MIR_TY_U32 || b->kind == MIR_TY_U32) return mir_type_prim(m, MIR_TY_U32);
    if (a->kind == MIR_TY_U16 || b->kind == MIR_TY_U16) return mir_type_prim(m, MIR_TY_U16);
    if (a->kind == MIR_TY_U8 || b->kind == MIR_TY_U8) return mir_type_prim(m, MIR_TY_U8);
    return a;
}

static uint32_t ensure_bool(BuildCtx *ctx, uint32_t val_id, uint32_t line) {
    if (val_id == MIR_NO_LOCAL || val_id >= ctx->fn->local_count) {
        uint32_t f = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_CONST_BOOL, .line = line, .dst_local = f, .int_imm = 0
        });
        return f;
    }
    MirType *vt = ctx->fn->locals[val_id].type;
    if (vt && vt->kind == MIR_TY_BOOL) return val_id;
    MirType *zt = vt ? vt : mir_type_prim(ctx->mod, MIR_TY_I32);
    uint32_t z = new_temp(ctx, zt, line);
    if (is_float_type(zt)) {
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_CONST_FLOAT, .line = line, .dst_local = z, .float_imm = 0.0
        });
    } else if (zt->kind == MIR_TY_RAW_PTR || zt->kind == MIR_TY_CALLBACK) {
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_CONST_NULL, .line = line, .dst_local = z, .is_static_origin = 1
        });
    } else {
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_CONST_INT, .line = line, .dst_local = z, .int_imm = 0
        });
    }
    uint32_t b = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CMP, .sub_op = MIR_CMP_NE, .line = line, .dst_local = b,
        .has_src_path = 1, .src_path = mir_path_local(val_id),
        .has_src2_path = 1, .src2_path = mir_path_local(z)
    });
    return b;
}

static void emit_scope_drops_down_to(BuildCtx *ctx, uint32_t min_depth, uint32_t line) {
    for (LocalBind *b = ctx->binds; b; b = b->next) {
        if (b->scope_depth < min_depth) continue;
        uint32_t id = b->local_id;
        if (id >= ctx->fn->local_count) continue;
        const MirLocal *l = &ctx->fn->locals[id];
        if (l->is_param || l->is_global || l->is_ghost) continue;
        /* Even a Copy local can be the backing storage of a live borrow. */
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

static void emit_defers_down_to(BuildCtx *ctx, uint32_t min_depth) {
    if (ctx->in_defer || !ctx->defers) return;
    ctx->in_defer = 1;
    for (DeferEntry *e = ctx->defers; e && e->scope_depth >= min_depth; e = e->next) {
        LocalBind *saved = ctx->binds;
        for (DeferCapture *cap = e->captures; cap; cap = cap->next) {
            LocalBind *cb = arena_alloc(ctx->arena, sizeof(*cb));
            cb->name = cap->name;
            cb->local_id = cap->snap_local;
            cb->scope_depth = ctx->scope_depth;
            cb->next = ctx->binds;
            ctx->binds = cb;
        }
        lower_stmt(ctx, e->stmt);
        ctx->binds = saved;
        if (ctx->fn->blocks[ctx->cur_bb].term.kind != MIR_TERM_NONE) break;
    }
    ctx->in_defer = 0;
}

static int field_index_of(const MirModule *m, const MirType *base, const char *field) {
    if (!base || !field) return -1;
    while (base && (base->kind == MIR_TY_VIEW_REF || base->kind == MIR_TY_OWNER ||
                    base->kind == MIR_TY_HEAP || base->kind == MIR_TY_SHARED ||
                    base->kind == MIR_TY_ATOMIC_SHARED || base->kind == MIR_TY_RAW_PTR))
        base = base->inner;
    if (!base || base->kind != MIR_TY_STRUCT) return -1;
    const MirStruct *s = mir_find_struct(m, base->name);
    if (!s) return -1;
    for (uint32_t i = 0; i < s->field_count; ++i) {
        if (!strcmp(s->fields[i].name, field)) return (int)i;
    }
    return -1;
}

/* Resolve direct or promoted embedded field path on a struct type. */
static int append_struct_field_path(BuildCtx *ctx, const MirType *base, const char *field,
                                    MirPath *path_inout, uint32_t depth) {
    if (!base || !field || depth > 8) return 0;
    while (base && (base->kind == MIR_TY_VIEW_REF || base->kind == MIR_TY_OWNER ||
                    base->kind == MIR_TY_HEAP || base->kind == MIR_TY_SHARED ||
                    base->kind == MIR_TY_ATOMIC_SHARED || base->kind == MIR_TY_RAW_PTR))
        base = base->inner;
    if (!base || base->kind != MIR_TY_STRUCT) return 0;
    const MirStruct *s = mir_find_struct(ctx->mod, base->name);
    if (!s) return 0;
    for (uint32_t i = 0; i < s->field_count; ++i) {
        if (!strcmp(s->fields[i].name, field)) {
            *path_inout = mir_path_field(ctx->arena, *path_inout, i);
            return 1;
        }
    }
    /* Check embedded struct fields. */
    ASTNode *sdecl = find_struct_ast(ctx->bm, s->name);
    if (!sdecl) return 0;
    uint32_t fi = 0;
    for (ASTNode *f = sdecl->data.struct_decl.fields; f && fi < s->field_count; f = f->next, ++fi) {
        if (!f->is_embedded) continue;
        MirPath trial = mir_path_field(ctx->arena, *path_inout, fi);
        if (append_struct_field_path(ctx, s->fields[fi].type, field, &trial, depth + 1)) {
            *path_inout = trial;
            return 1;
        }
    }
    return 0;
}

static MirType *mir_path_type(const BuildCtx *ctx, const MirPath *p) {
    if (!p || p->root_local >= ctx->fn->local_count) return NULL;
    MirType *t = ctx->fn->locals[p->root_local].type;
    for (uint32_t i = 0; i < p->proj_count && t; ++i) {
        if (p->projs[i].kind == MIR_PROJ_FIELD) {
            while (t && (t->kind == MIR_TY_VIEW_REF || t->kind == MIR_TY_OWNER ||
                         t->kind == MIR_TY_HEAP || t->kind == MIR_TY_SHARED ||
                         t->kind == MIR_TY_ATOMIC_SHARED || t->kind == MIR_TY_RAW_PTR))
                t = t->inner;
            if (!t || t->kind != MIR_TY_STRUCT) return NULL;
            const MirStruct *s = mir_find_struct(ctx->mod, t->name);
            if (!s || p->projs[i].field_index >= s->field_count) return NULL;
            t = s->fields[p->projs[i].field_index].type;
        } else if (p->projs[i].kind == MIR_PROJ_INDEX) {
            if (t->kind == MIR_TY_VIEW_REF && t->inner) t = t->inner;
            if (t && (t->kind == MIR_TY_ARRAY || t->kind == MIR_TY_VEC ||
                      t->kind == MIR_TY_VIEW_SLICE || t->kind == MIR_TY_OWNER ||
                      t->kind == MIR_TY_RAW_PTR))
                t = t->inner;
            else return NULL;
        } else if (p->projs[i].kind == MIR_PROJ_DEREF) {
            t = t->inner;
        } else {
            return NULL;
        }
    }
    return t;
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
static uint32_t lower_expr_as(BuildCtx *ctx, ASTNode *n, MirType *expected_ty);

static MirSymExpr lower_sym_index(BuildCtx *ctx, ASTNode *idx) {
    if (!idx) return mir_sym_unknown();
    if (idx->type == NODE_LITERAL) return mir_sym_const((int64_t)idx->data.literal.i64_val);
    if (idx->type == NODE_VAR_REF) {
        const MirGlobal *g = mir_find_global(ctx->mod, idx->data.var_ref.name);
        if (g && g->is_const && g->init_kind == 1)
            return mir_sym_const(g->init_int);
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
    if (n == ctx->evaluated_place) {
        *out_path = ctx->evaluated_path;
        return 1;
    }
    if (n->type == NODE_VAR_REF) {
        if (lookup_orbit(ctx, n->data.var_ref.name)) return 0;
        uint32_t line = resolve_src_line(n->line);
        uint32_t id = lookup_or_bind_global(ctx, n->data.var_ref.name, line);
        if (id == MIR_NO_LOCAL) return 0;
        *out_path = mir_path_local(id);
        return 1;
    }
    if (n->type == NODE_MEMBER_ACCESS) {
        if (n->data.member_access.member &&
            (!strcmp(n->data.member_access.member, "len") ||
             !strcmp(n->data.member_access.member, "data"))) {
            /* Check if the base is a slice/vec/array (virtual property, not a struct field). */
            MirPath probe;
            if (lower_path(ctx, n->data.member_access.object, &probe)) {
                MirType *bt = mir_path_type(ctx, &probe);
                MirType *unw = bt;
                if (unw && unw->kind == MIR_TY_VIEW_REF && unw->inner) unw = unw->inner;
                if (unw && (unw->kind == MIR_TY_VIEW_SLICE || unw->kind == MIR_TY_VEC ||
                            unw->kind == MIR_TY_ARRAY))
                    return 0; /* Handled as MIR_OP_SLICE_LEN / __wky_slice_data in lower_expr */
            }
        }
        MirPath base;
        if (!lower_path(ctx, n->data.member_access.object, &base)) return 0;
        MirType *bt = mir_path_type(ctx, &base);
        MirPath next = base;
        if (append_struct_field_path(ctx, bt, n->data.member_access.member, &next, 0)) {
            *out_path = next;
            return 1;
        }
        return 0;
    }
    if (n->type == NODE_INDEX) {
        if (n->data.index.overload_name || n->data.index.setter_name) return 0;
        MirPath base;
        if (!lower_path(ctx, n->data.index.object, &base)) {
            uint32_t obj_l = lower_expr(ctx, n->data.index.object);
            if (obj_l == MIR_NO_LOCAL) return 0;
            base = mir_path_local(obj_l);
        }
        MirType *base_type = mir_path_type(ctx, &base);
        if (base_type && base_type->kind == MIR_TY_RAW_PTR && !ctx->in_unsafe && !ctx->fn->is_unsafe)
            mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, resolve_src_line(n->line), ctx->fn->name,
                                   "indexing a raw pointer requires an unsafe block");
        MirSymExpr sym = lower_sym_index(ctx, n->data.index.index);
        if (base_type && base_type->kind == MIR_TY_VIEW_REF && base_type->inner &&
            base_type->inner->kind != MIR_TY_ARRAY && base_type->inner->kind != MIR_TY_VEC &&
            base_type->inner->kind != MIR_TY_VIEW_SLICE) {
            if (sym.kind != MIR_SYM_CONST || sym.value != 0)
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, resolve_src_line(n->line), ctx->fn->name,
                                       "borrowed pointer addresses one value; only index zero is allowed");
            *out_path = mir_path_deref(ctx->arena, base);
            return 1;
        }
        *out_path = mir_path_index(ctx->arena, base, sym);
        return 1;
    }
    if (n->type == NODE_DEREF) {
        MirPath base;
        if (!lower_path(ctx, n->data.deref.expr, &base)) {
            uint32_t ptr_l = lower_expr(ctx, n->data.deref.expr);
            if (ptr_l == MIR_NO_LOCAL) return 0;
            base = mir_path_local(ptr_l);
        }
        MirType *base_type = mir_path_type(ctx, &base);
        if (base_type && base_type->kind == MIR_TY_RAW_PTR && !ctx->in_unsafe && !ctx->fn->is_unsafe)
            mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, resolve_src_line(n->line), ctx->fn->name,
                                   "dereferencing a raw pointer requires an unsafe block");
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

/* --- Auto-declaration of __wky_print_*, stdc.*, and std.* runtime calls --- */
static MirFunc *ensure_runtime_print_fn(MirModule *m, const char *name) {
    MirFunc *ex = mir_find_func(m, name);
    if (ex) return ex;
    MirType *v = mir_type_prim(m, MIR_TY_VOID);
    MirType *p = mir_type_prim(m, MIR_TY_RAW_PTR);
    MirType *i8 = mir_type_prim(m, MIR_TY_I8);
    MirType *i32 = mir_type_prim(m, MIR_TY_I32);
    MirType *i64 = mir_type_prim(m, MIR_TY_I64);
    MirType *u64 = mir_type_prim(m, MIR_TY_U64);
    MirType *f64 = mir_type_prim(m, MIR_TY_F64);
    MirFunc *fn = NULL;
    if (!strcmp(name, "__wky_flush") || !strcmp(name, "__wky_print_nl")) {
        fn = mir_add_func(m, name, v, 0);
    } else if (!strcmp(name, "__wky_print_str")) {
        fn = mir_add_func(m, name, v, 0);
        mir_add_local(m, fn, "s", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "len", i64, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "__wky_print_cstr")) {
        fn = mir_add_func(m, name, v, 0);
        mir_add_local(m, fn, "s", p, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "__wky_print_char")) {
        fn = mir_add_func(m, name, v, 0);
        mir_add_local(m, fn, "c", i8, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "__wky_print_bool")) {
        fn = mir_add_func(m, name, v, 0);
        mir_add_local(m, fn, "b", i32, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "__wky_print_i64")) {
        fn = mir_add_func(m, name, v, 0);
        mir_add_local(m, fn, "v", i64, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "__wky_print_u64")) {
        fn = mir_add_func(m, name, v, 0);
        mir_add_local(m, fn, "v", u64, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "__wky_print_f64")) {
        fn = mir_add_func(m, name, v, 0);
        mir_add_local(m, fn, "v", f64, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "__wky_print_f64_prec")) {
        fn = mir_add_func(m, name, v, 0);
        mir_add_local(m, fn, "v", f64, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "prec", i32, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "__wky_print_hex")) {
        fn = mir_add_func(m, name, v, 0);
        mir_add_local(m, fn, "u", u64, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "up", i32, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "__wky_print_pad_i64")) {
        fn = mir_add_func(m, name, v, 0);
        mir_add_local(m, fn, "v", i64, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "w", i32, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "pad", i8, 1, MIR_MODE_COPY, 0);
    } else {
        return NULL;
    }
    fn->is_extern = 1;
    fn->assurance.effect_mask |= WKY_EFF_STDOUT;
    m->uses_print = 1;
    return fn;
}

static MirFunc *ensure_stdc_fn(MirModule *m, const char *name) {
    MirFunc *ex = mir_find_func(m, name);
    if (ex) return ex;
    MirType *v = mir_type_prim(m, MIR_TY_VOID);
    MirType *p = mir_type_prim(m, MIR_TY_RAW_PTR);
    MirType *i32 = mir_type_prim(m, MIR_TY_I32);
    MirType *i64 = mir_type_prim(m, MIR_TY_I64);
    MirType *f64 = mir_type_prim(m, MIR_TY_F64);
    MirFunc *fn = NULL;
    if (!strcmp(name, "printf") || !strcmp(name, "scanf")) {
        fn = mir_add_func(m, name, i32, 0);
        mir_add_local(m, fn, "fmt", p, 1, MIR_MODE_COPY, 0);
        fn->is_variadic = 1;
    } else if (!strcmp(name, "fprintf") || !strcmp(name, "sprintf")) {
        fn = mir_add_func(m, name, i32, 0);
        mir_add_local(m, fn, "dst", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "fmt", p, 1, MIR_MODE_COPY, 0);
        fn->is_variadic = 1;
    } else if (!strcmp(name, "snprintf")) {
        fn = mir_add_func(m, name, i32, 0);
        mir_add_local(m, fn, "dst", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "sz", i64, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "fmt", p, 1, MIR_MODE_COPY, 0);
        fn->is_variadic = 1;
    } else if (!strcmp(name, "puts") || !strcmp(name, "atoi") || !strcmp(name, "unlink") || !strcmp(name, "rmdir") || !strcmp(name, "system") || !strcmp(name, "remove")) {
        fn = mir_add_func(m, name, i32, 0);
        mir_add_local(m, fn, "a0", p, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "putchar") || !strcmp(name, "abs") || !strcmp(name, "close")) {
        fn = mir_add_func(m, name, i32, 0);
        mir_add_local(m, fn, "a0", i32, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "strlen") || !strcmp(name, "atol")) {
        fn = mir_add_func(m, name, i64, 0);
        mir_add_local(m, fn, "s", p, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "strcmp")) {
        fn = mir_add_func(m, name, i32, 0);
        mir_add_local(m, fn, "a", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "b", p, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "strncmp") || !strcmp(name, "memcmp")) {
        fn = mir_add_func(m, name, i32, 0);
        mir_add_local(m, fn, "a", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "b", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "n", i64, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "strcpy") || !strcmp(name, "strcat") || !strcmp(name, "strstr") || !strcmp(name, "fopen")) {
        fn = mir_add_func(m, name, p, 0);
        mir_add_local(m, fn, "a", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "b", p, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "strncpy") || !strcmp(name, "memcpy") || !strcmp(name, "memmove")) {
        fn = mir_add_func(m, name, p, 0);
        mir_add_local(m, fn, "a", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "b", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "n", i64, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "memset")) {
        fn = mir_add_func(m, name, p, 0);
        mir_add_local(m, fn, "a", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "c", i32, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "n", i64, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "strchr")) {
        fn = mir_add_func(m, name, p, 0);
        mir_add_local(m, fn, "s", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "c", i32, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "malloc")) {
        fn = mir_add_func(m, name, p, 0);
        mir_add_local(m, fn, "n", i64, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "calloc")) {
        fn = mir_add_func(m, name, p, 0);
        mir_add_local(m, fn, "nmemb", i64, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "sz", i64, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "realloc")) {
        fn = mir_add_func(m, name, p, 0);
        mir_add_local(m, fn, "ptr", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "sz", i64, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "free")) {
        fn = mir_add_func(m, name, v, 0);
        mir_add_local(m, fn, "ptr", p, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "exit")) {
        fn = mir_add_func(m, name, v, 0);
        mir_add_local(m, fn, "code", i32, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "abort")) {
        fn = mir_add_func(m, name, v, 0);
    } else if (!strcmp(name, "fclose") || !strcmp(name, "fflush")) {
        fn = mir_add_func(m, name, i32, 0);
        mir_add_local(m, fn, "fp", p, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "fread") || !strcmp(name, "fwrite")) {
        fn = mir_add_func(m, name, i64, 0);
        mir_add_local(m, fn, "buf", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "sz", i64, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "cnt", i64, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "fp", p, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "fseek")) {
        fn = mir_add_func(m, name, i32, 0);
        mir_add_local(m, fn, "fp", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "off", i64, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "whence", i32, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "ftell")) {
        fn = mir_add_func(m, name, i64, 0);
        mir_add_local(m, fn, "fp", p, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "getenv")) {
        fn = mir_add_func(m, name, p, 0);
        mir_add_local(m, fn, "k", p, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "write") || !strcmp(name, "read")) {
        fn = mir_add_func(m, name, i64, 0);
        mir_add_local(m, fn, "fd", i32, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "buf", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "n", i64, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "sqrt") || !strcmp(name, "sin") || !strcmp(name, "cos") ||
               !strcmp(name, "tan") || !strcmp(name, "fabs") || !strcmp(name, "floor") ||
               !strcmp(name, "ceil") || !strcmp(name, "round") || !strcmp(name, "log") ||
               !strcmp(name, "exp")) {
        fn = mir_add_func(m, name, f64, 0);
        mir_add_local(m, fn, "x", f64, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "pow") || !strcmp(name, "fmin") || !strcmp(name, "fmax") || !strcmp(name, "fmod")) {
        fn = mir_add_func(m, name, f64, 0);
        mir_add_local(m, fn, "x", f64, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "y", f64, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "strtod")) {
        fn = mir_add_func(m, name, f64, 0);
        mir_add_local(m, fn, "s", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "end", p, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "strtol")) {
        fn = mir_add_func(m, name, i64, 0);
        mir_add_local(m, fn, "s", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "end", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "base", i32, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "labs")) {
        fn = mir_add_func(m, name, i64, 0);
        mir_add_local(m, fn, "x", i64, 1, MIR_MODE_COPY, 0);
    } else {
        /* Generic C extern fallback (variadic i32) for other stdc.* symbols */
        fn = mir_add_func(m, name, i32, 0);
        fn->is_variadic = 1;
    }
    fn->is_extern = 1;
    fn->is_stdc_builtin = 1;
    fn->assurance.has_unverified_ffi = 1;
    fn->assurance.effect_mask |= WKY_EFF_FFI;
    return fn;
}

static MirFunc *ensure_std_fn(MirModule *m, const char *qual) {
    MirType *v = mir_type_prim(m, MIR_TY_VOID);
    MirType *p = mir_type_prim(m, MIR_TY_RAW_PTR);
    MirType *i32 = mir_type_prim(m, MIR_TY_I32);
    MirType *i64 = mir_type_prim(m, MIR_TY_I64);
    MirType *u8s = mir_type_view_slice(m, MIR_ORIGIN_READ, mir_type_prim(m, MIR_TY_U8));
    if (!strcmp(qual, "std.process.exit")) {
        MirFunc *fn = mir_find_func(m, "exit");
        if (!fn) {
            fn = mir_add_func(m, "exit", v, 0);
            mir_add_local(m, fn, "code", i32, 1, MIR_MODE_COPY, 0);
            fn->is_extern = 1;
            fn->assurance.effect_mask |= WKY_EFF_FFI;
        }
        return fn;
    }
    if (!strcmp(qual, "std.io.puts")) {
        MirFunc *fn = mir_find_func(m, "puts");
        if (!fn) {
            fn = mir_add_func(m, "puts", i32, 0);
            mir_add_local(m, fn, "s", p, 1, MIR_MODE_COPY, 0);
            fn->is_extern = 1;
            fn->assurance.effect_mask |= WKY_EFF_STDOUT;
        }
        return fn;
    }
    if (!strcmp(qual, "std.io.eputs")) {
        MirFunc *fn = mir_find_func(m, "__wky_std_eputs");
        if (!fn) {
            fn = mir_add_func(m, "__wky_std_eputs", i64, 0);
            mir_add_local(m, fn, "s", p, 1, MIR_MODE_COPY, 0);
            fn->is_extern = 1;
            fn->assurance.effect_mask |= WKY_EFF_STDERR;
        }
        return fn;
    }
    if (!strcmp(qual, "std.process.arg_count")) {
        MirFunc *fn = mir_find_func(m, "__wky_arg_count");
        if (!fn) {
            fn = mir_add_func(m, "__wky_arg_count", i32, 0);
            fn->is_extern = 1;
        }
        return fn;
    }
    if (!strcmp(qual, "std.process.arg_at")) {
        MirFunc *fn = mir_find_func(m, "__wky_arg_at");
        if (!fn) {
            fn = mir_add_func(m, "__wky_arg_at", u8s, 0);
            mir_add_local(m, fn, "idx", i32, 1, MIR_MODE_COPY, 0);
            fn->is_extern = 1;
            /* The OS keeps argv storage alive for the process. */
            fn->has_explicit_from = 1;
        }
        return fn;
    }
    return NULL;
}

static int extract_member_chain(const ASTNode *n, char *buf, size_t cap) {
    if (!n) return 0;
    if (n->type == NODE_VAR_REF && n->data.var_ref.name) {
        snprintf(buf, cap, "%s", n->data.var_ref.name);
        return 1;
    }
    if (n->type == NODE_MEMBER_ACCESS && n->data.member_access.member) {
        char pre[256];
        if (!extract_member_chain(n->data.member_access.object, pre, sizeof(pre))) return 0;
        snprintf(buf, cap, "%s.%s", pre, n->data.member_access.member);
        return 1;
    }
    return 0;
}

static int call_arity_matches(const MirFunc *fn, uint32_t argc) {
    return fn->is_variadic ? argc >= fn->param_count : argc == fn->param_count;
}

/* Map parameter order to source order, leaving evaluation order to the caller. */
static int map_named_arguments(const MirFunc *fn, ASTNode *const *args, uint32_t argc,
                               uint32_t *source_indices) {
    if (!call_arity_matches(fn, argc)) return 0;
    for (uint32_t i = 0; i < argc; ++i) source_indices[i] = UINT32_MAX;
    uint32_t pos = 0;
    for (uint32_t ai = 0; ai < argc; ++ai) {
        uint32_t pi = 0;
        if (args[ai]->has_arg_label) {
            for (; pi < fn->param_count; ++pi)
                if (!strcmp(fn->params[pi].name, args[ai]->arg_label)) break;
            if (pi == fn->param_count || source_indices[pi] != UINT32_MAX) return 0;
        } else {
            while (pos < argc && source_indices[pos] != UINT32_MAX) pos++;
            if (pos == argc) return 0;
            pi = pos++;
        }
        source_indices[pi] = ai;
    }
    return 1;
}

/* Match overloaded functions by source name, arity, and argument types. */
static const MirFunc *resolve_overload(BuildCtx *ctx, const char *source_name,
                                       uint32_t argc, MirType **arg_types, ASTNode *const *named_args) {
    const MirFunc *exact = NULL;
    const MirFunc *compat = NULL;
    const MirFunc *any_name = NULL;
    uint32_t *source_indices = named_args ? arena_alloc(ctx->arena, argc * sizeof(*source_indices)) : NULL;
    int compat_score_best = -1;
    for (const OverloadEntry *e = ctx->bm->overloads; e; e = e->next) {
        if (strcmp(e->source_name, source_name)) continue;
        any_name = e->fn;
        const MirFunc *f = e->fn;
        if (!call_arity_matches(f, argc)) continue;
        if (named_args && !map_named_arguments(f, named_args, argc, source_indices)) continue;
        int all_exact = 1;
        int score = 0;
        for (uint32_t i = 0; i < f->param_count && i < argc; ++i) {
            const MirType *pt = f->params[i].type;
            const MirType *at = arg_types[named_args ? source_indices[i] : i];
            if (!pt || !at) { all_exact = 0; continue; }
            if (mir_types_equal(pt, at)) { score += 4; continue; }
            all_exact = 0;
            /* Unwrap view_ref receiver / slice decay / numeric widening */
            if (pt->kind == MIR_TY_VIEW_REF && pt->inner && mir_types_equal(pt->inner, at)) { score += 3; continue; }
            if (pt->kind == MIR_TY_VIEW_SLICE && at->kind == MIR_TY_ARRAY && pt->inner && mir_types_equal(pt->inner, at->inner)) { score += 2; continue; }
            if (is_int_type(pt) && is_int_type(at)) { score += 1; continue; }
            if (is_float_type(pt) && is_float_type(at)) { score += 1; continue; }
            score -= 10;
        }
        if (all_exact) { exact = f; break; }
        if (score > compat_score_best) { compat_score_best = score; compat = f; }
    }
    if (exact) return exact;
    if (compat) return compat;
    const MirFunc *direct = mir_find_func(ctx->mod, source_name);
    return direct ? direct : any_name;
}

/* Try resolving an enum constructor name ("Enum_Variant" or bare "Variant"). */
static int find_enum_ctor(const MirModule *m, const char *cname, const MirType *hint_ty,
                          const MirEnum **enum_out, uint32_t *var_idx_out) {
    if (!m || !cname) return 0;
    /* Priority 1: hint_ty names an enum */
    if (hint_ty && hint_ty->kind == MIR_TY_ENUM && hint_ty->name) {
        const MirEnum *e = mir_find_enum(m, hint_ty->name);
        if (e) {
            size_t elen = strlen(e->name);
            const char *vname = cname;
            if (!strncmp(cname, e->name, elen) && cname[elen] == '_')
                vname = cname + elen + 1;
            for (uint32_t i = 0; i < e->variant_count; ++i) {
                if (!strcmp(e->variants[i].name, vname)) {
                    *enum_out = e;
                    *var_idx_out = i;
                    return 1;
                }
            }
        }
    }
    /* Priority 2: qualified Enum_Variant */
    for (const MirEnum *e = m->enums; e; e = e->next) {
        size_t elen = strlen(e->name);
        if (!strncmp(cname, e->name, elen) && cname[elen] == '_') {
            const char *vname = cname + elen + 1;
            for (uint32_t i = 0; i < e->variant_count; ++i) {
                if (!strcmp(e->variants[i].name, vname)) {
                    *enum_out = e;
                    *var_idx_out = i;
                    return 1;
                }
            }
        }
    }
    /* Priority 3: bare Variant */
    for (const MirEnum *e = m->enums; e; e = e->next) {
        for (uint32_t i = 0; i < e->variant_count; ++i) {
            if (!strcmp(e->variants[i].name, cname)) {
                *enum_out = e;
                *var_idx_out = i;
                return 1;
            }
        }
    }
    return 0;
}

static uint32_t lower_match_common(BuildCtx *ctx, ASTNode *n, MirType *expected_ty, int want_value);

static uint32_t lower_expr_as_impl(BuildCtx *ctx, ASTNode *n, MirType *expected_ty);

static uint32_t borrow_call_argument(BuildCtx *ctx, const MirFunc *target, uint32_t param,
                                    MirPath path, const MirType *actual, uint32_t line) {
    if (!target || param >= target->param_count || !actual) return MIR_NO_LOCAL;
    MirType *type = target->params[param].type;
    if (!type || actual->kind == MIR_TY_VIEW_REF) return MIR_NO_LOCAL;
    int raw_receiver = type->kind == MIR_TY_RAW_PTR && param == 0 &&
                       target->has_receiver && actual->kind != MIR_TY_RAW_PTR;
    int slice = type->kind == MIR_TY_VIEW_SLICE && (actual->kind == MIR_TY_ARRAY || actual->kind == MIR_TY_VEC);
    if (type->kind != MIR_TY_VIEW_REF && !raw_receiver && !slice) return MIR_NO_LOCAL;
    uint32_t local = new_temp(ctx, type, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = slice ? MIR_OP_SUBVIEW :
              (!raw_receiver && type->access == MIR_ORIGIN_READ ? MIR_OP_LOAN_READ : MIR_OP_LOAN_MUT),
        .line = line, .dst_local = local, .has_src_path = 1, .src_path = path
    });
    return local;
}

static uint32_t lower_expr_as(BuildCtx *ctx, ASTNode *n, MirType *expected_ty) {
    if (!n) return MIR_NO_LOCAL;
    uint32_t saved_col = ctx->mod->cur_build_col;
    if (n->column > 0) ctx->mod->cur_build_col = (uint32_t)n->column;
    uint32_t r = lower_expr_as_impl(ctx, n, expected_ty);
    if (r != MIR_NO_LOCAL && requires_checked_conversion(ctx->fn->locals[r].type, expected_ty))
        r = checked_conversion(ctx, mir_path_local(r), expected_ty, resolve_src_line(n->line));
    if (expected_ty && expected_ty->kind == MIR_TY_RAW_PTR && r != MIR_NO_LOCAL) {
        MirType *actual = ctx->fn->locals[r].type;
        if (actual->kind == MIR_TY_ARRAY && mir_types_equal(expected_ty->inner, actual->inner)) {
            if (ctx->fn->locals[r].is_const) {
                mir_record_build_error(ctx->mod, MIR_ERR_EXCLUSIVITY, resolve_src_line(n->line),
                                       ctx->fn->name, "cannot decay an immutable binding to a raw pointer");
                return MIR_NO_LOCAL;
            }
            uint32_t pointer = new_temp(ctx, expected_ty, resolve_src_line(n->line));
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_LOAN_READ, .line = resolve_src_line(n->line), .dst_local = pointer,
                .has_src_path = 1, .src_path = mir_path_local(r)
            });
            r = pointer;
        }
    }
    ctx->mod->cur_build_col = saved_col;
    return r;
}

static uint32_t lower_expr(BuildCtx *ctx, ASTNode *n) {
    return lower_expr_as(ctx, n, NULL);
}

static int orbit_inst_is_pure(BuildCtx *ctx, const MirInst *in, uint32_t first_temp) {
    switch (in->op) {
    case MIR_OP_CONST_INT: case MIR_OP_CONST_FLOAT: case MIR_OP_CONST_BOOL:
    case MIR_OP_CONST_NULL: case MIR_OP_CONST_STR: case MIR_OP_COPY: case MIR_OP_LOAD:
    case MIR_OP_SIZEOF: case MIR_OP_CAST: case MIR_OP_UNOP: case MIR_OP_CMP:
    case MIR_OP_CHECKED_BINOP: case MIR_OP_WRAP_BINOP:
    case MIR_OP_ENUM_TAG: case MIR_OP_SLICE_LEN: case MIR_OP_SLICE_SUB: case MIR_OP_LOAN_READ:
        return 1;
    case MIR_OP_SUBVIEW:
        return in->dst_local < ctx->fn->local_count &&
               ctx->fn->locals[in->dst_local].type->access != MIR_ORIGIN_MUT;
    case MIR_OP_END_LOAN:
        return in->dst_local >= first_temp && in->dst_local < ctx->fn->local_count &&
               ctx->fn->locals[in->dst_local].type->access == MIR_ORIGIN_READ;
    case MIR_OP_STORE:
        return in->has_dst_path && in->dst_path.root_local >= first_temp &&
               ctx->fn->locals[in->dst_path.root_local].is_temp;
    case MIR_OP_CALL: {
        const MirFunc *target = mir_find_func(ctx->mod, in->callee_name);
        return target && !target->is_extern && !target->is_unsafe &&
               (target->is_pure || target->assurance.is_pure);
    }
    default:
        return 0;
    }
}

static uint32_t lower_orbit(BuildCtx *ctx, LocalBind *binding, uint32_t line) {
    ASTNode *decl = binding->orbit;
    if (binding->evaluating) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "a derived binding cannot depend on itself");
        return MIR_NO_LOCAL;
    }
    binding->evaluating = 1;
    LocalBind *saved = ctx->binds;
    const char *module = ctx->module_name;
    ctx->binds = binding->orbit_scope;
    ctx->module_name = decl->module_name;
    uint32_t first_block = ctx->cur_bb;
    uint32_t first_inst = ctx->fn->blocks[first_block].inst_count;
    uint32_t new_blocks = ctx->fn->block_count;
    uint32_t first_temp = ctx->fn->local_count;
    MirType *type = lower_type(ctx, decl->data_type, line);
    uint32_t value = lower_expr_as(ctx, decl->data.var_decl.init, type);
    ctx->binds = saved;
    ctx->module_name = module;
    binding->evaluating = 0;
    for (uint32_t b = first_block; b < ctx->fn->block_count; b = b == first_block ? new_blocks : b + 1) {
        const MirBlock *block = &ctx->fn->blocks[b];
        for (uint32_t i = b == first_block ? first_inst : 0; i < block->inst_count; ++i) {
            if (!orbit_inst_is_pure(ctx, &block->insts[i], first_temp)) {
                mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                       "orbit requires a side-effect-free expression");
                return MIR_NO_LOCAL;
            }
        }
    }
    if (value != MIR_NO_LOCAL && !mir_type_is_copy(ctx->mod, ctx->fn->locals[value].type)) {
        mir_record_build_error(ctx->mod, MIR_ERR_OWNERSHIP, line, ctx->fn->name,
                               "a derived binding must produce a Copy value");
        return MIR_NO_LOCAL;
    }
    return value;
}

static void check_orbit_declaration(BuildCtx *ctx, LocalBind *binding, uint32_t line) {
    uint32_t saved = ctx->cur_bb;
    ctx->cur_bb = mir_add_block(ctx->mod, ctx->fn, "orbit_check");
    (void)lower_orbit(ctx, binding, line);
    if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_UNREACHABLE, .line = line };
    ctx->cur_bb = saved;
}

static MirType *deduce_ast_type(BuildCtx *ctx, ASTNode *n, uint32_t line) {
    if (!n) return mir_type_prim(ctx->mod, MIR_TY_I32);
    if (n->data_type) return lower_type(ctx, n->data_type, line);
    if (n->type == NODE_VAR_REF && n->data.var_ref.name) {
        uint32_t id = lookup_or_bind_global(ctx, n->data.var_ref.name, line);
        if (id != MIR_NO_LOCAL && ctx->fn->locals[id].type)
            return ctx->fn->locals[id].type;
    }
    MirPath p;
    if (lower_path(ctx, n, &p)) {
        MirType *pt = mir_path_type(ctx, &p);
        if (pt) return pt;
    }
    return mir_type_prim(ctx->mod, MIR_TY_I32);
}

static void check_opaque_value_type(BuildCtx *ctx, const MirType *t, uint32_t line) {
    if (!t || t->kind != MIR_TY_STRUCT || !t->name) return;
    const MirStruct *s = mir_find_struct(ctx->mod, t->name);
    if (s && s->is_opaque) {
        char msg[256];
        snprintf(msg, sizeof(msg), "opaque C struct '%s' requires a pointer", s->name);
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
    }
}

static void check_union_access(BuildCtx *ctx, const MirPath *p, uint32_t line) {
    if (ctx->in_unsafe || ctx->fn->is_unsafe || !p || p->root_local >= ctx->fn->local_count) return;
    const MirType *t = ctx->fn->locals[p->root_local].type;
    for (uint32_t i = 0; i < p->proj_count && t; ++i) {
        if (p->projs[i].kind == MIR_PROJ_FIELD) {
            while (t && (t->kind == MIR_TY_VIEW_REF || t->kind == MIR_TY_OWNER ||
                         t->kind == MIR_TY_HEAP || t->kind == MIR_TY_RAW_PTR))
                t = t->inner;
            if (t && t->kind == MIR_TY_STRUCT && t->name) {
                const MirStruct *s = mir_find_struct(ctx->mod, t->name);
                if (s && s->is_c_union) {
                    mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                           "accessing a C union member requires an unsafe block");
                    return;
                }
                t = (s && p->projs[i].field_index < s->field_count) ? s->fields[p->projs[i].field_index].type : NULL;
            } else break;
        } else if (p->projs[i].kind == MIR_PROJ_INDEX || p->projs[i].kind == MIR_PROJ_DEREF) {
            t = t->inner;
        }
    }
}

static int validate_callback_type(const MirModule *m, const MirType *t) {
    if (!t || t->kind != MIR_TY_CALLBACK) return 1;
    for (uint32_t pass = 0; pass <= t->cb_param_count; ++pass) {
        const MirType *pt = (pass == 0) ? t->cb_ret : t->cb_params[pass - 1].type;
        if (!pt) continue;
        if (pt->kind == MIR_TY_STRUCT) {
            const MirStruct *s = mir_find_struct(m, pt->name);
            if (!s || !s->is_c_layout || s->is_opaque) return 0;
        }
    }
    return 1;
}

static uint32_t lower_expr_as_impl(BuildCtx *ctx, ASTNode *n, MirType *expected_ty) {
    if (!n) return MIR_NO_LOCAL;
    uint32_t line = resolve_src_line(n->line);
    MirType *ty = n->data_type ? lower_type(ctx, n->data_type, line)
                               : (expected_ty ? expected_ty : mir_type_prim(ctx->mod, MIR_TY_I32));

    switch (n->type) {
    case NODE_LITERAL: {
        MirType *lt = ty;
        /* Respect expected integer/float type on integer/float literals for exact width! */
        if (expected_ty &&
            ((is_int_type(expected_ty) && is_int_type(ty) &&
              integer_fits(expected_ty, literal_integer_value(ty, (int64_t)n->data.literal.i64_val))) ||
             (is_float_type(expected_ty) && (is_float_type(ty) || is_int_type(ty))))) {
            lt = expected_ty;
        }
        uint32_t dst = new_temp(ctx, lt, line);
        MirInst in = { .op = MIR_OP_CONST_INT, .line = line, .dst_local = dst,
                       .int_imm = (int64_t)n->data.literal.i64_val };
        if (is_float_type(lt)) {
            in.op = MIR_OP_CONST_FLOAT;
            in.float_imm = (n->data_type &&
                            (n->data_type->kind == TYPE_F16 || n->data_type->kind == TYPE_BF16 ||
                             n->data_type->kind == TYPE_F32 || n->data_type->kind == TYPE_F64))
                               ? n->data.literal.f_val
                               : (double)n->data.literal.i64_val;
        } else if (lt->kind == MIR_TY_BOOL) {
            in.op = MIR_OP_CONST_BOOL;
            in.int_imm = n->data.literal.i64_val ? 1 : 0;
        }
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, in);
        return dst;
    }
    case NODE_STRING_LIT: {
        MirType *st = mir_type_view_slice(ctx->mod, MIR_ORIGIN_READ,
                                          mir_type_prim(ctx->mod, MIR_TY_U8));
        uint32_t dst = new_temp(ctx, st, line);
        size_t slen = n->data.str_lit.len;
        char *copy = arena_alloc(ctx->arena, slen + 1);
        if (slen && n->data.str_lit.s_val) memcpy(copy, n->data.str_lit.s_val, slen);
        copy[slen] = '\0';
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_CONST_STR, .line = line, .dst_local = dst,
            .str_imm = copy, .str_len = slen, .is_static_origin = 1
        });
        return dst;
    }
    case NODE_VAR_REF: {
        LocalBind *orbit = lookup_orbit(ctx, n->data.var_ref.name);
        if (orbit) return lower_orbit(ctx, orbit, line);
        const char *name = n->data.var_ref.name;
        /* Check local bindings first (shadowing globals/consts/enums). */
        uint32_t id = lookup_local(ctx, name);
        if (id != MIR_NO_LOCAL) return id;
        /* Check const globals — inline their constant value directly so consts work in @pure/@secret! */
        const MirGlobal *g = mir_find_global(ctx->mod, name);
        if (g) {
            if (g->is_const && g->init_kind != 0) {
                uint32_t dst = new_temp(ctx, g->type, line);
                if (g->init_kind == 1) {
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = (g->type && g->type->kind == MIR_TY_BOOL) ? MIR_OP_CONST_BOOL : MIR_OP_CONST_INT,
                        .line = line, .dst_local = dst, .int_imm = g->init_int
                    });
                } else if (g->init_kind == 2) {
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = MIR_OP_CONST_FLOAT, .line = line, .dst_local = dst, .float_imm = g->init_float
                    });
                } else if (g->init_kind == 3) {
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = MIR_OP_CONST_STR, .line = line, .dst_local = dst,
                        .str_imm = g->init_str, .str_len = g->init_str_len, .is_static_origin = 1
                    });
                }
                return dst;
            }
            return lookup_or_bind_global(ctx, name, line);
        }
        /* Option `None` bare identifier */
        if (name && !strcmp(name, "None")) {
            MirType *ot = (expected_ty && expected_ty->kind == MIR_TY_OPTION)
                              ? expected_ty : mir_type_option(ctx->mod, mir_type_prim(ctx->mod, MIR_TY_I64));
            uint32_t dst = new_temp(ctx, ot, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ENUM_CONSTRUCT, .line = line, .dst_local = dst,
                .int_imm = 0, .variant_index = 0
            });
            return dst;
        }
        /* Payload-less enum variant */
        const MirEnum *en = NULL;
        uint32_t vidx = 0;
        if (find_enum_ctor(ctx->mod, name, expected_ty ? expected_ty : ty, &en, &vidx) &&
            en->variants[vidx].payload_count == 0) {
            MirType *et = mir_type_prim(ctx->mod, MIR_TY_ENUM);
            et->name = en->name;
            uint32_t dst = new_temp(ctx, et, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ENUM_CONSTRUCT, .line = line, .dst_local = dst,
                .int_imm = en->variants[vidx].tag, .variant_index = vidx
            });
            return dst;
        }
        /* Bare function reference as value */
        const MirFunc *fn_ref = name ? mir_find_func(ctx->mod, name) : NULL;
        if (fn_ref) {
            uint32_t pc = fn_ref->param_count;
            MirCallbackParam *ps = pc ? arena_alloc(ctx->arena, sizeof(*ps) * pc) : NULL;
            for (uint32_t i = 0; i < pc; ++i) {
                ps[i].type = fn_ref->params[i].type;
                ps[i].mode = fn_ref->params[i].mode;
            }
            MirType *cbt = mir_type_callback(ctx->mod, ps, pc, fn_ref->ret_type, NULL, 0);
            uint32_t dst = new_temp(ctx, cbt, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_FUNC_ADDR, .line = line, .dst_local = dst,
                .callee_name = fn_ref->name
            });
            return dst;
        }
        /* Hard Rule #1: FAIL CLOSED on undefined identifier (never synthesize fake globals!). */
        char msg[256];
        snprintf(msg, sizeof(msg), "undefined identifier '%s'", name ? name : "?");
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
        return MIR_NO_LOCAL;
    }
    case NODE_STRUCT_LITERAL: {
        MirType *lit_ty = (n->data_type) ? lower_type(ctx, n->data_type, line)
                                         : (expected_ty ? expected_ty : ty);
        uint32_t dst = new_temp(ctx, lit_ty, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_CONST_NULL, .line = line, .dst_local = dst, .is_static_origin = 1
        });
        if (lit_ty->kind == MIR_TY_ARRAY) {
            uint64_t pos = 0;
            for (StructInitItem *it = n->data.struct_lit.items; it; it = it->next) {
                if (it->spread_from || (it->field_name && !it->is_shorthand)) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "array initializer items must be positional");
                    return MIR_NO_LOCAL;
                }
                if (pos >= lit_ty->array_len) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "too many elements in array initializer");
                    return MIR_NO_LOCAL;
                }
                uint32_t val = lower_expr_as(ctx, it->value, lit_ty->inner);
                if (val != MIR_NO_LOCAL) {
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                        .has_dst_path = 1,
                        .dst_path = mir_path_index(ctx->arena, mir_path_local(dst), mir_sym_const((int64_t)pos)),
                        .has_src_path = 1, .src_path = mir_path_local(val)
                    });
                }
                pos++;
            }
            return dst;
        }
        /* Struct literal: first apply `..base` spread if present, then defaults, then explicit fields. */
        const MirStruct *ms = (lit_ty->kind == MIR_TY_STRUCT) ? mir_find_struct(ctx->mod, lit_ty->name) : NULL;
        if (!ms) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "aggregate initializer requires a struct or array type");
            return MIR_NO_LOCAL;
        }
        int has_spread = 0;
        for (StructInitItem *it = n->data.struct_lit.items; it; it = it->next) {
            if (it->spread_from) {
                if (has_spread) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "duplicate spread base in struct initializer");
                    return MIR_NO_LOCAL;
                }
                has_spread = 1;
                uint32_t sp = lower_expr_as(ctx, it->spread_from, lit_ty);
                if (sp != MIR_NO_LOCAL) {
                    if (!mir_types_equal(ctx->fn->locals[sp].type, lit_ty)) {
                        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                               "spread base must have the same struct type");
                        return MIR_NO_LOCAL;
                    }
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = mir_type_is_copy(ctx->mod, lit_ty) ? MIR_OP_COPY : MIR_OP_MOVE,
                        .line = line, .dst_local = dst,
                        .has_src_path = 1, .src_path = mir_path_local(sp)
                    });
                }
            }
        }
        unsigned char *set_fields = arena_alloc(ctx->arena, ms->field_count ? ms->field_count : 1);
        memset(set_fields, 0, ms->field_count);
        uint32_t pos_idx = 0;
        for (StructInitItem *it = n->data.struct_lit.items; it; it = it->next) {
            if (it->spread_from) continue;
            while (pos_idx < ms->field_count && set_fields[pos_idx]) pos_idx++;
            int fi = it->field_name ? field_index_of(ctx->mod, lit_ty, it->field_name) : (int)pos_idx;
            if (fi < 0) {
                char msg[256];
                snprintf(msg, sizeof(msg), "struct '%s' has no field '%s'",
                         lit_ty->name ? lit_ty->name : "?", it->field_name ? it->field_name : "?");
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
                continue;
            }
            if ((uint32_t)fi >= ms->field_count) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "too many fields in struct initializer");
                return MIR_NO_LOCAL;
            }
            if (set_fields[fi]) {
                char msg[256];
                snprintf(msg, sizeof(msg), "duplicate field '%s' in struct initializer", ms->fields[fi].name);
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
                return MIR_NO_LOCAL;
            }
            set_fields[fi] = 1;
            ASTNode *sdecl = find_struct_ast(ctx->bm, ms->name);
            ASTNode *decl = sdecl ? sdecl->data.struct_decl.fields : NULL;
            for (int i = 0; decl && i < fi; ++i) decl = decl->next;
            if (!wky_member_visible(decl, ctx->module_name)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "initializer cannot name a private field from another module");
                return MIR_NO_LOCAL;
            }
            MirType *fty = ms->fields[fi].type;
            uint32_t val = lower_expr_as(ctx, it->value, fty);
            if (val == MIR_NO_LOCAL) continue;
            MirPath field = mir_path_field(ctx->arena, mir_path_local(dst), (uint32_t)fi);
            if (has_spread && mir_type_has_heap_drop(ctx->mod, fty)) {
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_DROP, .line = line, .dst_local = MIR_NO_LOCAL,
                    .has_src_path = 1, .src_path = field
                });
            }
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = field,
                .has_src_path = 1, .src_path = mir_path_local(val)
            });
        }
        /* Evaluate struct field defaults for any omitted fields when no spread was given. */
        if (!has_spread) {
            ASTNode *sdecl = find_struct_ast(ctx->bm, ms->name);
            if (sdecl) {
                uint32_t fi = 0;
                for (ASTNode *f = sdecl->data.struct_decl.fields; f && fi < ms->field_count; f = f->next, ++fi) {
                    if (set_fields[fi]) continue;
                    if (!f->data.var_decl.field_default) continue;
                    uint32_t dv = lower_expr_as(ctx, f->data.var_decl.field_default, ms->fields[fi].type);
                    if (dv != MIR_NO_LOCAL) {
                        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                            .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                            .has_dst_path = 1, .dst_path = mir_path_field(ctx->arena, mir_path_local(dst), fi),
                            .has_src_path = 1, .src_path = mir_path_local(dv)
                        });
                    }
                }
            }
        }
        if (ms->destructor || mir_struct_has_inv(ctx->mod, ms)) {
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_FINISH_STRUCT, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_src_path = 1, .src_path = mir_path_local(dst)
            });
        }
        return dst;
    }
    case NODE_MEMBER_ACCESS: {
        /* Handle `.len` and `.data` on slices / arrays / Vecs */
        const char *mem = n->data.member_access.member;
        if (mem && (!strcmp(mem, "len") || !strcmp(mem, "data"))) {
            MirPath op;
            int has_p = lower_path(ctx, n->data.member_access.object, &op);
            uint32_t obj_tmp = MIR_NO_LOCAL;
            if (!has_p) {
                obj_tmp = lower_expr(ctx, n->data.member_access.object);
                if (obj_tmp != MIR_NO_LOCAL) {
                    op = mir_path_local(obj_tmp);
                    has_p = 1;
                }
            }
            if (has_p) {
                MirType *bt = mir_path_type(ctx, &op);
                MirType *unw = (bt && bt->kind == MIR_TY_VIEW_REF && bt->inner) ? bt->inner : bt;
                if (unw && (unw->kind == MIR_TY_VIEW_SLICE || unw->kind == MIR_TY_VEC ||
                            unw->kind == MIR_TY_ARRAY)) {
                    if (!strcmp(mem, "len")) {
                        uint32_t dst = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_I64), line);
                        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                            .op = MIR_OP_SLICE_LEN, .line = line, .dst_local = dst,
                            .has_src_path = 1, .src_path = op
                        });
                        return dst;
                    } else {
                        if (!ctx->in_unsafe && !ctx->fn->is_unsafe) {
                            mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                                   "cannot decay checked storage to a raw pointer outside `unsafe`");
                            return MIR_NO_LOCAL;
                        }
                        MirType *rp = mir_type_prim(ctx->mod, MIR_TY_RAW_PTR);
                        rp->inner = unw->inner ? unw->inner : mir_type_prim(ctx->mod, MIR_TY_U8);
                        uint32_t dst = new_temp(ctx, rp, line);
                        MirCallArg *arg = arena_alloc(ctx->arena, sizeof(*arg));
                        memset(arg, 0, sizeof(*arg));
                        arg->path = op;
                        arg->mode = MIR_MODE_READ;
                        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                            .op = MIR_OP_INTRINSIC, .line = line, .dst_local = dst,
                            .callee_name = "__wky_slice_data",
                            .args = arg, .arg_count = 1
                        });
                        return dst;
                    }
                }
            }
        }
        MirPath p;
        if (!lower_path(ctx, n, &p)) {
            uint32_t obj = lower_expr(ctx, n->data.member_access.object);
            if (obj == MIR_NO_LOCAL) return MIR_NO_LOCAL;
            p = mir_path_local(obj);
            MirType *ot = ctx->fn->locals[obj].type;
            if (!append_struct_field_path(ctx, ot, mem, &p, 0)) {
                char msg[256];
                snprintf(msg, sizeof(msg), "no member '%s' on expression", mem ? mem : "?");
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
                return MIR_NO_LOCAL;
            }
        }
        MirType *res_ty = mir_path_type(ctx, &p);
        if (!res_ty) res_ty = ty;
        check_union_access(ctx, &p, line);
        uint32_t dst = new_temp(ctx, res_ty, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = mir_type_is_view(ctx->mod, res_ty) ? MIR_OP_SUBVIEW : MIR_OP_LOAD,
            .line = line, .dst_local = dst, .has_src_path = 1, .src_path = p,
            .is_unchecked = ctx->in_unchecked
        });
        return dst;
    }
    case NODE_INDEX:
    case NODE_DEREF: {
        if (n->type == NODE_INDEX && n->data.index.overload_name) {
            ASTNode object = *n->data.index.object;
            ASTNode key = *n->data.index.index;
            ASTNode name = { .type = NODE_VAR_REF, .line = n->line, .column = n->column };
            name.data.var_ref.name = n->data.index.overload_name;
            object.next = &key;
            key.next = NULL;
            ASTNode call = { .type = NODE_CALL, .data_type = n->data_type,
                             .line = n->line, .column = n->column };
            call.data.call.callee = &name;
            call.data.call.args = &object;
            return lower_expr_as(ctx, &call, expected_ty);
        }
        MirPath p;
        if (!lower_path(ctx, n, &p)) {
            uint32_t obj = lower_expr(ctx, n->type == NODE_INDEX ? n->data.index.object : n->data.deref.expr);
            if (obj == MIR_NO_LOCAL) return MIR_NO_LOCAL;
            p = mir_path_local(obj);
            if (n->type == NODE_INDEX) {
                MirSymExpr sym = lower_sym_index(ctx, n->data.index.index);
                p = mir_path_index(ctx->arena, p, sym);
            } else {
                p = mir_path_deref(ctx->arena, p);
            }
        }
        MirType *res_ty = mir_path_type(ctx, &p);
        if (!res_ty) res_ty = ty;
        if (n->type == NODE_DEREF && p.root_local < ctx->fn->local_count) {
            MirType *bt = ctx->fn->locals[p.root_local].type;
            if (bt && bt->kind == MIR_TY_CALLBACK) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "callback value cannot be dereferenced");
                return MIR_NO_LOCAL;
            }
        }
        check_opaque_value_type(ctx, res_ty, line);
        uint32_t dst = new_temp(ctx, res_ty, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = mir_type_is_view(ctx->mod, res_ty) ? MIR_OP_SUBVIEW : MIR_OP_LOAD,
            .line = line, .dst_local = dst, .has_src_path = 1, .src_path = p,
            .is_unchecked = ctx->in_unchecked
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
        MirType *bt = mir_path_type(ctx, &p);
        MirType *unw = (bt && bt->kind == MIR_TY_VIEW_REF && bt->inner) ? bt->inner : bt;
        if (unw && unw->kind == MIR_TY_RAW_PTR) {
            if (!ctx->in_unsafe && !ctx->fn->is_unsafe) {
                mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                       "slicing a raw pointer requires an unsafe block");
                return MIR_NO_LOCAL;
            }
            if (!n->data.slice_index.end) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "slicing a raw pointer requires an explicit upper bound");
                return MIR_NO_LOCAL;
            }
        }
        MirType *elem_ty = (unw && unw->inner) ? unw->inner : mir_type_prim(ctx->mod, MIR_TY_U8);
        MirType *sty = mir_type_view_slice(ctx->mod, MIR_ORIGIN_READ, elem_ty);
        int64_t flags = 0;
        uint32_t start_l = MIR_NO_LOCAL, end_l = MIR_NO_LOCAL;
        if (n->data.slice_index.start) {
            start_l = lower_expr_as(ctx, n->data.slice_index.start, mir_type_prim(ctx->mod, MIR_TY_I64));
            flags |= 1;
        }
        if (n->data.slice_index.end) {
            end_l = lower_expr_as(ctx, n->data.slice_index.end, mir_type_prim(ctx->mod, MIR_TY_I64));
            flags |= 2;
        }
        if (n->data.slice_index.is_inclusive) flags |= 4;
        uint32_t dst = new_temp(ctx, sty, line);
        MirInst in = {
            .op = MIR_OP_SLICE_SUB, .line = line, .dst_local = dst,
            .has_src_path = 1, .src_path = p,
            .int_imm = flags, .is_unchecked = ctx->in_unchecked
        };
        if (start_l != MIR_NO_LOCAL) {
            in.has_src2_path = 1;
            in.src2_path = mir_path_local(start_l);
        }
        if (end_l != MIR_NO_LOCAL) {
            MirCallArg *ea = arena_alloc(ctx->arena, sizeof(*ea));
            memset(ea, 0, sizeof(*ea));
            ea->path = mir_path_local(end_l);
            ea->mode = MIR_MODE_COPY;
            in.args = ea;
            in.arg_count = 1;
        }
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, in);
        return dst;
    }
    case NODE_AMP: {
        ASTNode *target = n->data.deref.expr;
        /* Function address `&fn` for callbacks */
        if (target && target->type == NODE_VAR_REF &&
            lookup_local(ctx, target->data.var_ref.name) == MIR_NO_LOCAL &&
            !mir_find_global(ctx->mod, target->data.var_ref.name)) {
            const MirFunc *f = mir_find_func(ctx->mod, target->data.var_ref.name);
            if (!f) {
                char msg[256];
                snprintf(msg, sizeof(msg), "undefined function '%s' in '&%s'",
                         target->data.var_ref.name, target->data.var_ref.name);
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
                return MIR_NO_LOCAL;
            }
            uint32_t pc = f->param_count;
            MirCallbackParam *ps = pc ? arena_alloc(ctx->arena, sizeof(*ps) * pc) : NULL;
            for (uint32_t i = 0; i < pc; ++i) {
                ps[i].type = f->params[i].type;
                ps[i].mode = f->params[i].mode;
            }
            MirType *cbt = mir_type_callback(ctx->mod, ps, pc, f->ret_type, NULL, 0);
            uint32_t dst = new_temp(ctx, cbt, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_FUNC_ADDR, .line = line, .dst_local = dst,
                .callee_name = f->name
            });
            return dst;
        }
        MirPath p;
        if (!lower_path(ctx, target, &p)) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "cannot take address of non-lvalue expression");
            return MIR_NO_LOCAL;
        }
        /* Reject borrowing through a raw pointer */
        MirType *root_t = ctx->fn->locals[p.root_local].type;
        if (root_t && root_t->kind == MIR_TY_RAW_PTR && p.proj_count > 0 && !ctx->in_unsafe && !ctx->fn->is_unsafe) {
            mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                   "cannot borrow through a raw pointer outside `unsafe`");
            return MIR_NO_LOCAL;
        }
        MirType *pt = mir_path_type(ctx, &p);
        if (pt && pt->kind == MIR_TY_VIEW_REF) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "cannot take the address of a borrowed pointer binding");
            return MIR_NO_LOCAL;
        }
        if (ctx->fn->locals[p.root_local].is_const) {
            mir_record_build_error(ctx->mod, MIR_ERR_EXCLUSIVITY, line, ctx->fn->name,
                                   "cannot take a mutable address of an immutable binding");
            return MIR_NO_LOCAL;
        }
        if (expected_ty && expected_ty->kind == MIR_TY_RAW_PTR &&
            root_t && root_t->kind == MIR_TY_VIEW_REF) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "a borrowed pointer must keep its borrow when taking an address");
            return MIR_NO_LOCAL;
        }
        MirType *res_t = (expected_ty && expected_ty->kind == MIR_TY_RAW_PTR)
                             ? expected_ty
                             : mir_type_view_ref(ctx->mod, MIR_ORIGIN_MUT, pt ? pt : ty);
        uint32_t dst = new_temp(ctx, res_t, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_LOAN_MUT, .line = line, .dst_local = dst, .has_src_path = 1, .src_path = p,
            .address_of_storage = 1
        });
        return dst;
    }
    case NODE_SIZEOF: {
        MirType *qt = NULL;
        if (n->data.size_of.type_val)
            qt = lower_type(ctx, n->data.size_of.type_val, line);
        else if (n->data.size_of.value)
            qt = deduce_ast_type(ctx, n->data.size_of.value, line);
        else
            qt = mir_type_prim(ctx->mod, MIR_TY_I32);
        check_opaque_value_type(ctx, qt, line);
        int64_t mode = n->data.size_of.layout_field ? 2 : (n->data.size_of.measure_alignment ? 1 : 0);
        MirType *rt = expected_ty && is_int_type(expected_ty) ? expected_ty : ty;
        uint32_t dst = new_temp(ctx, rt, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_SIZEOF, .line = line, .dst_local = dst,
            .cast_type = qt, .int_imm = mode,
            .callee_name = n->data.size_of.layout_field ? arena_strdup(ctx->arena, n->data.size_of.layout_field) : NULL
        });
        return dst;
    }
    case NODE_BINARY_OP: {
        int op = n->data.bin_op.op;
        if (op == TOK_ANDAND || op == TOK_OROR) {
            MirType *bool_ty = mir_type_prim(ctx->mod, MIR_TY_BOOL);
            uint32_t dst = new_temp(ctx, bool_ty, line);
            uint32_t lhs_raw = lower_expr(ctx, n->data.bin_op.left);
            uint32_t lhs = ensure_bool(ctx, lhs_raw, line);
            uint32_t rhs_bb = mir_add_block(ctx->mod, ctx->fn, op == TOK_ANDAND ? "and_rhs" : "or_rhs");
            uint32_t short_bb = mir_add_block(ctx->mod, ctx->fn, op == TOK_ANDAND ? "and_false" : "or_true");
            uint32_t merge_bb = mir_add_block(ctx->mod, ctx->fn, "logic_merge");
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
                .kind = MIR_TERM_COND_BR, .line = line,
                .cond_local = lhs,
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
            uint32_t rhs_raw = lower_expr(ctx, n->data.bin_op.right);
            uint32_t rhs = ensure_bool(ctx, rhs_raw, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_local(dst),
                .has_src_path = 1, .src_path = mir_path_local(rhs), .has_dst_overwrite = 1
            });
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
            ctx->cur_bb = merge_bb;
            return dst;
        }
        /* Handle parser-desugared `!x` (0 == x) cleanly as MIR_OP_UNOP(MIR_UN_NOT) when bool,
         * and `~x` (x ^ -1) cleanly with operand's exact type! */
        uint32_t l = lower_expr(ctx, n->data.bin_op.left);
        MirType *lt = (l != MIR_NO_LOCAL && l < ctx->fn->local_count) ? ctx->fn->locals[l].type : NULL;
        ASTNode *rhs = n->data.bin_op.right;
        MirType *literal_hint = NULL;
        if (rhs && rhs->type == NODE_LITERAL && is_int_type(lt) &&
            is_int_type(lower_type(ctx, rhs->data_type, line))) literal_hint = lt;
        uint32_t r = lower_expr_as(ctx, rhs, literal_hint);
        MirType *rt = (r != MIR_NO_LOCAL && r < ctx->fn->local_count) ? ctx->fn->locals[r].type : NULL;
        if (n->data.bin_op.unary_negation && is_float_type(rt)) {
            uint32_t dst = new_temp(ctx, rt, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_UNOP, .sub_op = MIR_UN_NEG, .line = line, .dst_local = dst,
                .has_src_path = 1, .src_path = mir_path_local(r)
            });
            return dst;
        }
        /* If LHS was a literal (e.g. parser's synthetic `0` in `-x` or `!x`) and RHS has a wider/different type,
         * promote LHS to match RHS! */
        int is_cmp = 0, is_wrap = 0;
        MirSubOp sub = (MirSubOp)tok_to_subop(op, &is_cmp, &is_wrap);
        if (is_cmp && is_byte_slice_type(lt) && is_byte_slice_type(rt)) {
            MirType *cmp_type = mir_type_prim(ctx->mod, MIR_TY_I32);
            uint32_t order = new_temp(ctx, cmp_type, line);
            MirCallArg *args = arena_alloc(ctx->arena, sizeof(*args) * 2);
            memset(args, 0, sizeof(*args) * 2);
            args[0].path = mir_path_local(l); args[0].mode = MIR_MODE_READ;
            args[1].path = mir_path_local(r); args[1].mode = MIR_MODE_READ;
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_INTRINSIC, .line = line, .dst_local = order,
                .callee_name = "__wky_str_cmp", .args = args, .arg_count = 2
            });
            uint32_t zero = new_temp(ctx, cmp_type, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CONST_INT, .line = line, .dst_local = zero, .int_imm = 0
            });
            uint32_t dst = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CMP, .sub_op = sub, .line = line, .dst_local = dst,
                .has_src_path = 1, .src_path = mir_path_local(order),
                .has_src2_path = 1, .src2_path = mir_path_local(zero)
            });
            return dst;
        }
        if (is_byte_slice_type(lt) || is_byte_slice_type(rt)) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "byte slices support comparison; use std.text for concatenation");
            return MIR_NO_LOCAL;
        }
        /* Handle pointer/callback comparisons (ptr == 0, ptr != ptr, cb == cb) & pointer arithmetic (ptr + n). */
        if (lt && (lt->kind == MIR_TY_RAW_PTR || lt->kind == MIR_TY_CALLBACK)) {
            if (lt->kind == MIR_TY_CALLBACK && op != TOK_ISEQ && op != TOK_NOTEQ) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "callback values support only equality comparisons");
                return MIR_NO_LOCAL;
            }
            if (lt->kind == MIR_TY_RAW_PTR && (op == TOK_PLUS || op == TOK_MINUS)) {
                if (!ctx->in_unsafe && !ctx->fn->is_unsafe) {
                    mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                           "raw pointer arithmetic requires an unsafe block");
                    return MIR_NO_LOCAL;
                }
                check_opaque_value_type(ctx, lt->inner, line);
                int pointer_diff = op == TOK_MINUS && rt && rt->kind == MIR_TY_RAW_PTR &&
                    mir_types_equal(lt, rt);
                if (!pointer_diff && !is_int_type(rt)) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "unsupported raw pointer operation");
                    return MIR_NO_LOCAL;
                }
                uint32_t dst = new_temp(ctx, pointer_diff ? mir_type_prim(ctx->mod, MIR_TY_I64) : lt, line);
                MirCallArg *pargs = arena_alloc(ctx->arena, sizeof(*pargs) * 2);
                memset(pargs, 0, sizeof(*pargs) * 2);
                pargs[0].path = mir_path_local(l); pargs[0].mode = MIR_MODE_COPY;
                pargs[1].path = mir_path_local(r != MIR_NO_LOCAL ? r : 0); pargs[1].mode = MIR_MODE_COPY;
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_INTRINSIC, .line = line, .dst_local = dst,
                    .callee_name = pointer_diff ? "__wky_ptr_diff" :
                        op == TOK_PLUS ? "__wky_ptr_add" : "__wky_ptr_sub",
                    .args = pargs, .arg_count = 2
                });
                return dst;
            }
            if (op == TOK_ISEQ || op == TOK_NOTEQ) {
                if (lt->kind == MIR_TY_RAW_PTR && rt && rt->kind != MIR_TY_RAW_PTR &&
                    !(is_int_type(rt) && n->data.bin_op.right->type == NODE_LITERAL &&
                      n->data.bin_op.right->data.literal.i64_val == 0)) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "unsupported raw pointer operation: comparison requires a pointer or zero");
                    return MIR_NO_LOCAL;
                }
                if (lt->kind == MIR_TY_RAW_PTR && rt && rt->kind == MIR_TY_RAW_PTR &&
                    lt->inner && rt->inner &&
                    lt->inner->kind != MIR_TY_VOID && rt->inner->kind != MIR_TY_VOID &&
                    !mir_types_equal(lt->inner, rt->inner)) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "unsupported raw pointer operation: incompatible pointer types");
                    return MIR_NO_LOCAL;
                }
                uint32_t dst = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_CMP, .sub_op = (op == TOK_ISEQ) ? MIR_CMP_EQ : MIR_CMP_NE,
                    .line = line, .dst_local = dst,
                    .has_src_path = 1, .src_path = mir_path_local(l),
                    .has_src2_path = (r != MIR_NO_LOCAL), .src2_path = mir_path_local(r != MIR_NO_LOCAL ? r : 0)
                });
                return dst;
            }
        }
        MirType *common = promote_numeric(ctx->mod, lt, rt);
        if (n->data_type && !is_cmp) {
            MirType *ast_t = lower_type(ctx, n->data_type, line);
            if (int_rank(ast_t) > int_rank(common)) common = ast_t;
        }
        /* For shifts, result type is LHS type (not RHS shift amount type!). */
        if ((sub == MIR_BIN_SHL || sub == MIR_BIN_SHR) && lt) common = lt;
        /* Cast operands to common type if needed (keeps SMT & LLVM strictly well-typed!). */
        if (l != MIR_NO_LOCAL && lt && common && lt->kind != common->kind &&
            (is_int_type(lt) || is_float_type(lt) || lt->kind == MIR_TY_BOOL || lt->kind == MIR_TY_ENUM) &&
            (is_int_type(common) || is_float_type(common) || common->kind == MIR_TY_BOOL)) {
            uint32_t lc = new_temp(ctx, common, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CAST, .line = line, .dst_local = lc, .cast_type = common,
                .has_src_path = 1, .src_path = mir_path_local(l)
            });
            l = lc;
        }
        if (r != MIR_NO_LOCAL && rt && common && rt->kind != common->kind &&
            (is_int_type(rt) || is_float_type(rt) || rt->kind == MIR_TY_BOOL || rt->kind == MIR_TY_ENUM) &&
            (is_int_type(common) || is_float_type(common) || common->kind == MIR_TY_BOOL)) {
            uint32_t rc = new_temp(ctx, common, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CAST, .line = line, .dst_local = rc, .cast_type = common,
                .has_src_path = 1, .src_path = mir_path_local(r)
            });
            r = rc;
        }
        MirType *res_ty = is_cmp ? mir_type_prim(ctx->mod, MIR_TY_BOOL) : common;
        uint32_t dst = new_temp(ctx, res_ty, line);
        MirInst in = {
            .op = is_cmp ? MIR_OP_CMP : (is_wrap ? MIR_OP_WRAP_BINOP : MIR_OP_CHECKED_BINOP),
            .sub_op = sub, .line = line, .dst_local = dst,
            .is_unchecked = ctx->in_unchecked
        };
        if (l != MIR_NO_LOCAL) { in.has_src_path = 1; in.src_path = mir_path_local(l); }
        if (r != MIR_NO_LOCAL) { in.has_src2_path = 1; in.src2_path = mir_path_local(r); }
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, in);
        return dst;
    }
    case NODE_TERNARY: {
        uint32_t cond_raw = lower_expr(ctx, n->data.ternary.cond);
        uint32_t cond = ensure_bool(ctx, cond_raw, line);
        MirType *res_ty = n->data_type ? lower_type(ctx, n->data_type, line)
                                       : (expected_ty ? expected_ty : mir_type_prim(ctx->mod, MIR_TY_I32));
        uint32_t dst = new_temp(ctx, res_ty, line);
        uint32_t then_bb = mir_add_block(ctx->mod, ctx->fn, "tern_then");
        uint32_t else_bb = mir_add_block(ctx->mod, ctx->fn, "tern_else");
        uint32_t merge_bb = mir_add_block(ctx->mod, ctx->fn, "tern_merge");
        int neg = 0;
        MirFact *fact = extract_cond_fact(ctx, n->data.ternary.cond, &neg);
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
            .kind = MIR_TERM_COND_BR, .line = line,
            .cond_local = cond,
            .target = then_bb, .else_target = else_bb, .then_fact = fact
        };
        ctx->cur_bb = then_bb;
        uint32_t tv = lower_expr_as(ctx, n->data.ternary.then_expr, res_ty);
        if (tv != MIR_NO_LOCAL) {
            if (!n->data_type && !expected_ty && tv < ctx->fn->local_count && ctx->fn->locals[tv].type)
                ctx->fn->locals[dst].type = ctx->fn->locals[tv].type;
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_local(dst),
                .has_src_path = 1, .src_path = mir_path_local(tv), .has_dst_overwrite = 1
            });
        }
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
        ctx->cur_bb = else_bb;
        uint32_t ev = lower_expr_as(ctx, n->data.ternary.else_expr, ctx->fn->locals[dst].type);
        if (ev != MIR_NO_LOCAL) {
            MirType *tt = ctx->fn->locals[dst].type;
            MirType *et = (ev < ctx->fn->local_count) ? ctx->fn->locals[ev].type : NULL;
            if (tt && et && tt->kind == MIR_TY_CALLBACK && et->kind == MIR_TY_CALLBACK &&
                !mir_types_equal(tt, et)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "callback branches require matching signatures");
                return MIR_NO_LOCAL;
            }
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_local(dst),
                .has_src_path = 1, .src_path = mir_path_local(ev), .has_dst_overwrite = 1
            });
        }
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
        ctx->cur_bb = merge_bb;
        return dst;
    }
    case NODE_CAST: {
        ASTNode *operand = n->data.cast.val;
        /* Within unsafe code, casting a freshly taken address is a raw
         * address operation. A previously formed borrow keeps its type. */
        MirType *address_hint = NULL;
        if (operand && operand->type == NODE_AMP && (ctx->in_unsafe || ctx->fn->is_unsafe) &&
            (ty->kind == MIR_TY_RAW_PTR || is_int_type(ty)))
            address_hint = mir_type_prim(ctx->mod, MIR_TY_RAW_PTR);
        uint32_t src = lower_expr_as(ctx, operand, address_hint);
        if (src == MIR_NO_LOCAL) return MIR_NO_LOCAL;
        if (ty->kind == MIR_TY_BOOL && src != MIR_NO_LOCAL)
            return ensure_bool(ctx, src, line);
        if (requires_checked_conversion(ctx->fn->locals[src].type, ty))
            return checked_conversion(ctx, mir_path_local(src), ty, line);
        uint32_t dst = new_temp(ctx, ty, line);
        MirInst in = { .op = MIR_OP_CAST, .line = line, .dst_local = dst, .cast_type = ty };
        if (src != MIR_NO_LOCAL) { in.has_src_path = 1; in.src_path = mir_path_local(src); }
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, in);
        return dst;
    }
    case NODE_CALL: {
        ASTNode *callee = n->data.call.callee;
        /* Check qualified `stdc.*` and `std.*` member-chain calls first! */
        char qual[256] = "";
        const MirFunc *resolved_builtin_fn = NULL;
        if (callee && callee->type == NODE_MEMBER_ACCESS && extract_member_chain(callee, qual, sizeof(qual))) {
            if (!strncmp(qual, "stdc.", 5)) {
                resolved_builtin_fn = ensure_stdc_fn(ctx->mod, qual + 5);
            } else if (!strncmp(qual, "std.", 4)) {
                resolved_builtin_fn = ensure_std_fn(ctx->mod, qual);
                if (!resolved_builtin_fn) {
                    char msg[256];
                    snprintf(msg, sizeof(msg), "unknown std builtin '%s'", qual);
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
                    return MIR_NO_LOCAL;
                }
            }
        }
        const char *cname = resolved_builtin_fn ? resolved_builtin_fn->name
                            : ((callee && callee->type == NODE_VAR_REF) ? callee->data.var_ref.name : NULL);

        if (cname && !resolved_builtin_fn && !n->data.call.compiler_generated &&
            !strncmp(cname, "__wky_mem_", 10)) {
            mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                   "managed runtime entry points are reserved for the compiler");
            return MIR_NO_LOCAL;
        }
        if (cname && !resolved_builtin_fn && !ctx->in_unsafe && !ctx->fn->is_unsafe) {
            if (!n->data.call.compiler_generated && !strncmp(cname, "__wky_", 6) &&
                strncmp(cname, "__wky_runtime_", 14)) {
                mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                       "calling a private runtime helper requires an unsafe block");
                return MIR_NO_LOCAL;
            }
            if (n->data.call.compiler_generated && !strcmp(cname, "__wky_print_cstr") &&
                n->data.call.args && n->data.call.args->type != NODE_STRING_LIT) {
                mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                       "printing a raw C string requires an unsafe block");
                return MIR_NO_LOCAL;
            }
        }

        /* Reject removed legacy descriptor/coroutine/interface builtins cleanly. */
        if (cname && (!strcmp(cname, "ref_of") || !strcmp(cname, "ref_slice") ||
                      !strcmp(cname, "arena") || !strcmp(cname, "mem_metric") ||
                      !strcmp(cname, "mem_len") || !strcmp(cname, "mem_capacity") ||
                      !strcmp(cname, "ref_overlaps") ||
                      !strcmp(cname, "adopt_resource") || !strcmp(cname, "resource_address") ||
                      !strcmp(cname, "borrow_interface") || !strcmp(cname, "box_interface"))) {
            char msg[256];
            snprintf(msg, sizeof(msg),
                     "legacy builtin '%s' has been removed in wky_mir; use static `unique struct`, slices/views, or `vec(T)`",
                     cname);
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
            return MIR_NO_LOCAL;
        }

        /* Compiler-generated print runtime calls (`__wky_print_*`, `__wky_flush`, `printf`) */
        if (cname && !strcmp(cname, "__wky_print_view") && n->data.call.args && !n->data.call.args->next) {
            (void)ensure_runtime_print_fn(ctx->mod, "__wky_print_str");
            MirPath vp;
            if (!lower_path(ctx, n->data.call.args, &vp)) {
                uint32_t tmp = lower_expr(ctx, n->data.call.args);
                vp = mir_path_local(tmp != MIR_NO_LOCAL ? tmp : 0);
            }
            MirCallArg *pa = arena_alloc(ctx->arena, sizeof(*pa));
            memset(pa, 0, sizeof(*pa));
            pa[0].path = vp; pa[0].mode = MIR_MODE_READ;
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_INTRINSIC, .line = line, .dst_local = MIR_NO_LOCAL,
                .callee_name = "__wky_print_view", .args = pa, .arg_count = 1
            });
            return MIR_NO_LOCAL;
        }
        if (cname && !strncmp(cname, "__wky_", 6) && !resolved_builtin_fn) {
            resolved_builtin_fn = ensure_runtime_print_fn(ctx->mod, cname);
        }
        if (cname && !strcmp(cname, "printf") && !mir_find_func(ctx->mod, "printf")) {
            resolved_builtin_fn = ensure_stdc_fn(ctx->mod, "printf");
        }

        if (cname && (!strcmp(cname, "move") || !strcmp(cname, "release") || !strcmp(cname, "drop")) &&
            n->data.call.args && !n->data.call.args->next) {
            MirPath p;
            if (lower_path(ctx, n->data.call.args, &p)) {
                MirType *pt = mir_path_type(ctx, &p);
                if (ctx->fn->locals[p.root_local].is_const && !mir_type_is_copy(ctx->mod, pt)) {
                    mir_record_build_error(ctx->mod, MIR_ERR_EXCLUSIVITY, line, ctx->fn->name,
                                           "cannot consume an immutable binding");
                    return MIR_NO_LOCAL;
                }
                uint32_t dst = MIR_NO_LOCAL;
                if (!strcmp(cname, "move")) {
                    dst = new_temp(ctx, pt ? pt : ctx->fn->locals[p.root_local].type, line);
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
        if (cname && (!strcmp(cname, "read_ref") || !strcmp(cname, "read_view") || !strcmp(cname, "mut_view"))) {
            MirPath p;
            if (!n->data.call.args || n->data.call.args->next) {
                char message[128];
                snprintf(message, sizeof(message), "%s expects one argument", cname);
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, message);
                return MIR_NO_LOCAL;
            }
            if (!lower_path(ctx, n->data.call.args, &p)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "a view requires an addressable argument");
                return MIR_NO_LOCAL;
            }
            int is_mut = !strcmp(cname, "mut_view");
            int is_ref = !strcmp(cname, "read_ref");
            MirType *source = mir_path_type(ctx, &p);
            if (source && source->kind == MIR_TY_VIEW_REF) {
                if (!is_ref) p = mir_path_deref(ctx->arena, p);
                source = source->inner;
            }
            if (!source || source->kind == MIR_TY_RAW_PTR) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "a view requires checked storage with a known element type");
                return MIR_NO_LOCAL;
            }
            MirType *elem = source;
            if (!is_ref && (source->kind == MIR_TY_ARRAY || source->kind == MIR_TY_VEC ||
                source->kind == MIR_TY_VIEW_SLICE || source->kind == MIR_TY_HEAP ||
                source->kind == MIR_TY_OWNER))
                elem = source->inner;
            MirType *vt = is_ref ? mir_type_view_ref(ctx->mod, MIR_ORIGIN_READ, elem)
                : mir_type_view_slice(ctx->mod, is_mut ? MIR_ORIGIN_MUT : MIR_ORIGIN_READ, elem);
            uint32_t dst = new_temp(ctx, vt, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = is_ref ? MIR_OP_LOAN_READ : is_mut ? MIR_OP_LOAN_MUT : MIR_OP_SUBVIEW,
                .line = line, .dst_local = dst, .has_src_path = 1, .src_path = p
            });
            return dst;
        }
        if (cname && !strcmp(cname, "std_require_copyable_elements")) {
            MirPath path;
            const MirType *type = NULL;
            if (n->data.call.args && !n->data.call.args->next && lower_path(ctx, n->data.call.args, &path))
                type = mir_path_type(ctx, &path);
            if (!type || type->kind != MIR_TY_VIEW_SLICE || !mir_type_is_copy(ctx->mod, type->inner))
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "sorting requires copyable element types");
            return MIR_NO_LOCAL;
        }
        if (cname && (!strcmp(cname, "vec_new") || !strcmp(cname, "vec_with_capacity"))) {
            ASTNode *capacity = n->data.call.args;
            int sized = !strcmp(cname, "vec_with_capacity");
            if ((sized && (!capacity || capacity->next)) || (!sized && capacity)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "vec.new takes no arguments and vec.with_capacity takes one capacity");
                return MIR_NO_LOCAL;
            }
            MirType *vt = (expected_ty && expected_ty->kind == MIR_TY_VEC) ? expected_ty
                          : ((ty->kind == MIR_TY_VEC) ? ty : mir_type_vec(ctx->mod, mir_type_prim(ctx->mod, MIR_TY_U8)));
            if (sized && (!expected_ty || expected_ty->kind != MIR_TY_VEC) && ty->kind != MIR_TY_VEC) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "vec.with_capacity needs an expected vec(element) type");
                return MIR_NO_LOCAL;
            }
            uint32_t dst = new_temp(ctx, vt, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_VEC_NEW, .line = line, .dst_local = dst
            });
            if (sized) {
                MirType *i64 = mir_type_prim(ctx->mod, MIR_TY_I64);
                uint32_t count = lower_expr_as(ctx, capacity, i64);
                if (count == MIR_NO_LOCAL) return MIR_NO_LOCAL;
                if (!is_int_type(ctx->fn->locals[count].type)) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "vec capacity must be an integer");
                    return MIR_NO_LOCAL;
                }
                if (!mir_types_equal(ctx->fn->locals[count].type, i64))
                    count = checked_conversion(ctx, mir_path_local(count), i64, line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_VEC_RESERVE, .line = line, .dst_local = MIR_NO_LOCAL,
                    .has_dst_path = 1, .dst_path = mir_path_local(dst),
                    .has_src_path = 1, .src_path = mir_path_local(count)
                });
            }
            return dst;
        }
        if (cname && (!strcmp(cname, "vec_push") || !strcmp(cname, "vec_pop") ||
                      !strcmp(cname, "vec_len") || !strcmp(cname, "vec_capacity") ||
                      !strcmp(cname, "vec_empty") || !strcmp(cname, "vec_reserve") ||
                      !strcmp(cname, "vec_try_reserve"))) {
            int push = !strcmp(cname, "vec_push");
            int pop = !strcmp(cname, "vec_pop");
            int fallible = !strcmp(cname, "vec_try_reserve");
            int reserve = fallible || !strcmp(cname, "vec_reserve");
            ASTNode *receiver = n->data.call.args;
            ASTNode *argument = receiver ? receiver->next : NULL;
            MirPath vp;
            if ((push || reserve) != !!argument || (argument && argument->next) ||
                !lower_path(ctx, receiver, &vp)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "vec operation requires an addressable receiver and the correct number of arguments");
                return MIR_NO_LOCAL;
            }
            MirType *vt = mir_path_type(ctx, &vp);
            if (vt && vt->kind == MIR_TY_VIEW_REF) {
                vp = mir_path_deref(ctx->arena, vp);
                vt = vt->inner;
            }
            if (!vt || vt->kind != MIR_TY_VEC || !vt->inner || vt->inner->kind == MIR_TY_VOID) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "vec operation requires a vec with a concrete element type");
                return MIR_NO_LOCAL;
            }
            if (push || reserve) {
                MirPath operand;
                if (reserve || !lower_path(ctx, argument, &operand)) {
                    MirType *type = reserve ? mir_type_prim(ctx->mod, MIR_TY_I64) : vt->inner;
                    uint32_t value = lower_expr_as(ctx, argument, type);
                    if (value == MIR_NO_LOCAL) return MIR_NO_LOCAL;
                    if (reserve) {
                        if (!is_int_type(ctx->fn->locals[value].type)) {
                            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                                   "vec capacity must be an integer");
                            return MIR_NO_LOCAL;
                        }
                        if (!mir_types_equal(ctx->fn->locals[value].type, type))
                            value = checked_conversion(ctx, mir_path_local(value), type, line);
                    }
                    operand = mir_path_local(value);
                }
                if (push) {
                    const MirType *source = mir_path_type(ctx, &operand);
                    if (source && !mir_types_equal(source, vt->inner) &&
                        (is_int_type(source) || is_float_type(source)) &&
                        (is_int_type(vt->inner) || is_float_type(vt->inner))) {
                        operand = mir_path_local(checked_conversion(ctx, operand, vt->inner, line));
                    }
                }
                uint32_t dst = fallible ? new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line) : MIR_NO_LOCAL;
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = reserve ? MIR_OP_VEC_RESERVE : MIR_OP_VEC_PUSH, .line = line, .dst_local = dst,
                    .has_dst_path = 1, .dst_path = vp, .has_src_path = 1, .src_path = operand
                });
                return dst;
            }
            MirType *i64 = mir_type_prim(ctx->mod, MIR_TY_I64);
            uint32_t dst = new_temp(ctx, pop ? vt->inner : i64, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = pop ? MIR_OP_VEC_POP : !strcmp(cname, "vec_capacity") ? MIR_OP_VEC_CAPACITY : MIR_OP_SLICE_LEN,
                .line = line, .dst_local = dst, .has_src_path = 1, .src_path = vp
            });
            if (!strcmp(cname, "vec_empty")) {
                uint32_t zero = new_temp(ctx, i64, line);
                uint32_t empty = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_CONST_INT, .line = line, .dst_local = zero
                });
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_CMP, .sub_op = MIR_CMP_EQ, .line = line, .dst_local = empty,
                    .has_src_path = 1, .src_path = mir_path_local(dst),
                    .has_src2_path = 1, .src2_path = mir_path_local(zero)
                });
                return empty;
            }
            return dst;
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
            MirType *lt = mir_path_type(ctx, &lp);
            if (!lt) lt = ty;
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
        /* Numeric builtins: checked_{add,sub,mul}, wrap_{add,sub,mul}, sat_{add,sub,mul}, qadd/qsub/qmul, lossy_* */
        if (cname && (!strcmp(cname, "checked_add") || !strcmp(cname, "checked_sub") || !strcmp(cname, "checked_mul") ||
                      !strcmp(cname, "wrap_add") || !strcmp(cname, "wrap_sub") || !strcmp(cname, "wrap_mul")) &&
            n->data.call.args && n->data.call.args->next && !n->data.call.args->next->next) {
            int is_wrap = (cname[0] == 'w');
            const char *op_s = is_wrap ? cname + 5 : cname + 8;
            MirSubOp sub = !strcmp(op_s, "add") ? MIR_BIN_ADD : (!strcmp(op_s, "sub") ? MIR_BIN_SUB : MIR_BIN_MUL);
            uint32_t l = lower_expr(ctx, n->data.call.args);
            MirType *lt = (l != MIR_NO_LOCAL) ? ctx->fn->locals[l].type : ty;
            uint32_t r = lower_expr_as(ctx, n->data.call.args->next, lt);
            uint32_t dst = new_temp(ctx, lt, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = is_wrap ? MIR_OP_WRAP_BINOP : MIR_OP_CHECKED_BINOP,
                .sub_op = sub, .line = line, .dst_local = dst,
                .has_src_path = (l != MIR_NO_LOCAL), .src_path = mir_path_local(l != MIR_NO_LOCAL ? l : 0),
                .has_src2_path = (r != MIR_NO_LOCAL), .src2_path = mir_path_local(r != MIR_NO_LOCAL ? r : 0)
            });
            return dst;
        }
        if (cname && (!strcmp(cname, "sat_add") || !strcmp(cname, "sat_sub") || !strcmp(cname, "sat_mul") ||
                      !strcmp(cname, "qadd") || !strcmp(cname, "qsub") || !strcmp(cname, "qmul")) &&
            n->data.call.args && n->data.call.args->next && !n->data.call.args->next->next) {
            uint32_t l = lower_expr(ctx, n->data.call.args);
            MirType *lt = (l != MIR_NO_LOCAL) ? ctx->fn->locals[l].type : ty;
            uint32_t r = lower_expr_as(ctx, n->data.call.args->next, lt);
            uint32_t dst = new_temp(ctx, lt, line);
            MirCallArg *iargs = arena_alloc(ctx->arena, sizeof(*iargs) * 2);
            memset(iargs, 0, sizeof(*iargs) * 2);
            iargs[0].path = mir_path_local(l != MIR_NO_LOCAL ? l : 0); iargs[0].mode = MIR_MODE_COPY;
            iargs[1].path = mir_path_local(r != MIR_NO_LOCAL ? r : 0); iargs[1].mode = MIR_MODE_COPY;
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_INTRINSIC, .line = line, .dst_local = dst,
                .callee_name = arena_strdup(ctx->arena, cname),
                .args = iargs, .arg_count = 2
            });
            return dst;
        }
        if (cname && !strncmp(cname, "lossy_", 6) && n->data.call.args && !n->data.call.args->next) {
            const char *ts = cname + 6;
            MirTypeKind dk = MIR_TY_I32;
            if (!strcmp(ts, "i8")) dk = MIR_TY_I8;
            else if (!strcmp(ts, "u8")) dk = MIR_TY_U8;
            else if (!strcmp(ts, "i16")) dk = MIR_TY_I16;
            else if (!strcmp(ts, "u16")) dk = MIR_TY_U16;
            else if (!strcmp(ts, "i32")) dk = MIR_TY_I32;
            else if (!strcmp(ts, "u32")) dk = MIR_TY_U32;
            else if (!strcmp(ts, "i64")) dk = MIR_TY_I64;
            else if (!strcmp(ts, "u64")) dk = MIR_TY_U64;
            MirType *dt = mir_type_prim(ctx->mod, dk);
            uint32_t src = lower_expr(ctx, n->data.call.args);
            uint32_t dst = new_temp(ctx, dt, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CAST, .line = line, .dst_local = dst, .cast_type = dt,
                .int_imm = MIR_CAST_LOSSY,
                .has_src_path = (src != MIR_NO_LOCAL), .src_path = mir_path_local(src != MIR_NO_LOCAL ? src : 0)
            });
            return dst;
        }
        /* Null-check on fallible owner<T>/Heap<T>: allocated(buf) -> bool */
        if (cname && !strcmp(cname, "allocated") && n->data.call.args && !n->data.call.args->next) {
            MirPath p;
            if (!lower_path(ctx, n->data.call.args, &p)) {
                uint32_t tmp = lower_expr(ctx, n->data.call.args);
                p = mir_path_local(tmp != MIR_NO_LOCAL ? tmp : 0);
            }
            MirType *pt = mir_path_type(ctx, &p);
            uint32_t nul = new_temp(ctx, pt ? pt : mir_type_prim(ctx->mod, MIR_TY_RAW_PTR), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CONST_NULL, .line = line, .dst_local = nul, .is_static_origin = 1
            });
            uint32_t dst = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CMP, .sub_op = MIR_CMP_NE, .line = line, .dst_local = dst,
                .has_src_path = 1, .src_path = p,
                .has_src2_path = 1, .src2_path = mir_path_local(nul)
            });
            return dst;
        }
        /* try(expr): propagate Err/None to enclosing Result/Option function, else unwrap Ok/Some */
        if (cname && !strcmp(cname, "try") && n->data.call.args && !n->data.call.args->next) {
            uint32_t v = lower_expr(ctx, n->data.call.args);
            if (v == MIR_NO_LOCAL) return MIR_NO_LOCAL;
            MirType *vt = ctx->fn->locals[v].type;
            if (!vt || (vt->kind != MIR_TY_RESULT && vt->kind != MIR_TY_OPTION)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "try(...) expects a result<T, E> or option<T> expression");
                return MIR_NO_LOCAL;
            }
            MirType *ret_ty = ctx->fn->ret_type;
            if (!ret_ty || ret_ty->kind != vt->kind ||
                (vt->kind == MIR_TY_RESULT && !mir_types_equal(ret_ty->error, vt->error))) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "try propagation requires a matching fallible return type");
                return MIR_NO_LOCAL;
            }
            if (!ctx->fn->locals[v].is_temp && mir_type_has_heap_drop(ctx->mod, vt)) {
                mir_record_build_error(ctx->mod, MIR_ERR_OWNERSHIP, line, ctx->fn->name,
                                       "use move(...) to unwrap an owning result or option");
                return MIR_NO_LOCAL;
            }
            MirType *ok_ty = vt->inner ? vt->inner : mir_type_prim(ctx->mod, MIR_TY_VOID);
            uint32_t tag_l = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_I64), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ENUM_TAG, .line = line, .dst_local = tag_l,
                .has_src_path = 1, .src_path = mir_path_local(v)
            });
            uint32_t zero = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_I64), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CONST_INT, .line = line, .dst_local = zero, .int_imm = 0
            });
            uint32_t is_err = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CMP, .sub_op = MIR_CMP_EQ, .line = line, .dst_local = is_err,
                .has_src_path = 1, .src_path = mir_path_local(tag_l),
                .has_src2_path = 1, .src2_path = mir_path_local(zero)
            });
            uint32_t err_bb = mir_add_block(ctx->mod, ctx->fn, "try_err");
            uint32_t ok_bb = mir_add_block(ctx->mod, ctx->fn, "try_ok");
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
                .kind = MIR_TERM_COND_BR, .line = line, .cond_local = is_err,
                .target = err_bb, .else_target = ok_bb
            };
            ctx->cur_bb = err_bb;
            uint32_t eret = new_temp(ctx, ret_ty, line);
            if (vt->kind == MIR_TY_RESULT && vt->error && vt->error->kind != MIR_TY_VOID) {
                uint32_t ev = new_temp(ctx, vt->error, line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_ENUM_PAYLOAD, .line = line, .dst_local = ev,
                    .variant_index = 0, .field_index = 0,
                    .has_src_path = 1, .src_path = mir_path_local(v)
                });
                MirCallArg *ea = arena_alloc(ctx->arena, sizeof(*ea));
                memset(ea, 0, sizeof(*ea));
                ea->path = mir_path_local(ev); ea->mode = MIR_MODE_COPY;
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_ENUM_CONSTRUCT, .line = line, .dst_local = eret,
                    .int_imm = 0, .variant_index = 0, .args = ea, .arg_count = 1
                });
            } else {
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_ENUM_CONSTRUCT, .line = line, .dst_local = eret,
                    .int_imm = 0, .variant_index = 0
                });
            }
            emit_errdefers_lifo(ctx);
            emit_defers_down_to(ctx, 0);
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
                .kind = MIR_TERM_RET, .line = line,
                .has_ret_path = 1, .ret_path = mir_path_local(eret)
            };
            ctx->cur_bb = ok_bb;
            if (ok_ty->kind == MIR_TY_VOID) return MIR_NO_LOCAL;
            uint32_t dst = new_temp(ctx, ok_ty, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ENUM_PAYLOAD, .line = line, .dst_local = dst,
                .variant_index = 1, .field_index = 0,
                .has_src_path = 1, .src_path = mir_path_local(v)
            });
            return dst;
        }
        /* Option / Result constructors: Some/some(x), None/none(), Ok/ok(x), Err/err(e) */
        if (cname && (!strcmp(cname, "Some") || !strcmp(cname, "some")) &&
            n->data.call.args && !n->data.call.args->next) {
            MirType *inner_hint = (expected_ty && expected_ty->kind == MIR_TY_OPTION) ? expected_ty->inner : NULL;
            uint32_t v = lower_expr_as(ctx, n->data.call.args, inner_hint);
            MirType *vt = (v != MIR_NO_LOCAL && ctx->fn->locals[v].type) ? ctx->fn->locals[v].type : mir_type_prim(ctx->mod, MIR_TY_I64);
            MirType *ot = (expected_ty && expected_ty->kind == MIR_TY_OPTION) ? expected_ty : mir_type_option(ctx->mod, vt);
            uint32_t dst = new_temp(ctx, ot, line);
            MirCallArg *a = arena_alloc(ctx->arena, sizeof(*a));
            memset(a, 0, sizeof(*a));
            a->path = mir_path_local(v != MIR_NO_LOCAL ? v : 0); a->mode = MIR_MODE_COPY;
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ENUM_CONSTRUCT, .line = line, .dst_local = dst,
                .int_imm = 1, .variant_index = 1, .args = a, .arg_count = 1
            });
            return dst;
        }
        if (cname && (!strcmp(cname, "None") || !strcmp(cname, "none")) && !n->data.call.args) {
            MirType *ot = (expected_ty && expected_ty->kind == MIR_TY_OPTION)
                              ? expected_ty : mir_type_option(ctx->mod, mir_type_prim(ctx->mod, MIR_TY_I64));
            uint32_t dst = new_temp(ctx, ot, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ENUM_CONSTRUCT, .line = line, .dst_local = dst,
                .int_imm = 0, .variant_index = 0
            });
            return dst;
        }
        if (cname && (!strcmp(cname, "Ok") || !strcmp(cname, "ok")) &&
            (n->data.call.args || (expected_ty && expected_ty->kind == MIR_TY_RESULT) ||
             (ctx->fn->ret_type && ctx->fn->ret_type->kind == MIR_TY_RESULT))) {
            MirType *rty = (expected_ty && expected_ty->kind == MIR_TY_RESULT) ? expected_ty
                           : (ctx->fn->ret_type && ctx->fn->ret_type->kind == MIR_TY_RESULT ? ctx->fn->ret_type : NULL);
            MirType *ok_hint = rty ? rty->inner : NULL;
            ASTNode *arg = n->data.call.args;
            int void_payload = ok_hint && ok_hint->kind == MIR_TY_VOID;
            if (void_payload ? arg != NULL : (!arg || arg->next)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                    void_payload ? "Ok with a void success type takes no arguments" : "Ok requires a payload");
                return MIR_NO_LOCAL;
            }
            uint32_t v = lower_expr_as(ctx, arg, ok_hint);
            if (arg && v == MIR_NO_LOCAL) return MIR_NO_LOCAL;
            if (!rty) {
                MirType *vt = (v != MIR_NO_LOCAL && ctx->fn->locals[v].type) ? ctx->fn->locals[v].type : mir_type_prim(ctx->mod, MIR_TY_I64);
                rty = mir_type_result(ctx->mod, vt, mir_type_prim(ctx->mod, MIR_TY_I32));
            }
            uint32_t dst = new_temp(ctx, rty, line);
            MirCallArg *a = NULL;
            if (arg) {
                a = arena_alloc(ctx->arena, sizeof(*a));
                *a = (MirCallArg){ .path = mir_path_local(v), .mode = MIR_MODE_COPY };
            }
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ENUM_CONSTRUCT, .line = line, .dst_local = dst,
                .int_imm = 1, .variant_index = 1, .args = a, .arg_count = arg ? 1 : 0
            });
            return dst;
        }
        if (cname && (!strcmp(cname, "Err") || !strcmp(cname, "err"))) {
            MirType *rty = (expected_ty && expected_ty->kind == MIR_TY_RESULT) ? expected_ty
                           : ((ty && ty->kind == MIR_TY_RESULT) ? ty
                              : (ctx->fn->ret_type && ctx->fn->ret_type->kind == MIR_TY_RESULT ? ctx->fn->ret_type : NULL));
            if (rty && rty->kind == MIR_TY_RESULT) {
                ASTNode *arg = n->data.call.args;
                int void_payload = rty->error && rty->error->kind == MIR_TY_VOID;
                if (void_payload ? arg != NULL : (!arg || arg->next)) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                        void_payload ? "Err with a void error type takes no arguments" : "Err requires a payload");
                    return MIR_NO_LOCAL;
                }
                uint32_t v = lower_expr_as(ctx, arg, rty->error);
                if (arg && v == MIR_NO_LOCAL) return MIR_NO_LOCAL;
                uint32_t dst = new_temp(ctx, rty, line);
                MirCallArg *a = NULL;
                uint32_t ac = 0;
                if (v != MIR_NO_LOCAL) {
                    a = arena_alloc(ctx->arena, sizeof(*a));
                    memset(a, 0, sizeof(*a));
                    a->path = mir_path_local(v); a->mode = MIR_MODE_COPY;
                    ac = 1;
                }
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_ENUM_CONSTRUCT, .line = line, .dst_local = dst,
                    .int_imm = 0, .variant_index = 0, .args = a, .arg_count = ac
                });
                return dst;
            }
            /* Phase 1-4 i32 / Fault<K> non-zero error status contract */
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
            MirType *at = (expected_ty &&
                           (expected_ty->kind == MIR_TY_OWNER || expected_ty->kind == MIR_TY_HEAP ||
                            expected_ty->kind == MIR_TY_SHARED || expected_ty->kind == MIR_TY_ATOMIC_SHARED))
                              ? expected_ty : ty;
            uint32_t dst = new_temp(ctx, at, line);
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

        /* Enum variant constructor (`Enum_Variant(...)` or bare `Variant(...)`) */
        const MirEnum *en_ctor = NULL;
        uint32_t en_vidx = 0;
        if (cname && !resolved_builtin_fn &&
            find_enum_ctor(ctx->mod, cname, expected_ty ? expected_ty : ty, &en_ctor, &en_vidx)) {
            const MirEnumVariant *ev = &en_ctor->variants[en_vidx];
            uint32_t argc = 0;
            for (ASTNode *a = n->data.call.args; a; a = a->next) argc++;
            if (argc != ev->payload_count) {
                char msg[256];
                snprintf(msg, sizeof(msg), "enum variant '%s.%s' expects %u payload argument(s), got %u",
                         en_ctor->name, ev->name, ev->payload_count, argc);
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
                return MIR_NO_LOCAL;
            }
            MirCallArg *args = argc ? arena_alloc(ctx->arena, sizeof(*args) * argc) : NULL;
            uint32_t ai = 0;
            for (ASTNode *a = n->data.call.args; a; a = a->next, ++ai) {
                memset(&args[ai], 0, sizeof(*args));
                uint32_t v = lower_expr_as(ctx, a, ev->payload_types[ai]);
                args[ai].path = mir_path_local(v != MIR_NO_LOCAL ? v : 0);
                args[ai].mode = MIR_MODE_COPY;
            }
            MirType *et = mir_type_prim(ctx->mod, MIR_TY_ENUM);
            et->name = en_ctor->name;
            uint32_t dst = new_temp(ctx, et, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ENUM_CONSTRUCT, .line = line, .dst_local = dst,
                .int_imm = ev->tag, .variant_index = en_vidx,
                .args = args, .arg_count = argc
            });
            return dst;
        }

        /* Built-in slice/array reductions: sum(xs), max(xs), min(xs), dot(a, b)
         * (only when not shadowed by a user function of matching arity!) */
        if (cname && !resolved_builtin_fn &&
            (!strcmp(cname, "sum") || !strcmp(cname, "max") || !strcmp(cname, "min") || !strcmp(cname, "dot"))) {
            uint32_t argc = 0;
            for (ASTNode *a = n->data.call.args; a; a = a->next) argc++;
            uint32_t want = !strcmp(cname, "dot") ? 2u : 1u;
            int has_user = 0;
            for (const OverloadEntry *e = ctx->bm->overloads; e; e = e->next)
                if (!strcmp(e->source_name, cname) && e->fn->param_count == argc) { has_user = 1; break; }
            if (!has_user && argc == want) {
                MirCallArg *iargs = arena_alloc(ctx->arena, sizeof(*iargs) * argc);
                MirType *elem_ty = NULL;
                uint32_t ai = 0;
                for (ASTNode *a = n->data.call.args; a; a = a->next, ++ai) {
                    memset(&iargs[ai], 0, sizeof(*iargs));
                    if (!lower_path(ctx, a, &iargs[ai].path)) {
                        uint32_t t = lower_expr(ctx, a);
                        iargs[ai].path = mir_path_local(t != MIR_NO_LOCAL ? t : 0);
                    }
                    iargs[ai].mode = MIR_MODE_READ;
                    MirType *at = mir_path_type(ctx, &iargs[ai].path);
                    if (at && at->kind == MIR_TY_VIEW_REF && at->inner) at = at->inner;
                    if (!elem_ty && at && at->inner) elem_ty = at->inner;
                }
                MirType *ret_ty = elem_ty;
                if (!strcmp(cname, "sum") || !strcmp(cname, "dot")) {
                    ret_ty = (elem_ty && is_float_type(elem_ty))
                                 ? mir_type_prim(ctx->mod, MIR_TY_F64)
                                 : mir_type_prim(ctx->mod, MIR_TY_I64);
                }
                if (!ret_ty) ret_ty = ty;
                uint32_t dst = new_temp(ctx, ret_ty, line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_INTRINSIC, .line = line, .dst_local = dst,
                    .callee_name = arena_strdup(ctx->arena, cname),
                    .args = iargs, .arg_count = argc
                });
                return dst;
            }
        }

        /* Regular direct call or indirect callback call! */
        uint32_t argc = 0;
        int has_named = 0;
        for (ASTNode *a = n->data.call.args; a; a = a->next) {
            argc++;
            if (a->has_arg_label) has_named = 1;
        }

        /* Check if `cname` actually refers to a local callback variable! */
        uint32_t cb_local = MIR_NO_LOCAL;
        if (cname && !resolved_builtin_fn) {
            uint32_t lid = lookup_or_bind_global(ctx, cname, line);
            if (lid != MIR_NO_LOCAL && ctx->fn->locals[lid].type &&
                ctx->fn->locals[lid].type->kind == MIR_TY_CALLBACK) {
                cb_local = lid;
                cname = NULL;
            }
        }

        /* Collect raw AST argument array */
        ASTNode **raw_args = argc ? arena_alloc(ctx->arena, sizeof(*raw_args) * argc) : NULL;
        {
            uint32_t ai = 0;
            for (ASTNode *a = n->data.call.args; a; a = a->next, ++ai) raw_args[ai] = a;
        }

        /* First pass: deduce argument types for overload selection (without double-evaluating!)
         * If named args or single function, resolve target first; for overloaded functions,
         * lower args first then pick the best overload! */
        const MirFunc *target_fn = resolved_builtin_fn;
        int overload_count = 0;
        if (cname && !target_fn) {
            for (const OverloadEntry *e = ctx->bm->overloads; e; e = e->next) {
                if (!strcmp(e->source_name, cname)) {
                    overload_count++;
                    target_fn = e->fn;
                }
            }
            if (!target_fn) target_fn = mir_find_func(ctx->mod, cname);
        }

        uint32_t *named_order = has_named ? arena_alloc(ctx->arena, argc * sizeof(*named_order)) : NULL;
        uint32_t *hint_order = NULL;
        if (target_fn && overload_count <= 1) {
            if (!call_arity_matches(target_fn, argc)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "incorrect number of arguments in call");
                return MIR_NO_LOCAL;
            }
            if (has_named) {
                if (!map_named_arguments(target_fn, raw_args, argc, named_order)) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "invalid, missing, or duplicate named argument");
                    return MIR_NO_LOCAL;
                }
                hint_order = arena_alloc(ctx->arena, argc * sizeof(*hint_order));
                for (uint32_t pi = 0; pi < argc; ++pi) hint_order[named_order[pi]] = pi;
            }
        }

        MirCallArg *args = argc ? arena_alloc(ctx->arena, sizeof(*args) * argc) : NULL;
        MirType **arg_tys = argc ? arena_alloc(ctx->arena, sizeof(*arg_tys) * argc) : NULL;
        uint32_t *temp_loans = argc ? arena_alloc(ctx->arena, sizeof(*temp_loans) * argc) : NULL;
        uint32_t temp_loan_cnt = 0;
        unsigned char *early_loans = argc ? arena_alloc(ctx->arena, argc) : NULL;
        if (argc) memset(early_loans, 0, argc);

        for (uint32_t ai = 0; ai < argc; ++ai) {
            ASTNode *a = raw_args[ai];
            memset(&args[ai], 0, sizeof(*args));
            uint32_t pi = hint_order ? hint_order[ai] : ai;
            MirType *param_hint = (target_fn && overload_count <= 1 && pi < target_fn->param_count)
                                      ? target_fn->params[pi].type : NULL;
            if (!lower_path(ctx, a, &args[ai].path)) {
                uint32_t tmp = lower_expr_as(ctx, a, param_hint);
                if (tmp == MIR_NO_LOCAL) return MIR_NO_LOCAL;
                args[ai].path = mir_path_local(tmp);
            } else {
                /* Const global passed as value -> materialize constant temp */
                uint32_t rl = args[ai].path.root_local;
                if (args[ai].path.proj_count == 0 && rl < ctx->fn->local_count &&
                    ctx->fn->locals[rl].is_global && ctx->fn->locals[rl].is_const) {
                    const MirGlobal *g = mir_find_global(ctx->mod, ctx->fn->locals[rl].name);
                    if (g && g->init_kind != 0) {
                        uint32_t ct = lower_expr_as(ctx, a, param_hint);
                        if (ct != MIR_NO_LOCAL) args[ai].path = mir_path_local(ct);
                    }
                }
            }
            arg_tys[ai] = mir_path_type(ctx, &args[ai].path);
            /* Establish a resolved argument's loan before evaluating the next argument. */
            uint32_t loan = borrow_call_argument(ctx, overload_count <= 1 ? target_fn : NULL,
                                                  pi, args[ai].path, arg_tys[ai], line);
            if (loan != MIR_NO_LOCAL) {
                temp_loans[temp_loan_cnt++] = loan;
                early_loans[pi] = 1;
                args[ai].path = mir_path_local(loan);
                arg_tys[ai] = ctx->fn->locals[loan].type;
            }
        }

        if (cname && overload_count > 1) {
            target_fn = resolve_overload(ctx, cname, argc, arg_tys, has_named ? raw_args : NULL);
        }

        if (cname && !target_fn) {
            char msg[256];
            snprintf(msg, sizeof(msg), "undefined function '%s'", cname);
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
            return MIR_NO_LOCAL;
        }

        if (target_fn && !call_arity_matches(target_fn, argc)) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "incorrect number of arguments in call");
            return MIR_NO_LOCAL;
        }
        for (const OverloadEntry *entry = ctx->bm->overloads; target_fn && entry; entry = entry->next) {
            if (entry->fn != target_fn || entry->decl->type != NODE_FUNC_DECL ||
                wky_member_visible(entry->decl, ctx->module_name)) continue;
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   strstr(entry->source_name, "__self_index") ? "private index method" : "private function or method");
            return MIR_NO_LOCAL;
        }
        if (target_fn && (target_fn->is_unsafe || target_fn->assurance.has_unverified_ffi) &&
            !ctx->in_unsafe && !ctx->fn->is_unsafe) {
            mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                   "calling an unsafe function requires an unsafe block");
            return MIR_NO_LOCAL;
        }
        if (has_named && target_fn) {
            if (!map_named_arguments(target_fn, raw_args, argc, named_order)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "invalid, missing, or duplicate named argument");
                return MIR_NO_LOCAL;
            }
            ASTNode **ordered_ast = arena_alloc(ctx->arena, argc * sizeof(*ordered_ast));
            MirCallArg *ordered_args = arena_alloc(ctx->arena, argc * sizeof(*ordered_args));
            MirType **ordered_types = arena_alloc(ctx->arena, argc * sizeof(*ordered_types));
            for (uint32_t pi = 0; pi < argc; ++pi) {
                uint32_t ai = named_order[pi];
                ordered_ast[pi] = raw_args[ai];
                ordered_args[pi] = args[ai];
                ordered_types[pi] = arg_tys[ai];
            }
            raw_args = ordered_ast;
            args = ordered_args;
            arg_tys = ordered_types;
        }

        for (uint32_t ai = 0; target_fn && ai < target_fn->param_count && ai < argc; ++ai) {
            MirType *param_type = target_fn->params[ai].type;
            if (target_fn->params[ai].mode == MIR_MODE_COPY &&
                requires_checked_conversion(arg_tys[ai], param_type)) {
                uint32_t cast = checked_conversion(ctx, args[ai].path, param_type, line);
                args[ai].path = mir_path_local(cast);
                arg_tys[ai] = param_type;
            }
        }

        /* Apply implicit receiver borrowing (`self*`), array-to-slice decay, and modes! */
        for (uint32_t ai = 0; ai < argc; ++ai) {
            ASTNode *a = raw_args[ai];
            MirType *at = arg_tys[ai];
            if (early_loans[ai]) {
                args[ai].mode = at->kind == MIR_TY_VIEW_SLICE ? MIR_MODE_READ : MIR_MODE_COPY;
                continue;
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
            /* Reject passing a `const` binding as `mut` or `out`. */
            if ((args[ai].mode == MIR_MODE_MUT || args[ai].mode == MIR_MODE_OUT) &&
                args[ai].path.root_local < ctx->fn->local_count &&
                ctx->fn->locals[args[ai].path.root_local].is_const) {
                char msg[256];
                snprintf(msg, sizeof(msg), "cannot pass immutable `const` binding '%s' as `mut`/`out`",
                         ctx->fn->locals[args[ai].path.root_local].name);
                mir_record_build_error(ctx->mod, MIR_ERR_EXCLUSIVITY, line, ctx->fn->name, msg);
            }
            if (target_fn && ai < target_fn->param_count) {
                uint32_t rt = borrow_call_argument(ctx, target_fn, ai, args[ai].path, at, line);
                if (rt != MIR_NO_LOCAL) {
                    temp_loans[temp_loan_cnt++] = rt;
                    args[ai].path = mir_path_local(rt);
                    args[ai].mode = ctx->fn->locals[rt].type->kind == MIR_TY_VIEW_SLICE ? MIR_MODE_READ : MIR_MODE_COPY;
                }
            }
        }

        MirType *call_ret_ty = ty;
        if (target_fn) {
            call_ret_ty = target_fn->ret_type;
        } else if (cb_local != MIR_NO_LOCAL && ctx->fn->locals[cb_local].type &&
                   ctx->fn->locals[cb_local].type->kind == MIR_TY_CALLBACK &&
                   ctx->fn->locals[cb_local].type->cb_ret) {
            call_ret_ty = ctx->fn->locals[cb_local].type->cb_ret;
        } else if (callee && callee->data_type && callee->data_type->kind == TYPE_CALLBACK) {
            call_ret_ty = lower_type(ctx, callee->data_type->inner, line);
        }

        uint32_t dst = (!call_ret_ty || call_ret_ty->kind == MIR_TY_VOID)
                           ? MIR_NO_LOCAL : new_temp(ctx, call_ret_ty, line);
        uint32_t call_col = n->column > 0 ? (uint32_t)n->column : 0u;
        if (call_col == 0 && argc > 0 && raw_args[0]) {
            ASTNode *a0 = raw_args[0];
            if (a0->type == NODE_INDEX && a0->data.index.object && a0->data.index.object->column > 0)
                call_col = (uint32_t)a0->data.index.object->column;
            else if (a0->column > 0)
                call_col = (uint32_t)a0->column;
        }
        if (call_col == 0) call_col = ctx->mod->cur_build_col;
        MirInst call = {
            .op = target_fn ? MIR_OP_CALL : MIR_OP_CALL_INDIRECT,
            .line = line, .col = call_col, .dst_local = dst,
            .callee_name = target_fn ? target_fn->name : NULL,
            .args = args, .arg_count = argc
        };
        if (!target_fn) {
            if (!ctx->in_unsafe && !ctx->fn->is_unsafe) {
                mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                       "calling a native callback requires an unsafe block");
                return MIR_NO_LOCAL;
            }
            if (has_named) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "a callback requires positional arguments");
                return MIR_NO_LOCAL;
            }
            uint32_t cl = (cb_local != MIR_NO_LOCAL) ? cb_local : lower_expr(ctx, callee);
            if (cl != MIR_NO_LOCAL) {
                MirType *clt = ctx->fn->locals[cl].type;
                if (clt && clt->kind == MIR_TY_CALLBACK) {
                    if (argc != clt->cb_param_count) {
                        char msg[192];
                        snprintf(msg, sizeof(msg), "a callback requires %u arguments", clt->cb_param_count);
                        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
                        return MIR_NO_LOCAL;
                    }
                    if (!validate_callback_type(ctx->mod, clt)) {
                        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                               "callback signatures require C scalars, C pointers, callbacks or complete @c_layout records");
                        return MIR_NO_LOCAL;
                    }
                    /* Reject stack-local address escaping through an indirect callback call. */
                    int cb_tramp = 0;
                    if (clt->cb_ret && (clt->cb_ret->kind == MIR_TY_STRUCT || clt->cb_ret->kind == MIR_TY_BOOL ||
                                        clt->cb_ret->kind == MIR_TY_I8 || clt->cb_ret->kind == MIR_TY_U8 ||
                                        clt->cb_ret->kind == MIR_TY_I16 || clt->cb_ret->kind == MIR_TY_U16))
                        cb_tramp = 1;
                    for (uint32_t pi = 0; pi < clt->cb_param_count && !cb_tramp; ++pi) {
                        MirType *pt = clt->cb_params[pi].type;
                        if (pt && (pt->kind == MIR_TY_STRUCT || pt->kind == MIR_TY_BOOL ||
                                   pt->kind == MIR_TY_I8 || pt->kind == MIR_TY_U8 ||
                                   pt->kind == MIR_TY_I16 || pt->kind == MIR_TY_U16))
                            cb_tramp = 1;
                    }
                    for (uint32_t ai = 0; ai < argc; ++ai) {
                        ASTNode *e = raw_args[ai];
                        while (e && e->type == NODE_CAST) e = e->data.cast.val;
                        if (e && e->type == NODE_AMP && e->data.deref.expr) {
                            MirPath ap;
                            if (lower_path(ctx, e->data.deref.expr, &ap) &&
                                ap.root_local < ctx->fn->local_count &&
                                !ctx->fn->locals[ap.root_local].is_global) {
                                mir_record_build_error(ctx->mod, MIR_ERR_ORIGIN_ESCAPE, line, ctx->fn->name,
                                                       cb_tramp ? "local address may escape through __wky_c_cb_tramp_"
                                                                : "local address may escape through <indirect call>");
                                return MIR_NO_LOCAL;
                            }
                        }
                    }
                }
                call.has_src_path = 1;
                call.src_path = mir_path_local(cl);
            }
        } else {
            for (uint32_t ai = 0; ai < argc && ai < target_fn->param_count; ++ai) {
                MirType *pt = target_fn->params[ai].type;
                MirType *at = arg_tys[ai];
                if (pt && pt->kind == MIR_TY_CALLBACK && at &&
                    (at->kind != MIR_TY_CALLBACK || !mir_types_equal(pt, at))) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "callback values require matching signatures");
                    return MIR_NO_LOCAL;
                }
            }
        }
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, call);
        for (uint32_t li = 0; li < temp_loan_cnt; ++li) {
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_END_LOAN, .line = line, .dst_local = temp_loans[li]
            });
        }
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
    case NODE_MATCH:
        return lower_match_common(ctx, n, expected_ty, 1);
    case NODE_BLOCK: {
        /* Expression block (e.g. from `print`/`println` desugaring) */
        lower_stmt(ctx, n);
        return MIR_NO_LOCAL;
    }
    case NODE_SEND:
    case NODE_RECV:
    case NODE_BREW:
    case NODE_SIP:
    case NODE_DRIP:
    case NODE_SELECT:
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "legacy coroutine/channel syntax (`drip`/`brew`/`sip`/`select`/`<-`) has been removed; use `thread_send` and structured OS-thread concurrency");
        return MIR_NO_LOCAL;
    case NODE_STABLE:
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "legacy `stable` guard has been removed; use static `unique struct` / `view` / `with (mut ...)`");
        return MIR_NO_LOCAL;
    case NODE_SET_LITERAL:
    case NODE_SET_POUR:
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "legacy `set`/`pour` syntax has been removed; use `vec(T)`");
        return MIR_NO_LOCAL;
    case NODE_FILTER:
    case NODE_PRESS:
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "legacy `filter`/`press` error syntax has been removed; use `result<T, E>` with `match` and `errdefer`");
        return MIR_NO_LOCAL;
    default: {
        /* Hard Rule #1: NEVER silently lower unknown AST nodes to MIR_OP_NOP! */
        char msg[192];
        snprintf(msg, sizeof(msg), "unsupported AST expression node (%d) in wky_mir lowering", (int)n->type);
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
        return MIR_NO_LOCAL;
    }
    }
}

/* Real `match` lowering for BOTH statements and expressions (MirEnum, Option, Result). */
static uint32_t lower_match_common(BuildCtx *ctx, ASTNode *n, MirType *expected_ty, int want_value) {
    uint32_t line = resolve_src_line(n->line);
    uint32_t tgt = lower_expr(ctx, n->data.match_stmt.target);
    if (tgt == MIR_NO_LOCAL) return MIR_NO_LOCAL;
    MirType *tgt_ty = ctx->fn->locals[tgt].type;

    int is_opt = (tgt_ty && tgt_ty->kind == MIR_TY_OPTION);
    int is_res = (tgt_ty && tgt_ty->kind == MIR_TY_RESULT);
    const MirEnum *en = (tgt_ty && tgt_ty->kind == MIR_TY_ENUM) ? mir_find_enum(ctx->mod, tgt_ty->name) : NULL;
    if (!is_opt && !is_res && !en) {
        /* Infer enum from first non-else arm if target type wasn't tagged */
        for (ASTNode *a = n->data.match_stmt.arms; a && !en; a = a->next) {
            if (a->data.match_arm.is_else) continue;
            if (a->data.match_arm.enum_name) en = mir_find_enum(ctx->mod, a->data.match_arm.enum_name);
            else if (a->data.match_arm.variant_name) {
                for (const MirEnum *cand = ctx->mod->enums; cand && !en; cand = cand->next)
                    if (mir_find_enum_variant(cand, a->data.match_arm.variant_name)) en = cand;
            }
        }
    }
    if (!is_opt && !is_res && !en) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "match target must be an enum, option<T>, or result<T, E>");
        return MIR_NO_LOCAL;
    }

    /* Validate arms: duplicate arms, unknown variants, binding arity, exhaustiveness. */
    int has_else = 0;
    int covered_opt[2] = {0, 0};
    unsigned char covered_en[256];
    memset(covered_en, 0, sizeof(covered_en));
    for (ASTNode *a = n->data.match_stmt.arms; a; a = a->next) {
        uint32_t aln = resolve_src_line(a->line);
        if (a->data.match_arm.is_else) {
            if (has_else) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, aln, ctx->fn->name,
                                       "duplicate else/_ arm in match");
                return MIR_NO_LOCAL;
            }
            has_else = 1;
            continue;
        }
        const char *vn = a->data.match_arm.variant_name;
        uint32_t bcnt = 0;
        for (ASTNode *b = a->data.match_arm.bindings; b; b = b->next) bcnt++;
        if (is_opt) {
            int idx = (!strcmp(vn, "None")) ? 0 : (!strcmp(vn, "Some") ? 1 : -1);
            if (idx < 0) {
                char msg[192];
                snprintf(msg, sizeof(msg), "invalid option match arm '%s' (expected Some or None)", vn ? vn : "?");
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, aln, ctx->fn->name, msg);
                return MIR_NO_LOCAL;
            }
            uint32_t expect_b = (idx == 1 && tgt_ty->inner && tgt_ty->inner->kind != MIR_TY_VOID) ? 1u : 0u;
            if (bcnt != expect_b) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, aln, ctx->fn->name,
                                       "option pattern binding count mismatch");
                return MIR_NO_LOCAL;
            }
            if (covered_opt[idx]) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, aln, ctx->fn->name,
                                       "duplicate option match arm");
                return MIR_NO_LOCAL;
            }
            covered_opt[idx] = 1;
        } else if (is_res) {
            int idx = (!strcmp(vn, "Err")) ? 0 : (!strcmp(vn, "Ok") ? 1 : -1);
            if (idx < 0) {
                char msg[192];
                snprintf(msg, sizeof(msg), "invalid result match arm '%s' (expected Ok or Err)", vn ? vn : "?");
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, aln, ctx->fn->name, msg);
                return MIR_NO_LOCAL;
            }
            MirType *pt = (idx == 1) ? tgt_ty->inner : tgt_ty->error;
            uint32_t expect_b = (pt && pt->kind != MIR_TY_VOID) ? 1u : 0u;
            if (bcnt != expect_b) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, aln, ctx->fn->name,
                                       "result pattern binding count mismatch");
                return MIR_NO_LOCAL;
            }
            if (covered_opt[idx]) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, aln, ctx->fn->name,
                                       "duplicate result match arm");
                return MIR_NO_LOCAL;
            }
            covered_opt[idx] = 1;
        } else {
            if (a->data.match_arm.enum_name && strcmp(a->data.match_arm.enum_name, en->name)) {
                char msg[256];
                snprintf(msg, sizeof(msg), "variant '%s.%s' does not belong to enum '%s'",
                         a->data.match_arm.enum_name, vn ? vn : "?", en->name);
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, aln, ctx->fn->name, msg);
                return MIR_NO_LOCAL;
            }
            int vidx = -1;
            for (uint32_t i = 0; i < en->variant_count; ++i)
                if (!strcmp(en->variants[i].name, vn)) { vidx = (int)i; break; }
            if (vidx < 0) {
                char msg[256];
                snprintf(msg, sizeof(msg), "unknown variant '%s' on enum '%s'", vn ? vn : "?", en->name);
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, aln, ctx->fn->name, msg);
                return MIR_NO_LOCAL;
            }
            if (bcnt != en->variants[vidx].payload_count) {
                char msg[256];
                snprintf(msg, sizeof(msg), "pattern '%s' expects %u bindings, got %u",
                         vn, en->variants[vidx].payload_count, bcnt);
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, aln, ctx->fn->name, msg);
                return MIR_NO_LOCAL;
            }
            if (vidx < 256 && covered_en[vidx]) {
                char msg[256];
                snprintf(msg, sizeof(msg), "duplicate match arm '%s'", vn);
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, aln, ctx->fn->name, msg);
                return MIR_NO_LOCAL;
            }
            if (vidx < 256) covered_en[vidx] = 1;
        }
    }
    if (!has_else) {
        if (is_opt && (!covered_opt[0] || !covered_opt[1])) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "non-exhaustive match on option<T>: cover both Some and None");
            return MIR_NO_LOCAL;
        }
        if (is_res && (!covered_opt[0] || !covered_opt[1])) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "non-exhaustive match on result<T, E>: cover both Ok and Err");
            return MIR_NO_LOCAL;
        }
        if (en) {
            for (uint32_t i = 0; i < en->variant_count && i < 256; ++i) {
                if (!covered_en[i]) {
                    char msg[256];
                    snprintf(msg, sizeof(msg), "non-exhaustive match: missing '%s.%s'",
                             en->name, en->variants[i].name);
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
                    return MIR_NO_LOCAL;
                }
            }
        }
    }

    MirType *res_ty = NULL;
    uint32_t res_dst = MIR_NO_LOCAL;
    if (want_value) {
        res_ty = expected_ty ? expected_ty
                 : (n->data_type ? lower_type(ctx, n->data_type, line) : mir_type_prim(ctx->mod, MIR_TY_I32));
        if (res_ty->kind != MIR_TY_VOID)
            res_dst = new_temp(ctx, res_ty, line);
    }

    /* A temporary scrutinee owns any payload the selected arm leaves behind.
     * Give it a scope so loop exits from an arm also clean it up. */
    LocalBind *before_match = ctx->binds;
    uint32_t match_depth = ++ctx->scope_depth;
    if (ctx->fn->locals[tgt].is_temp && mir_type_has_heap_drop(ctx->mod, tgt_ty))
        bind_local(ctx, "<match scrutinee>", tgt);

    uint32_t tag_l = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_I64), line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_ENUM_TAG, .line = line, .dst_local = tag_l,
        .has_src_path = 1, .src_path = mir_path_local(tgt)
    });

    uint32_t merge_bb = mir_add_block(ctx->mod, ctx->fn, "match_merge");
    uint32_t dispatch_bb = ctx->cur_bb;
    ASTNode *else_arm = NULL;

    for (ASTNode *arm = n->data.match_stmt.arms; arm; arm = arm->next) {
        if (arm->data.match_arm.is_else) {
            else_arm = arm;
            continue;
        }
        int64_t arm_tag = 0;
        uint32_t vidx = 0;
        if (is_opt) {
            arm_tag = !strcmp(arm->data.match_arm.variant_name, "Some") ? 1 : 0;
            vidx = (uint32_t)arm_tag;
        } else if (is_res) {
            arm_tag = !strcmp(arm->data.match_arm.variant_name, "Ok") ? 1 : 0;
            vidx = (uint32_t)arm_tag;
        } else {
            for (uint32_t i = 0; i < en->variant_count; ++i) {
                if (!strcmp(en->variants[i].name, arm->data.match_arm.variant_name)) {
                    arm_tag = en->variants[i].tag;
                    vidx = i;
                    break;
                }
            }
        }
        uint32_t arm_bb = mir_add_block(ctx->mod, ctx->fn, "match_arm");
        uint32_t next_bb = mir_add_block(ctx->mod, ctx->fn, "match_next");
        uint32_t tag_c = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_I64), line);
        uint32_t eq = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
        mir_emit(ctx->mod, ctx->fn, dispatch_bb, (MirInst){
            .op = MIR_OP_CONST_INT, .line = line, .dst_local = tag_c, .int_imm = arm_tag
        });
        mir_emit(ctx->mod, ctx->fn, dispatch_bb, (MirInst){
            .op = MIR_OP_CMP, .sub_op = MIR_CMP_EQ, .line = line, .dst_local = eq,
            .has_src_path = 1, .src_path = mir_path_local(tag_l),
            .has_src2_path = 1, .src2_path = mir_path_local(tag_c)
        });
        ctx->fn->blocks[dispatch_bb].term = (MirTerm){
            .kind = MIR_TERM_COND_BR, .line = line, .cond_local = eq,
            .target = arm_bb, .else_target = next_bb
        };

        ctx->cur_bb = arm_bb;
        LocalBind *saved = ctx->binds;
        uint32_t depth = ++ctx->scope_depth;
        uint32_t pi = 0;
        for (ASTNode *b = arm->data.match_arm.bindings; b; b = b->next, ++pi) {
            MirType *bt = NULL;
            if (is_opt) bt = tgt_ty->inner;
            else if (is_res) bt = (vidx == 1) ? tgt_ty->inner : tgt_ty->error;
            else if (en && pi < en->variants[vidx].payload_count) bt = en->variants[vidx].payload_types[pi];
            if (!bt) bt = lower_type(ctx, b->data_type, line);
            if (!ctx->fn->locals[tgt].is_temp && mir_type_has_heap_drop(ctx->mod, bt)) {
                mir_record_build_error(ctx->mod, MIR_ERR_OWNERSHIP, line, ctx->fn->name,
                                       "use match move(...) to extract an owning payload");
            }
            uint32_t bid = mir_add_local(ctx->mod, ctx->fn, b->data.var_decl.name, bt, 0,
                                         MIR_MODE_COPY, (int)resolve_src_line(b->line));
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ENUM_PAYLOAD, .line = line, .dst_local = bid,
                .has_src_path = 1, .src_path = mir_path_local(tgt),
                .variant_index = vidx, .field_index = pi
            });
            bind_local(ctx, b->data.var_decl.name, bid);
        }
        if (want_value && res_dst != MIR_NO_LOCAL && arm->data.match_arm.body &&
            arm->data.match_arm.body->type != NODE_BLOCK) {
            uint32_t av = lower_expr_as(ctx, arm->data.match_arm.body, res_ty);
            if (av != MIR_NO_LOCAL && ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
                if (!expected_ty && !n->data_type && av < ctx->fn->local_count && ctx->fn->locals[av].type)
                    ctx->fn->locals[res_dst].type = ctx->fn->locals[av].type;
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                    .has_dst_path = 1, .dst_path = mir_path_local(res_dst),
                    .has_src_path = 1, .src_path = mir_path_local(av), .has_dst_overwrite = 1
                });
            }
        } else {
            lower_stmt(ctx, arm->data.match_arm.body);
        }
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
            emit_scope_drops_down_to(ctx, depth, line);
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
        }
        ctx->scope_depth--;
        ctx->binds = saved;
        dispatch_bb = next_bb;
    }

    ctx->cur_bb = dispatch_bb;
    if (else_arm) {
        if (want_value && res_dst != MIR_NO_LOCAL && else_arm->data.match_arm.body &&
            else_arm->data.match_arm.body->type != NODE_BLOCK) {
            uint32_t av = lower_expr_as(ctx, else_arm->data.match_arm.body, res_ty);
            if (av != MIR_NO_LOCAL && ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                    .has_dst_path = 1, .dst_path = mir_path_local(res_dst),
                    .has_src_path = 1, .src_path = mir_path_local(av), .has_dst_overwrite = 1
                });
            }
        } else {
            lower_stmt(ctx, else_arm->data.match_arm.body);
        }
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
    } else {
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_UNREACHABLE, .line = line };
    }
    ctx->cur_bb = merge_bb;
    emit_scope_drops_down_to(ctx, match_depth, line);
    ctx->scope_depth--;
    ctx->binds = before_match;
    return res_dst;
}

static void lower_stmt_impl(BuildCtx *ctx, ASTNode *n);
static void lower_stmt(BuildCtx *ctx, ASTNode *n) {
    if (!n) return;
    uint32_t saved_col = ctx->mod->cur_build_col;
    if (n->column > 0) ctx->mod->cur_build_col = (uint32_t)n->column;
    lower_stmt_impl(ctx, n);
    ctx->mod->cur_build_col = saved_col;
}

static void lower_scoped_stmt(BuildCtx *ctx, ASTNode *stmt) {
    if (!stmt || stmt->type == NODE_BLOCK) {
        lower_stmt(ctx, stmt);
        return;
    }
    ASTNode child = *stmt;
    child.next = NULL;
    ASTNode block = { .type = NODE_BLOCK, .line = stmt->line, .column = stmt->column };
    block.data.block.stmts = &child;
    lower_stmt(ctx, &block);
}

static ASTNode index_call(ASTNode *site, ASTNode *name, ASTNode *args) {
    ASTNode call = { .type = NODE_CALL, .line = site->line, .column = site->column };
    call.data.call.callee = name;
    call.data.call.args = args;
    return call;
}

static void lower_index_assignment(BuildCtx *ctx, ASTNode *target, ASTNode *rhs, uint32_t line) {
    ASTNode receiver = *target->data.index.object;
    ASTNode key = *target->data.index.index;
    ASTNode value = *rhs;
    ASTNode setter_name = { .type = NODE_VAR_REF, .line = target->line, .column = target->column };
    setter_name.data.var_ref.name = target->data.index.setter_name;
    receiver.next = &key;
    key.next = &value;
    value.next = NULL;
    ASTNode setter = index_call(target, &setter_name, &receiver);

    if (rhs->type != NODE_BINARY_OP || rhs->data.bin_op.left != target) {
        (void)lower_expr(ctx, &setter);
        return;
    }
    const MirFunc *setter_sig = mir_find_func(ctx->mod, target->data.index.setter_name);
    const MirFunc *getter_sig = mir_find_func(ctx->mod, target->data.index.overload_name);
    MirPath place;
    if (!setter_sig || !getter_sig || !getter_sig->param_count ||
        !lower_path(ctx, target->data.index.object, &place)) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "compound indexed assignment requires a receiver, getter, and setter");
        return;
    }
    uint32_t loan = borrow_call_argument(ctx, setter_sig, 0, place, mir_path_type(ctx, &place), line);
    if (loan == MIR_NO_LOCAL) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "compound indexed assignment requires a borrowed receiver");
        return;
    }
    uint32_t index = lower_expr(ctx, target->data.index.index);
    if (index == MIR_NO_LOCAL) return;
    LocalBind *saved = ctx->binds;
    bind_local(ctx, "$index_receiver", loan);
    bind_local(ctx, "$index_key", index);
    receiver.type = NODE_VAR_REF;
    receiver.data.var_ref.name = "$index_receiver";
    key.type = NODE_VAR_REF;
    key.data.var_ref.name = "$index_key";

    ASTNode getter_name = setter_name;
    getter_name.data.var_ref.name = target->data.index.overload_name;
    ASTNode get_key = key;
    get_key.next = NULL;
    ASTNode get_object = receiver;
    ASTNode get_receiver = receiver;
    get_receiver.next = &get_key;
    if (getter_sig->params[0].type->kind == MIR_TY_STRUCT) {
        get_receiver.type = NODE_DEREF;
        get_receiver.data.deref.expr = &get_object;
    }
    ASTNode getter = index_call(target, &getter_name, &get_receiver);
    value.data.bin_op.left = &getter;
    (void)lower_expr(ctx, &setter);
    ctx->binds = saved;
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_END_LOAN, .line = line, .dst_local = loan
    });
}

static void lower_stmt_impl(BuildCtx *ctx, ASTNode *n) {
    if (!n) return;
    uint32_t line = resolve_src_line(n->line);
    switch (n->type) {
    case NODE_BLOCK: {
        LocalBind *saved = ctx->binds;
        ErrDeferEntry *saved_ed = ctx->errdefers;
        DeferEntry *saved_d = ctx->defers;
        uint32_t depth = ++ctx->scope_depth;
        for (ASTNode *s = n->data.block.stmts; s; s = s->next) {
            lower_stmt(ctx, s);
            if (ctx->fn->blocks[ctx->cur_bb].term.kind != MIR_TERM_NONE) {
                if (s->next) {
                    still_diag_warn_node(STILL_W_UNREACHABLE, ctx->mod->source_file,
                                         s->next, "unreachable statement");
                }
                break;
            }
        }
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
            emit_defers_down_to(ctx, depth);
            if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
                emit_scope_drops_down_to(ctx, depth, line);
        }
        ctx->scope_depth--;
        ctx->binds = saved;
        ctx->errdefers = saved_ed;
        ctx->defers = saved_d;
        break;
    }
    case NODE_DEFER: {
        DeferEntry *e = arena_alloc(ctx->arena, sizeof(*e));
        e->stmt = n->data.defer.stmt;
        e->scope_depth = ctx->scope_depth;
        e->captures = NULL;
        for (ASTNode *cap = n->data.defer.captures; cap; cap = cap->next) {
            const char *cname = (cap->type == NODE_VAR_DECL) ? cap->data.var_decl.name
                                : ((cap->type == NODE_VAR_REF) ? cap->data.var_ref.name : NULL);
            if (!cname) continue;
            uint32_t src_id = lookup_or_bind_global(ctx, cname, line);
            if (src_id == MIR_NO_LOCAL) continue;
            MirType *ct = ctx->fn->locals[src_id].type;
            uint32_t snap = new_temp(ctx, ct, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_COPY, .line = line, .dst_local = snap,
                .has_src_path = 1, .src_path = mir_path_local(src_id)
            });
            DeferCapture *dc = arena_alloc(ctx->arena, sizeof(*dc));
            dc->name = arena_strdup(ctx->arena, cname);
            dc->snap_local = snap;
            dc->next = e->captures;
            e->captures = dc;
        }
        e->next = ctx->defers;
        ctx->defers = e;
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
        DeferEntry *saved_d = ctx->defers;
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
            MirPath ap;
            if (!lower_path(ctx, pair_arr, &ap)) {
                uint32_t ao = lower_expr(ctx, pair_arr);
                ap = mir_path_local(ao != MIR_NO_LOCAL ? ao : 0);
            }
            uint32_t il = lower_expr(ctx, pair_i);
            uint32_t jl = lower_expr(ctx, pair_j);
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
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
            emit_defers_down_to(ctx, depth);
            if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
                emit_scope_drops_down_to(ctx, depth, line);
        }
        ctx->scope_depth--;
        ctx->binds = saved;
        ctx->errdefers = saved_ed;
        ctx->defers = saved_d;
        break;
    }
    case NODE_CONST_DECL:
    case NODE_VAR_DECL: {
        if (n->data.var_decl.is_orbit) {
            LocalBind *scope = ctx->binds;
            bind_local(ctx, n->data.var_decl.name, MIR_NO_LOCAL);
            ctx->binds->orbit = n;
            ctx->binds->orbit_scope = scope;
            check_orbit_declaration(ctx, ctx->binds, line);
            break;
        }
        int is_const = (n->type == NODE_CONST_DECL) || n->data.var_decl.is_const;
        int is_ghost = n->data.var_decl.is_ghost;
        int saved_ghost = ctx->mod->emitting_ghost;
        if (is_ghost) ctx->mod->emitting_ghost = 1;
        MirType *decl_ty = n->data_type ? lower_type(ctx, n->data_type, line) : NULL;
        uint32_t val = MIR_NO_LOCAL;
        if (n->data.var_decl.init) {
            val = lower_expr_as(ctx, n->data.var_decl.init, decl_ty);
            if (!decl_ty && val != MIR_NO_LOCAL && val < ctx->fn->local_count && ctx->fn->locals[val].type)
                decl_ty = ctx->fn->locals[val].type;
        }
        if (!decl_ty) decl_ty = mir_type_prim(ctx->mod, MIR_TY_I32);
        if (is_ghost && !mir_type_is_copy(ctx->mod, decl_ty)) {
            mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                   "`ghost` bindings must have a Copy value type so proof erasure cannot affect ownership or drops");
        }
        check_opaque_value_type(ctx, decl_ty, line);
        if (decl_ty->kind == MIR_TY_CALLBACK) {
            if (!validate_callback_type(ctx->mod, decl_ty)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "callback signatures require C scalars, C pointers, callbacks or complete @c_layout records");
            }
            if (val != MIR_NO_LOCAL && ctx->fn->locals[val].type &&
                ctx->fn->locals[val].type->kind == MIR_TY_CALLBACK &&
                !mir_types_equal(decl_ty, ctx->fn->locals[val].type)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "callback values require matching signatures");
            }
        }
        uint32_t id = mir_add_local(ctx->mod, ctx->fn, n->data.var_decl.name, decl_ty, 0,
                                    MIR_MODE_COPY, (int)line);
        if (n->data_type && n->data_type->refinement_name)
            ctx->fn->locals[id].refinement_name = arena_strdup(ctx->arena, n->data_type->refinement_name);
        ctx->fn->locals[id].is_const = is_const;
        ctx->fn->locals[id].is_ghost = is_ghost;
        if (val != MIR_NO_LOCAL) {
            MirType *vt = ctx->fn->locals[val].type;
            /* Reject implicit copy/move of non-Copy owned values from bare lvalues without `move(...)`. */
            if (n->data.var_decl.init &&
                (n->data.var_decl.init->type == NODE_VAR_REF ||
                 n->data.var_decl.init->type == NODE_MEMBER_ACCESS) &&
                !mir_type_is_copy(ctx->mod, decl_ty) &&
                !mir_type_is_view(ctx->mod, decl_ty) &&
                decl_ty->kind != MIR_TY_VIEW_SLICE) {
                mir_record_build_error(ctx->mod, MIR_ERR_OWNERSHIP, line, ctx->fn->name,
                                       "cannot copy non-Copy owned value; use explicit `move(...)` to transfer ownership");
            }
            /* Handle array/Vec -> slice coercion on `[]T s = arr;` */
            if (decl_ty->kind == MIR_TY_VIEW_SLICE && vt &&
                (vt->kind == MIR_TY_ARRAY || vt->kind == MIR_TY_VEC)) {
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_SUBVIEW, .line = line, .dst_local = id,
                    .has_src_path = 1, .src_path = mir_path_local(val)
                });
            } else {
                MirInst st = {
                    .op = mir_type_is_copy(ctx->mod, decl_ty) ? MIR_OP_COPY : MIR_OP_MOVE,
                    .line = line, .dst_local = id,
                    .has_src_path = 1, .src_path = mir_path_local(val)
                };
                if (val == id || n->data.var_decl.init->type == NODE_LITERAL)
                    st.op = MIR_OP_COPY;
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, st);
            }
        }
        bind_local(ctx, n->data.var_decl.name, id);
        ctx->mod->emitting_ghost = saved_ghost;
        break;
    }
    case NODE_ASSIGN: {
        ASTNode *target = n->data.assign.target;
        if (target->type == NODE_INDEX && target->data.index.setter_name) {
            lower_index_assignment(ctx, target, n->data.assign.value, line);
            break;
        }
        MirPath dst;
        int has_dst = lower_path(ctx, n->data.assign.target, &dst);
        if (!has_dst) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "invalid assignment target");
            break;
        }
        if (dst.root_local < ctx->fn->local_count && ctx->fn->locals[dst.root_local].is_const) {
            char msg[256];
            snprintf(msg, sizeof(msg), "cannot assign to immutable `const` binding '%s'",
                     ctx->fn->locals[dst.root_local].name);
            mir_record_build_error(ctx->mod, MIR_ERR_EXCLUSIVITY, line, ctx->fn->name, msg);
            break;
        }
        MirType *dst_ty = mir_path_type(ctx, &dst);
        check_union_access(ctx, &dst, line);
        const ASTNode *saved_place = ctx->evaluated_place;
        MirPath saved_path = ctx->evaluated_path;
        int saved_ghost_a = ctx->mod->emitting_ghost;
        if (dst.root_local < ctx->fn->local_count && ctx->fn->locals[dst.root_local].is_ghost)
            ctx->mod->emitting_ghost = 1;
        ctx->evaluated_place = n->data.assign.target;
        ctx->evaluated_path = dst;
        uint32_t val = lower_expr_as(ctx, n->data.assign.value, dst_ty);
        ctx->evaluated_place = saved_place;
        ctx->evaluated_path = saved_path;
        if (val != MIR_NO_LOCAL) {
            if (n->data.assign.value &&
                (n->data.assign.value->type == NODE_VAR_REF ||
                 n->data.assign.value->type == NODE_MEMBER_ACCESS) &&
                dst_ty && !mir_type_is_copy(ctx->mod, dst_ty) &&
                !mir_type_is_view(ctx->mod, dst_ty) &&
                dst_ty->kind != MIR_TY_VIEW_SLICE) {
                mir_record_build_error(ctx->mod, MIR_ERR_OWNERSHIP, line, ctx->fn->name,
                                       "cannot copy non-Copy owned value; use explicit `move(...)` to transfer ownership");
            }
            int is_glob_write = (dst.root_local < ctx->fn->local_count &&
                                 ctx->fn->locals[dst.root_local].is_global);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = is_glob_write ? MIR_OP_GLOBAL_STORE
                                    : ((dst.proj_count > 0) ? MIR_OP_REINIT : MIR_OP_STORE),
                .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = dst,
                .has_src_path = 1, .src_path = mir_path_local(val),
                .has_dst_overwrite = (dst.proj_count == 0),
                .is_unchecked = ctx->in_unchecked
            });
        }
        ctx->mod->emitting_ghost = saved_ghost_a;
        break;
    }
    case NODE_RETURN: {
        int is_err_ret = 0;
        if (n->data.ret_stmt.expr && n->data.ret_stmt.expr->type == NODE_CALL &&
            n->data.ret_stmt.expr->data.call.callee &&
            n->data.ret_stmt.expr->data.call.callee->type == NODE_VAR_REF) {
            const char *rn = n->data.ret_stmt.expr->data.call.callee->data.var_ref.name;
            if (rn && (!strcmp(rn, "Err") || !strcmp(rn, "fault") || !strcmp(rn, "Fault") ||
                       (!strcmp(rn, "err") && ctx->fn->ret_type->kind == MIR_TY_RESULT)))
                is_err_ret = 1;
        }
        /* Evaluate return value BEFORE running defers (matches C/Whisky return-then-defer order!),
         * EXCEPT errdefer runs BEFORE evaluating the Err(...) return so rollback happens before exit! */
        if (is_err_ret) emit_errdefers_lifo(ctx);
        MirTerm t = { .kind = is_err_ret ? MIR_TERM_FAULT_RET : MIR_TERM_RET,
                      .line = line, .col = ctx->mod->cur_build_col };
        if (n->data.ret_stmt.expr) {
            MirPath rp;
            if (!is_err_ret && !ctx->defers && lower_path(ctx, n->data.ret_stmt.expr, &rp) && rp.proj_count > 0 &&
                mir_type_contains_owner(ctx->mod, mir_path_type(ctx, &rp))) {
                t.has_ret_path = 1;
                t.ret_path = rp;
            } else {
                uint32_t v = lower_expr_as(ctx, n->data.ret_stmt.expr, ctx->fn->ret_type);
                if (v != MIR_NO_LOCAL) {
                    if (ctx->defers) {
                        /* Copy return value to a fresh temp so defers mutating locals cannot clobber it! */
                        MirType *rvt = ctx->fn->locals[v].type ? ctx->fn->locals[v].type : ctx->fn->ret_type;
                        uint32_t rtmp = new_temp(ctx, rvt, line);
                        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                            .op = mir_type_is_copy(ctx->mod, rvt) ? MIR_OP_COPY : MIR_OP_MOVE,
                            .line = line, .dst_local = rtmp,
                            .has_src_path = 1, .src_path = mir_path_local(v)
                        });
                        v = rtmp;
                    }
                    t.has_ret_path = 1;
                    t.ret_path = mir_path_local(v);
                }
            }
        }
        emit_defers_down_to(ctx, 0);
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
            ctx->fn->blocks[ctx->cur_bb].term = t;
        break;
    }
    case NODE_IF: {
        uint32_t cond_raw = lower_expr(ctx, n->data.if_stmt.cond);
        uint32_t cond = ensure_bool(ctx, cond_raw, line);
        int neg = 0;
        MirFact *then_fact = extract_cond_fact(ctx, n->data.if_stmt.cond, &neg);
        uint32_t then_bb = mir_add_block(ctx->mod, ctx->fn, "if_then");
        uint32_t else_bb = n->data.if_stmt.else_block ? mir_add_block(ctx->mod, ctx->fn, "if_else") : 0;
        uint32_t merge_bb = mir_add_block(ctx->mod, ctx->fn, "if_merge");
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
            .kind = MIR_TERM_COND_BR, .line = line,
            .cond_local = cond,
            .target = then_bb,
            .else_target = n->data.if_stmt.else_block ? else_bb : merge_bb,
            .then_fact = then_fact
        };
        ctx->cur_bb = then_bb;
        lower_scoped_stmt(ctx, n->data.if_stmt.then_block);
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
        if (n->data.if_stmt.else_block) {
            ctx->cur_bb = else_bb;
            lower_scoped_stmt(ctx, n->data.if_stmt.else_block);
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
        if (n->data.while_stmt.invariant_expr)
            ctx->fn->blocks[hdr].loop_invariant_expr =
                arena_strdup(ctx->arena, n->data.while_stmt.invariant_expr);
        if (n->data.while_stmt.decreases_expr)
            ctx->fn->blocks[hdr].loop_decreases_expr =
                arena_strdup(ctx->arena, n->data.while_stmt.decreases_expr);
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
        ctx->cur_bb = hdr;
        uint32_t cond_raw = lower_expr(ctx, n->data.while_stmt.cond);
        uint32_t cond = ensure_bool(ctx, cond_raw, line);
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
            .kind = MIR_TERM_COND_BR, .line = line,
            .cond_local = cond, .target = body, .else_target = exit_bb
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
        DeferEntry *saved_d = ctx->defers;
        uint32_t depth = ++ctx->scope_depth;
        for (ASTNode *init = n->data.for_stmt.init; init; init = init->next) lower_stmt(ctx, init);
        const char *ind_name = NULL;
        if (n->data.for_stmt.init && !n->data.for_stmt.init->next &&
            n->data.for_stmt.init->type == NODE_VAR_DECL &&
            n->data.for_stmt.cond && n->data.for_stmt.cond->type == NODE_BINARY_OP &&
            n->data.for_stmt.cond->data.bin_op.left &&
            n->data.for_stmt.cond->data.bin_op.left->type == NODE_VAR_REF &&
            n->data.for_stmt.step && n->data.for_stmt.step->type == NODE_ASSIGN &&
            n->data.for_stmt.step->data.assign.target &&
            n->data.for_stmt.step->data.assign.target->type == NODE_VAR_REF &&
            n->data.for_stmt.step->data.assign.value &&
            n->data.for_stmt.step->data.assign.value->type == NODE_BINARY_OP &&
            n->data.for_stmt.step->data.assign.value->data.bin_op.right &&
            n->data.for_stmt.step->data.assign.value->data.bin_op.right->type == NODE_LITERAL &&
            n->data.for_stmt.step->data.assign.value->data.bin_op.right->data.literal.i64_val > 0 &&
            (((n->data.for_stmt.cond->data.bin_op.op == TOK_LANGLE ||
               n->data.for_stmt.cond->data.bin_op.op == TOK_LEQ) &&
              n->data.for_stmt.step->data.assign.value->data.bin_op.op == TOK_PLUS) ||
             ((n->data.for_stmt.cond->data.bin_op.op == TOK_RANGLE ||
               n->data.for_stmt.cond->data.bin_op.op == TOK_REQ) &&
              n->data.for_stmt.step->data.assign.value->data.bin_op.op == TOK_MINUS))) {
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
        if (n->data.for_stmt.invariant_expr)
            ctx->fn->blocks[hdr].loop_invariant_expr =
                arena_strdup(ctx->arena, n->data.for_stmt.invariant_expr);
        if (n->data.for_stmt.decreases_expr)
            ctx->fn->blocks[hdr].loop_decreases_expr =
                arena_strdup(ctx->arena, n->data.for_stmt.decreases_expr);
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
            uint32_t cond_raw = lower_expr(ctx, n->data.for_stmt.cond);
            uint32_t cond = ensure_bool(ctx, cond_raw, line);
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
                .kind = MIR_TERM_COND_BR, .line = line,
                .cond_local = cond, .target = body, .else_target = exit_bb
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
        emit_defers_down_to(ctx, depth);
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
            emit_scope_drops_down_to(ctx, depth, line);
        ctx->scope_depth--;
        ctx->binds = saved;
        ctx->defers = saved_d;
        break;
    }
    case NODE_MATCH:
        (void)lower_match_common(ctx, n, NULL, 0);
        break;
    case NODE_SWITCH: {
        uint32_t sv = lower_expr(ctx, n->data.switch_stmt.value);
        MirType *sv_ty = (sv != MIR_NO_LOCAL && ctx->fn->locals[sv].type)
                             ? ctx->fn->locals[sv].type : mir_type_prim(ctx->mod, MIR_TY_I32);
        uint32_t merge_bb = mir_add_block(ctx->mod, ctx->fn, "sw_merge");
        uint32_t case_cnt = 0;
        for (ASTNode *cs = n->data.switch_stmt.cases; cs; cs = cs->next) case_cnt++;
        if (case_cnt == 0) {
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
            ctx->cur_bb = merge_bb;
            break;
        }
        uint32_t *case_bbs = arena_alloc(ctx->arena, sizeof(*case_bbs) * case_cnt);
        ASTNode **case_nodes = arena_alloc(ctx->arena, sizeof(*case_nodes) * case_cnt);
        int default_idx = -1;
        {
            uint32_t ci = 0;
            for (ASTNode *cs = n->data.switch_stmt.cases; cs; cs = cs->next, ++ci) {
                case_bbs[ci] = mir_add_block(ctx->mod, ctx->fn, "sw_case");
                case_nodes[ci] = cs;
                if (!cs->data.case_stmt.expr) default_idx = (int)ci;
            }
        }
        /* Dispatch chain: test each non-default case against sv; fall back to default or merge_bb. */
        uint32_t dispatch_bb = ctx->cur_bb;
        for (uint32_t ci = 0; ci < case_cnt; ++ci) {
            if (!case_nodes[ci]->data.case_stmt.expr) continue;
            ctx->cur_bb = dispatch_bb;
            uint32_t cv = lower_expr_as(ctx, case_nodes[ci]->data.case_stmt.expr, sv_ty);
            uint32_t eq = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CMP, .sub_op = MIR_CMP_EQ, .line = line, .dst_local = eq,
                .has_src_path = 1, .src_path = mir_path_local(sv != MIR_NO_LOCAL ? sv : 0),
                .has_src2_path = 1, .src2_path = mir_path_local(cv != MIR_NO_LOCAL ? cv : 0)
            });
            uint32_t next_bb = mir_add_block(ctx->mod, ctx->fn, "sw_next");
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
                .kind = MIR_TERM_COND_BR, .line = line, .cond_local = eq,
                .target = case_bbs[ci], .else_target = next_bb
            };
            dispatch_bb = next_bb;
        }
        ctx->fn->blocks[dispatch_bb].term = (MirTerm){
            .kind = MIR_TERM_BR, .line = line,
            .target = (default_idx >= 0) ? case_bbs[default_idx] : merge_bb
        };
        /* Lower each case body (C-style fallthrough into next case if no break/return!). */
        int old_loop = ctx->has_loop;
        uint32_t old_b = ctx->break_bb, old_ld = ctx->loop_scope_depth;
        ctx->has_loop = 1; ctx->break_bb = merge_bb; ctx->loop_scope_depth = ctx->scope_depth + 1;
        for (uint32_t ci = 0; ci < case_cnt; ++ci) {
            ctx->cur_bb = case_bbs[ci];
            for (ASTNode *st = case_nodes[ci]->data.case_stmt.body; st; st = st->next) {
                lower_stmt(ctx, st);
                if (ctx->fn->blocks[ctx->cur_bb].term.kind != MIR_TERM_NONE) break;
            }
            if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
                uint32_t fall = (ci + 1 < case_cnt) ? case_bbs[ci + 1] : merge_bb;
                ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = fall };
            }
        }
        ctx->has_loop = old_loop; ctx->break_bb = old_b; ctx->loop_scope_depth = old_ld;
        ctx->cur_bb = merge_bb;
        break;
    }
    case NODE_BATCH: {
        ASTNode *col_ast = n->data.batch.collection;
        LocalBind *saved = ctx->binds;
        DeferEntry *saved_d = ctx->defers;
        uint32_t depth = ++ctx->scope_depth;
        if (col_ast && col_ast->type == NODE_RANGE) {
            /* `for (let x : lo..hi)` or `lo..=hi` */
            uint32_t lo = col_ast->data.range.left ? lower_expr(ctx, col_ast->data.range.left) : MIR_NO_LOCAL;
            MirType *rty = (lo != MIR_NO_LOCAL && ctx->fn->locals[lo].type)
                               ? ctx->fn->locals[lo].type : mir_type_prim(ctx->mod, MIR_TY_I32);
            uint32_t hi = col_ast->data.range.right ? lower_expr_as(ctx, col_ast->data.range.right, rty) : MIR_NO_LOCAL;
            if (lo == MIR_NO_LOCAL) {
                if (hi != MIR_NO_LOCAL && ctx->fn->locals[hi].type) rty = ctx->fn->locals[hi].type;
                lo = new_temp(ctx, rty, line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_CONST_INT, .line = line, .dst_local = lo, .int_imm = 0
                });
            }
            uint32_t it = mir_add_local(ctx->mod, ctx->fn, n->data.batch.iterator_var ? n->data.batch.iterator_var : "_it",
                                        rty, 0, MIR_MODE_COPY, (int)line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_COPY, .line = line, .dst_local = it,
                .has_src_path = 1, .src_path = mir_path_local(lo)
            });
            bind_local(ctx, ctx->fn->locals[it].name, it);
            uint32_t hdr = mir_add_block(ctx->mod, ctx->fn, "rng_hdr");
            uint32_t body = mir_add_block(ctx->mod, ctx->fn, "rng_body");
            uint32_t step = mir_add_block(ctx->mod, ctx->fn, "rng_step");
            uint32_t exit_bb = mir_add_block(ctx->mod, ctx->fn, "rng_exit");
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
            ctx->cur_bb = hdr;
            uint32_t cond = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CMP,
                .sub_op = col_ast->data.range.is_inclusive ? MIR_CMP_LE : MIR_CMP_LT,
                .line = line, .dst_local = cond,
                .has_src_path = 1, .src_path = mir_path_local(it),
                .has_src2_path = 1, .src2_path = mir_path_local(hi != MIR_NO_LOCAL ? hi : it)
            });
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
                .kind = MIR_TERM_COND_BR, .line = line, .cond_local = cond, .target = body, .else_target = exit_bb
            };
            int old_loop = ctx->has_loop;
            uint32_t old_b = ctx->break_bb, old_c = ctx->continue_bb, old_ld = ctx->loop_scope_depth;
            ctx->has_loop = 1; ctx->break_bb = exit_bb; ctx->continue_bb = step;
            ctx->loop_scope_depth = ctx->scope_depth + 1;
            ctx->cur_bb = body;
            lower_stmt(ctx, n->data.batch.body);
            if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
                ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = step };
            ctx->cur_bb = step;
            uint32_t one = new_temp(ctx, rty, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CONST_INT, .line = line, .dst_local = one, .int_imm = 1
            });
            uint32_t nxt = new_temp(ctx, rty, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_WRAP_BINOP, .sub_op = MIR_BIN_ADD, .line = line, .dst_local = nxt,
                .has_src_path = 1, .src_path = mir_path_local(it),
                .has_src2_path = 1, .src2_path = mir_path_local(one)
            });
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_local(it),
                .has_src_path = 1, .src_path = mir_path_local(nxt), .has_dst_overwrite = 1
            });
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
            ctx->has_loop = old_loop; ctx->break_bb = old_b; ctx->continue_bb = old_c;
            ctx->loop_scope_depth = old_ld;
            ctx->cur_bb = exit_bb;
        } else {
            /* `for (let elem : arr_or_slice_or_vec)` */
            MirPath cp;
            if (!lower_path(ctx, col_ast, &cp)) {
                uint32_t cid = lower_expr(ctx, col_ast);
                cp = mir_path_local(cid != MIR_NO_LOCAL ? cid : 0);
            }
            MirType *cty = mir_path_type(ctx, &cp);
            MirType *unw = (cty && cty->kind == MIR_TY_VIEW_REF && cty->inner) ? cty->inner : cty;
            MirType *ety = (unw && unw->inner) ? unw->inner : mir_type_prim(ctx->mod, MIR_TY_I64);
            MirType *i64t = mir_type_prim(ctx->mod, MIR_TY_I64);
            uint32_t len_l = new_temp(ctx, i64t, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_SLICE_LEN, .line = line, .dst_local = len_l,
                .has_src_path = 1, .src_path = cp
            });
            uint32_t idx_l = new_temp(ctx, i64t, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CONST_INT, .line = line, .dst_local = idx_l, .int_imm = 0
            });
            uint32_t hdr = mir_add_block(ctx->mod, ctx->fn, "iter_hdr");
            uint32_t body = mir_add_block(ctx->mod, ctx->fn, "iter_body");
            uint32_t step = mir_add_block(ctx->mod, ctx->fn, "iter_step");
            uint32_t exit_bb = mir_add_block(ctx->mod, ctx->fn, "iter_exit");
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
            ctx->cur_bb = hdr;
            uint32_t cond = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CMP, .sub_op = MIR_CMP_LT, .line = line, .dst_local = cond,
                .has_src_path = 1, .src_path = mir_path_local(idx_l),
                .has_src2_path = 1, .src2_path = mir_path_local(len_l)
            });
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
                .kind = MIR_TERM_COND_BR, .line = line, .cond_local = cond, .target = body, .else_target = exit_bb
            };
            int old_loop = ctx->has_loop;
            uint32_t old_b = ctx->break_bb, old_c = ctx->continue_bb, old_ld = ctx->loop_scope_depth;
            ctx->has_loop = 1; ctx->break_bb = exit_bb; ctx->continue_bb = step;
            ctx->loop_scope_depth = ctx->scope_depth + 1;
            ctx->cur_bb = body;
            if (n->data.batch.iterator_var) {
                uint32_t el = mir_add_local(ctx->mod, ctx->fn, n->data.batch.iterator_var, ety, 0,
                                            MIR_MODE_COPY, (int)line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = mir_type_is_view(ctx->mod, ety) ? MIR_OP_SUBVIEW : MIR_OP_LOAD,
                    .line = line, .dst_local = el,
                    .has_src_path = 1,
                    .src_path = mir_path_index(ctx->arena, cp, mir_sym_local(idx_l))
                });
                bind_local(ctx, n->data.batch.iterator_var, el);
            }
            lower_stmt(ctx, n->data.batch.body);
            if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
                ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = step };
            ctx->cur_bb = step;
            uint32_t one = new_temp(ctx, i64t, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CONST_INT, .line = line, .dst_local = one, .int_imm = 1
            });
            uint32_t nxt = new_temp(ctx, i64t, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_WRAP_BINOP, .sub_op = MIR_BIN_ADD, .line = line, .dst_local = nxt,
                .has_src_path = 1, .src_path = mir_path_local(idx_l),
                .has_src2_path = 1, .src2_path = mir_path_local(one)
            });
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_local(idx_l),
                .has_src_path = 1, .src_path = mir_path_local(nxt), .has_dst_overwrite = 1
            });
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
            ctx->has_loop = old_loop; ctx->break_bb = old_b; ctx->continue_bb = old_c;
            ctx->loop_scope_depth = old_ld;
            ctx->cur_bb = exit_bb;
        }
        emit_defers_down_to(ctx, depth);
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
            emit_scope_drops_down_to(ctx, depth, line);
        ctx->scope_depth--;
        ctx->binds = saved;
        ctx->defers = saved_d;
        break;
    }
    case NODE_BREAK:
        if (ctx->has_loop) {
            emit_defers_down_to(ctx, ctx->loop_scope_depth);
            if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
                emit_scope_drops_down_to(ctx, ctx->loop_scope_depth, line);
                ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = ctx->break_bb };
            }
        }
        break;
    case NODE_CONTINUE:
        if (ctx->has_loop) {
            emit_defers_down_to(ctx, ctx->loop_scope_depth);
            if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
                emit_scope_drops_down_to(ctx, ctx->loop_scope_depth, line);
                ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = ctx->continue_bb };
            }
        }
        break;
    case NODE_DROP: {
        MirPath p;
        if (lower_path(ctx, n->data.drop.val, &p)) {
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_DROP, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_src_path = 1, .src_path = p
            });
        }
        break;
    }
    case NODE_ASM:
        ctx->fn->assurance.has_inline_asm = 1;
        ctx->fn->assurance.has_unsafe = 1;
        break;
    case NODE_UNSAFE_BLOCK:
    case NODE_UNCHECKED_BLOCK: {
        int unchecked = n->type == NODE_UNCHECKED_BLOCK;
        if (unchecked && !ctx->in_unsafe && !ctx->fn->is_unsafe) {
            mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                   "unchecked requires an unsafe block");
            break;
        }
        int prev_unsafe = ctx->in_unsafe, prev_unchecked = ctx->in_unchecked;
        ctx->in_unsafe = 1;
        if (unchecked) ctx->in_unchecked = 1;
        ctx->fn->assurance.has_unsafe = 1;
        ASTNode block = *n;
        block.type = NODE_BLOCK;
        lower_stmt(ctx, &block);
        ctx->in_unsafe = prev_unsafe;
        ctx->in_unchecked = prev_unchecked;
        break;
    }
    case NODE_ALIAS:
        /* Local type alias: register in bm->aliases */
        if (n->data.alias.name && n->data.alias.target_type) {
            AliasEntry *ae = arena_alloc(ctx->arena, sizeof(*ae));
            ae->name = arena_strdup(ctx->arena, n->data.alias.name);
            ae->target = n->data.alias.target_type;
            ae->next = ctx->bm->aliases;
            ctx->bm->aliases = ae;
        }
        break;
    case NODE_STABLE:
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "legacy `stable` guard has been removed; use static `unique struct` / `view` / `with (mut ...)`");
        break;
    case NODE_FILTER:
    case NODE_PRESS:
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "legacy `filter`/`press` error syntax has been removed; use `result<T, E>` with `match` and `errdefer`");
        break;
    case NODE_SELECT:
    case NODE_SEND:
    case NODE_RECV:
    case NODE_BREW:
    case NODE_SIP:
    case NODE_DRIP:
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "legacy coroutine/channel syntax (`drip`/`brew`/`sip`/`select`/`<-`) has been removed; use `thread_send` and OS-thread concurrency");
        break;
    case NODE_SET_LITERAL:
    case NODE_SET_POUR:
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "legacy `set`/`pour` syntax has been removed; use `vec(T)`");
        break;
    default:
        if (n->type == NODE_CALL && n->data.call.is_ghost) {
            int sg = ctx->mod->emitting_ghost;
            ctx->mod->emitting_ghost = 1;
            lower_expr(ctx, n);
            ctx->mod->emitting_ghost = sg;
        } else {
            lower_expr(ctx, n);
        }
        break;
    }
}

static MirAccessMode param_access_mode(MirModule *m, const ASTNode *arg, const MirType *pt) {
    if (arg->data.var_decl.access_mode == 2) return MIR_MODE_MUT;
    if (arg->data.var_decl.access_mode == 3) return MIR_MODE_TAKE;
    if (arg->data.var_decl.access_mode == 4) return MIR_MODE_OUT;
    if (arg->data_type && arg->data_type->borrowed) return MIR_MODE_MUT;
    if (mir_type_contains_owner(m, pt) || mir_type_is_unique(m, pt)) return MIR_MODE_READ;
    if (mir_type_is_view(m, pt)) return (pt->access == MIR_ORIGIN_MUT) ? MIR_MODE_MUT : MIR_MODE_READ;
    return MIR_MODE_COPY;
}

static int eval_const_global(BuildMod *bm, const ASTNode *expr, int *kind_out,
                             int64_t *i_out, double *f_out, const char **s_out, size_t *slen_out) {
    if (!expr) return 0;
    if (expr->type == NODE_LITERAL) {
        if (expr->data_type &&
            (expr->data_type->kind == TYPE_F16 || expr->data_type->kind == TYPE_BF16 ||
             expr->data_type->kind == TYPE_F32 || expr->data_type->kind == TYPE_F64)) {
            *kind_out = 2; *f_out = expr->data.literal.f_val; return 1;
        }
        *kind_out = 1; *i_out = (int64_t)expr->data.literal.i64_val; return 1;
    }
    if (expr->type == NODE_STRING_LIT) {
        size_t slen = expr->data.str_lit.len;
        char *cp = arena_alloc(bm->arena, slen + 1);
        if (slen && expr->data.str_lit.s_val) memcpy(cp, expr->data.str_lit.s_val, slen);
        cp[slen] = '\0';
        *kind_out = 3; *s_out = cp; *slen_out = slen; return 1;
    }
    if (expr->type == NODE_VAR_REF && expr->data.var_ref.name) {
        const MirGlobal *g = mir_find_global(bm->mod, expr->data.var_ref.name);
        if (g && g->is_const && g->init_kind != 0) {
            *kind_out = g->init_kind; *i_out = g->init_int; *f_out = g->init_float;
            *s_out = g->init_str; *slen_out = g->init_str_len; return 1;
        }
        return 0;
    }
    if (expr->type == NODE_BINARY_OP) {
        int lk = 0, rk = 0;
        int64_t li = 0, ri = 0;
        double lf = 0.0, rf = 0.0;
        const char *ls = NULL, *rs = NULL;
        size_t lsl = 0, rsl = 0;
        if (!eval_const_global(bm, expr->data.bin_op.left, &lk, &li, &lf, &ls, &lsl))
            return 0;
        int op = expr->data.bin_op.op;
        if (lk == 1 && ((op == TOK_ANDAND && !li) || (op == TOK_OROR && li))) {
            *kind_out = 1;
            *i_out = li != 0;
            return 1;
        }
        if (!eval_const_global(bm, expr->data.bin_op.right, &rk, &ri, &rf, &rs, &rsl))
            return 0;
        if (lk == 1 && rk == 1) {
            *kind_out = 1;
            switch (expr->data.bin_op.op) {
            case TOK_PLUS:    if (!__builtin_add_overflow(li, ri, i_out)) return 1; break;
            case TOK_MINUS:   if (!__builtin_sub_overflow(li, ri, i_out)) return 1; break;
            case TOK_STAR:    if (!__builtin_mul_overflow(li, ri, i_out)) return 1; break;
            case TOK_SLASH:
                if (ri == 0 || (li == INT64_MIN && ri == -1)) break;
                *i_out = li / ri; return 1;
            case TOK_PERCENT:
                if (ri == 0 || (li == INT64_MIN && ri == -1)) break;
                *i_out = li % ri; return 1;
            case TOK_AMP:     *i_out = li & ri; return 1;
            case TOK_PIPE:    *i_out = li | ri; return 1;
            case TOK_CARET:   *i_out = li ^ ri; return 1;
            case TOK_ANDAND:  *i_out = li && ri; return 1;
            case TOK_OROR:    *i_out = li || ri; return 1;
            case TOK_SHL:     if (ri < 0 || ri >= 64) return 0; *i_out = (int64_t)((uint64_t)li << (uint64_t)ri); return 1;
            case TOK_SHR:     if (ri < 0 || ri >= 64) return 0; *i_out = li >> ri; return 1;
            default: return 0;
            }
            mir_record_build_error(bm->mod, MIR_ERR_STRUCTURAL, resolve_src_line(expr->line), "<global>",
                                   "integer expression is not a valid constant");
            return 0;
        }
        if ((lk == 1 || lk == 2) && (rk == 1 || rk == 2)) {
            double a = (lk == 2) ? lf : (double)li;
            double b = (rk == 2) ? rf : (double)ri;
            *kind_out = 2;
            switch (expr->data.bin_op.op) {
            case TOK_PLUS:  *f_out = a + b; return 1;
            case TOK_MINUS: *f_out = a - b; return 1;
            case TOK_STAR:  *f_out = a * b; return 1;
            case TOK_SLASH: *f_out = a / b; return 1;
            default: return 0;
            }
        }
    }
    if (expr->type == NODE_CAST && expr->data.cast.val) {
        int sk = 0; int64_t si = 0; double sf = 0.0; const char *ss = NULL; size_t ssl = 0;
        if (!eval_const_global(bm, expr->data.cast.val, &sk, &si, &sf, &ss, &ssl)) return 0;
        MirType *dt = lower_type_bm(bm, expr->data_type, 0, "<global>");
        if (is_float_type(dt)) { *kind_out = 2; *f_out = (sk == 2) ? sf : (double)si; return 1; }
        if (dt->kind == MIR_TY_BOOL) {
            *kind_out = 1; *i_out = sk == 2 ? sf != 0.0 : si != 0; return 1;
        }
        /* Retain the checked conversion in MIR when folding cannot preserve
         * the operand's type or represent the result without overflow. */
        if (is_int_type(dt)) return 0;
    }
    return 0;
}

static int register_global(BuildMod *bm, ASTNode *n) {
    MirModule *m = bm->mod;
    Arena *arena = bm->arena;
    if ((n->type != NODE_VAR_DECL && n->type != NODE_CONST_DECL) || !n->data.var_decl.name) return 0;
    if (mir_find_global(m, n->data.var_decl.name)) {
        char msg[192];
        snprintf(msg, sizeof(msg), "duplicate global variable '%s' in MIR module",
                 n->data.var_decl.name);
        mir_record_build_error(m, MIR_ERR_STRUCTURAL,
                               resolve_src_line(n->line),
                               n->data.var_decl.name, msg);
        return 0;
    }
    MirGlobal *g = arena_alloc(arena, sizeof(*g));
    memset(g, 0, sizeof(*g));
    g->name = arena_strdup(arena, n->data.var_decl.name);
    g->type = lower_type_bm(bm, n->data_type, resolve_src_line(n->line), g->name);
    g->line = resolve_src_line(n->line);
    g->is_const = (n->type == NODE_CONST_DECL) || n->data.var_decl.is_const;
    g->is_pub = n->is_pub;
    int folded = 0;
    if (n->data.var_decl.init) {
        folded = eval_const_global(bm, n->data.var_decl.init,
                                   &g->init_kind, &g->init_int, &g->init_float,
                                   &g->init_str, &g->init_str_len);
        ASTNode *init = n->data.var_decl.init;
        if (folded && g->init_kind == 1 && is_int_type(g->type)) {
            MirType *source = init->data_type ? lower_type_bm(bm, init->data_type, g->line, g->name)
                                              : g->type;
            if (is_int_type(source) && !integer_fits(g->type, literal_integer_value(source, g->init_int)))
                mir_record_build_error(m, MIR_ERR_STRUCTURAL, g->line, g->name,
                                       "constant numeric conversion out of range");
        }
    }
    if (!folded) g->init_kind = 0;
    g->next = m->globals;
    m->globals = g;
    m->global_count++;
    return n->data.var_decl.init && !folded;
}

static int func_sig_matches(const MirFunc *a, const MirType *const *p_types, uint32_t p_cnt) {
    if (a->param_count != p_cnt) return 0;
    for (uint32_t i = 0; i < p_cnt; ++i)
        if (!mir_types_equal(a->params[i].type, p_types[i])) return 0;
    return 1;
}

static OverloadEntry *register_function_signature(BuildMod *bm, ASTNode *node) {
    MirModule *m = bm->mod;
    Arena *arena = bm->arena;
    uint32_t ln = resolve_src_line(node->line);
    const char *fname = node->data.func.name;
    if (node->data.func.is_drip) {
        mir_record_build_error(m, MIR_ERR_STRUCTURAL, ln, fname,
                               "legacy `drip` coroutine functions have been removed; use structured functions or OS-thread concurrency");
        return NULL;
    }
    if (fname && (!strcmp(fname, "Err") || !strcmp(fname, "Fault") || !strcmp(fname, "fault"))) {
        char msg[192];
        snprintf(msg, sizeof(msg),
                 "cannot define user function '%s': reserved built-in fault/error constructor", fname);
        mir_record_build_error(m, MIR_ERR_HYGIENE, ln, fname, msg);
        return NULL;
    }
    if (fname && ((!strncmp(fname, "__wky_", 6) && strncmp(fname, "__wky_runtime_", 14) != 0) ||
                  !strcmp(fname, "wky_main") || !strcmp(fname, "wky_globals_init") ||
                  !strcmp(fname, "wky_trap"))) {
        char msg[192];
        snprintf(msg, sizeof(msg), "cannot define '%s': reserved compiler/runtime symbol name", fname);
        mir_record_build_error(m, MIR_ERR_STRUCTURAL, ln, fname, msg);
        return NULL;
    }
    /* Compute parameter types up front so we can distinguish legitimate overloads
     * from illegal duplicate definitions! */
    uint32_t pcnt = 0;
    for (ASTNode *a = node->data.func.args; a; a = a->next) pcnt++;
    MirType **ptypes = pcnt ? arena_alloc(arena, sizeof(*ptypes) * pcnt) : NULL;
    {
        uint32_t pi = 0;
        for (ASTNode *a = node->data.func.args; a; a = a->next, ++pi)
            ptypes[pi] = lower_type_bm(bm, a->data_type, resolve_src_line(a->line), fname);
    }

    MirType *ret_type = lower_type_bm(bm, node->data.func.ret_type, ln, fname);
    if (!strcmp(fname, "main")) {
        int valid_args = pcnt == 0;
        if (pcnt == 2 && ptypes[0]->kind == MIR_TY_I32 &&
            ptypes[1]->kind == MIR_TY_RAW_PTR && ptypes[1]->inner) {
            const MirType *item = ptypes[1]->inner;
            valid_args = is_byte_slice_type(item) ||
                (item->kind == MIR_TY_RAW_PTR && item->inner &&
                 (item->inner->kind == MIR_TY_CHAR || item->inner->kind == MIR_TY_I8 ||
                  item->inner->kind == MIR_TY_U8));
        }
        if (!valid_args || (!is_int_type(ret_type) && ret_type->kind != MIR_TY_VOID)) {
            mir_record_build_error(m, MIR_ERR_STRUCTURAL, ln, fname,
                                   "main must take no arguments or (i32 argc, char** argv) or (i32 argc, str* argv) and return an integer or void");
            return NULL;
        }
    }

    const char *mir_name = fname;
    int existing_count = 0;
    for (const OverloadEntry *e = bm->overloads; e; e = e->next) {
        if (strcmp(e->source_name, fname)) continue;
        existing_count++;
        if (e->fn->assurance.is_boundary || node->data.func.is_boundary ||
            e->fn->is_c_abi || node->data.func.is_c_abi ||
            !strcmp(fname, "main") ||
            func_sig_matches(e->fn, (const MirType *const *)ptypes, pcnt)) {
            char msg[192];
            snprintf(msg, sizeof(msg),
                     "duplicate function definition '%s' in MIR module (redefinition/symbol collision forbidden)",
                     fname);
            mir_record_build_error(m, MIR_ERR_STRUCTURAL, ln, fname, msg);
            return NULL;
        }
    }
    if (existing_count > 0 || mir_find_func(m, fname)) {
        char mbuf[256];
        snprintf(mbuf, sizeof(mbuf), "%s__ov%u", fname, ++bm->overload_seq);
        mir_name = arena_strdup(arena, mbuf);
    }

    MirFunc *fn = mir_add_func(m, mir_name, ret_type, ln);
    fn->file = resolve_src_file(arena, node->line, m->source_file);
    fn->col = node->column > 0 ? (uint32_t)node->column : 1u;
    fn->is_pub = node->is_pub;
    fn->is_c_abi = node->data.func.is_c_abi;
    fn->is_test = node->data.func.is_test;
    fn->is_ignored = node->data.func.is_ignored;
    fn->fp_permissions = node->data.func.fp_permissions;
    fn->is_unsafe = node->data.func.is_unsafe;
    fn->is_pure = node->data.func.is_pure;
    fn->is_nocapture = node->data.func.is_nocapture;
    fn->has_receiver = node->data.func.has_receiver;
    fn->is_noalloc = node->data.func.is_noalloc;
    fn->assurance.is_pure = node->data.func.is_pure;
    fn->assurance.is_partial = node->data.func.is_partial;
    fn->assurance.has_unsafe = node->data.func.is_unsafe;
    fn->assurance.is_draft = node->data.func.is_draft;
    fn->assurance.experiment_expires = node->data.func.experiment_expires
        ? arena_strdup(arena, node->data.func.experiment_expires) : NULL;
    fn->requires_expr = node->data.func.requires_expr
        ? arena_strdup(arena, node->data.func.requires_expr) : NULL;
    fn->ensures_expr = node->data.func.ensures_expr
        ? arena_strdup(arena, node->data.func.ensures_expr) : NULL;
    fn->ensures_ok_expr = node->data.func.ensures_ok_expr
        ? arena_strdup(arena, node->data.func.ensures_ok_expr) : NULL;
    fn->ensures_err_expr = node->data.func.ensures_err_expr
        ? arena_strdup(arena, node->data.func.ensures_err_expr) : NULL;
    fn->inv_expr = node->data.func.inv_expr
        ? arena_strdup(arena, node->data.func.inv_expr) : NULL;
    fn->decreases_expr = node->data.func.decreases_expr
        ? arena_strdup(arena, node->data.func.decreases_expr) : NULL;
    fn->unique_mod_expr = node->data.func.unique_mod_expr
        ? arena_strdup(arena, node->data.func.unique_mod_expr) : NULL;
    fn->assurance.is_secret = node->data.func.is_secret;
    fn->assurance.is_lemma = node->data.func.is_lemma;
    fn->assurance.is_spec_fn = node->data.func.is_spec_fn;
    fn->assurance.is_proof_fn = node->data.func.is_proof_fn;
    fn->assurance.is_contract_v2 = node->data.func.is_contract_v2;
    if (node->data.func.ret_type && node->data.func.ret_type->refinement_name)
        fn->ret_refinement = arena_strdup(arena, node->data.func.ret_type->refinement_name);
    fn->assurance.fuel = node->data.func.fuel;
    if (fn->assurance.is_spec_fn || fn->assurance.is_proof_fn) {
        fn->is_pure = 1;
        fn->assurance.is_pure = 1;
        fn->assurance.is_total = 1;
        fn->assurance.is_noalloc = 1;
        if (fn->assurance.is_spec_fn && fn->assurance.fuel == 0) fn->assurance.fuel = 1;
    }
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
    uint32_t pi = 0;
    for (ASTNode *arg = node->data.func.args; arg; arg = arg->next, ++pi) {
        MirType *pt = ptypes[pi];
        MirAccessMode mode = param_access_mode(m, arg, pt);
        m->cur_build_col = arg->column > 0 ? (uint32_t)arg->column : 1u;
        uint32_t plid = mir_add_local(m, fn, arg->data.var_decl.name, pt, 1, mode, (int)resolve_src_line(arg->line));
        if (arg->data_type && arg->data_type->refinement_name) {
            const char *rn = arena_strdup(arena, arg->data_type->refinement_name);
            fn->locals[plid].refinement_name = rn;
            if (fn->param_count > 0)
                fn->params[fn->param_count - 1u].refinement_name = rn;
        }
    }
    m->cur_build_col = 0;
    if (node->data.func.has_explicit_from) {
        uint32_t cnt = node->data.func.from_dep_count > 0 ? (uint32_t)node->data.func.from_dep_count : 0;
        MirFromDep *deps = cnt ? arena_alloc(arena, sizeof(*deps) * cnt) : NULL;
        for (uint32_t i = 0; i < cnt; ++i)
            deps[i].param_index = (uint32_t)node->data.func.from_deps[i].param_index;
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
    OverloadEntry *oe = arena_alloc(arena, sizeof(*oe));
    oe->source_name = arena_strdup(arena, fname);
    oe->mir_name = fn->name;
    oe->fn = fn;
    oe->decl = node;
    oe->next = bm->overloads;
    bm->overloads = oe;
    return oe;
}

static int build_block_reachable(BuildCtx *ctx, uint32_t target) {
    uint32_t count = ctx->fn->block_count;
    unsigned char *seen = arena_alloc(ctx->arena, count);
    uint32_t *queue = arena_alloc(ctx->arena, count * sizeof(*queue));
    memset(seen, 0, count);
    uint32_t head = 0, tail = 0;
    queue[tail++] = 0;
    seen[0] = 1;
    while (head < tail) {
        uint32_t block = queue[head++];
        if (block == target) return 1;
        const MirTerm *term = &ctx->fn->blocks[block].term;
        uint32_t successors[2] = { term->target, term->else_target };
        uint32_t n = term->kind == MIR_TERM_COND_BR ? 2 : term->kind == MIR_TERM_BR ? 1 : 0;
        for (uint32_t i = 0; i < n; ++i) {
            uint32_t next = successors[i];
            if (next >= count || seen[next]) continue;
            seen[next] = 1;
            queue[tail++] = next;
        }
    }
    return 0;
}

static void lower_function_body(BuildMod *bm, OverloadEntry *oe, MirDiagList *diags) {
    MirFunc *fn = oe->fn;
    ASTNode *node = oe->decl;
    if (!fn || fn->block_count > 0 || !node || !node->data.func.body) return;
    const char *prev_file = bm->mod->cur_build_file;
    bm->mod->cur_build_file = fn->file ? fn->file : bm->mod->source_file;
    BuildCtx ctx = { .arena = bm->arena, .bm = bm, .mod = bm->mod, .fn = fn, .diags = diags,
                     .module_name = node->module_name };
    for (uint32_t i = 0; i < fn->param_count; ++i)
        bind_local(&ctx, fn->params[i].name, fn->params[i].local_id);
    ctx.cur_bb = mir_add_block(bm->mod, fn, "entry");
    lower_stmt(&ctx, node->data.func.body);
    if (fn->blocks[ctx.cur_bb].term.kind == MIR_TERM_NONE) {
        emit_defers_down_to(&ctx, 0);
        if (fn->blocks[ctx.cur_bb].term.kind == MIR_TERM_NONE) {
            MirTermKind kind = MIR_TERM_RET;
            if (fn->ret_type->kind == MIR_TY_RESULT || fn->ret_type->kind == MIR_TY_OPTION) {
                if (build_block_reachable(&ctx, ctx.cur_bb))
                    mir_record_build_error(bm->mod, MIR_ERR_STRUCTURAL, fn->line, fn->name,
                                           "fallible function may reach its end without a return value");
                kind = MIR_TERM_UNREACHABLE;
            }
            fn->blocks[ctx.cur_bb].term = (MirTerm){ .kind = kind, .line = fn->line };
        }
    }
    bm->mod->cur_build_file = prev_file;
}

MirModule *mir_build_from_ast(Arena *arena, const char *module_name,
                              ASTNode *root, MirDiagList *diags) {
    MirModule *m = mir_module_new(arena, module_name);
    m->source_file = module_name ? arena_strdup(arena, module_name) : NULL;
    m->bounds_check_mode = 2; /* safe by default */
    if (!root) return m;

    BuildMod bm;
    memset(&bm, 0, sizeof(bm));
    bm.arena = arena;
    bm.mod = m;

    /* Pass 0: register type aliases (`alias Foo = Bar;`) */
    for (ASTNode *n = root->next; n; n = n->next) {
        if (n->type == NODE_ALIAS && n->data.alias.name && n->data.alias.target_type) {
            AliasEntry *ae = arena_alloc(arena, sizeof(*ae));
            ae->name = arena_strdup(arena, n->data.alias.name);
            ae->target = n->data.alias.target_type;
            ae->next = bm.aliases;
            bm.aliases = ae;
        }
    }

    /* Pass 1a: register enums (`enum Name { ... }`) */
    for (ASTNode *n = root->next; n; n = n->next) {
        if (n->type != NODE_ENUM_DECL || !n->data.enum_decl.name) continue;
        uint32_t vc = 0;
        for (EnumVariant *ev = n->data.enum_decl.variants; ev; ev = ev->next) vc++;
        MirEnumVariant *vars = vc ? arena_alloc(arena, sizeof(*vars) * vc) : NULL;
        uint32_t vi = 0;
        for (EnumVariant *ev = n->data.enum_decl.variants; ev; ev = ev->next, ++vi) {
            memset(&vars[vi], 0, sizeof(vars[vi]));
            vars[vi].name = ev->name;
            vars[vi].tag = ev->tag;
            vars[vi].payload_count = ev->payload_count > 0 ? (uint32_t)ev->payload_count : 0;
            for (uint32_t pi = 0; pi < vars[vi].payload_count && pi < 16; ++pi)
                vars[vi].payload_types[pi] = lower_type_bm(&bm, ev->payload_types[pi], resolve_src_line(n->line), n->data.enum_decl.name);
        }
        mir_add_enum(m, n->data.enum_decl.name, vars, vc, n->is_pub, resolve_src_line(n->line));
    }

    /* Pass 1b: register refinement aliases (`type Price = u64 where it > 0;`). */
    for (ASTNode *n = root->next; n; n = n->next) {
        if (n->type == NODE_ALIAS && n->data.alias.refinement_expr && n->data_type) {
            MirType *bt = lower_type_bm(&bm, n->data_type, resolve_src_line(n->line), n->data.alias.name);
            mir_add_refinement(m, n->data.alias.name, bt, n->data.alias.refinement_expr,
                               resolve_src_line(n->line));
        }
    }

    /* Pass 1c: register structs (`view struct`, `unique struct`, `@c_layout`, `@packed`, `@c_union`, `@inv`). */
    for (ASTNode *n = root->next; n; n = n->next) {
        if (n->type != NODE_STRUCT_DECL) continue;
        if (n->data.struct_decl.type_param_count > 0) continue; /* skip unspecialized generic templates */
        if (mir_find_struct(m, n->data.struct_decl.name)) {
            char msg[192];
            snprintf(msg, sizeof(msg), "duplicate struct declaration '%s' in MIR module",
                     n->data.struct_decl.name);
            mir_record_build_error(m, MIR_ERR_STRUCTURAL,
                                   resolve_src_line(n->line),
                                   n->data.struct_decl.name, msg);
            continue;
        }
        StructAstEntry *se = arena_alloc(arena, sizeof(*se));
        se->name = arena_strdup(arena, n->data.struct_decl.name);
        se->decl = n;
        se->next = bm.struct_asts;
        bm.struct_asts = se;

        uint32_t fc = 0;
        for (ASTNode *f = n->data.struct_decl.fields; f; f = f->next) fc++;
        MirField *fields = fc ? arena_alloc(arena, sizeof(*fields) * fc) : NULL;
        uint32_t i = 0;
        for (ASTNode *f = n->data.struct_decl.fields; f; f = f->next, ++i) {
            fields[i].name = f->data.var_decl.name;
            fields[i].type = lower_type_bm(&bm, f->data_type, resolve_src_line(f->line), n->data.struct_decl.name);
            fields[i].is_pub = f->is_pub;
            fields[i].line = resolve_src_line(f->line);
        }
        MirStruct *s = mir_add_struct(m, n->data.struct_decl.name,
                                      n->data.struct_decl.is_view,
                                      n->data.struct_decl.is_unique,
                                      fields, fc);
        s->is_opaque = n->data.struct_decl.is_opaque;
        s->is_c_layout = n->data.struct_decl.is_c_layout;
        s->is_packed = n->data.struct_decl.is_packed;
        s->is_c_union = n->data.struct_decl.is_c_union;
        s->is_pub = n->is_pub;
        s->line = resolve_src_line(n->line);
        s->align_bytes = (uint32_t)n->data.struct_decl.align_bytes;
        s->inv_expr = n->data.struct_decl.inv_expr
            ? arena_strdup(arena, n->data.struct_decl.inv_expr) : NULL;
    }
    for (ASTNode *n = root->next; n; n = n->next) {
        if (n->type != NODE_IMPL_BLOCK || n->data.impl.type_param_count) continue;
        MirStruct *s = mir_find_struct(m, n->data.impl.struct_name);
        if (!s) continue;
        for (ASTNode *method = n->data.impl.methods; method; method = method->next)
            if (method->type == NODE_FUNC_DECL && method->data.func.is_destructor) s->is_unique = 1;
    }
    mir_compute_struct_flags(m);

    /* Pass 1c: register module globals and concrete associated constants. */
    ASTNode **runtime_init_globals = NULL;
    uint32_t runtime_init_cnt = 0, runtime_init_cap = 0;
    for (ASTNode *top = root->next; top; top = top->next) {
        int impl = top->type == NODE_IMPL_BLOCK;
        if (impl && top->data.impl.type_param_count) continue;
        for (ASTNode *n = impl ? top->data.impl.methods : top; n; n = impl ? n->next : NULL) {
            if ((n->type == NODE_VAR_DECL || n->type == NODE_CONST_DECL) && n->data.var_decl.is_orbit) {
                LocalBind *binding = arena_alloc(arena, sizeof(*binding));
                binding->name = n->data.var_decl.name;
                binding->local_id = MIR_NO_LOCAL;
                binding->orbit = n;
                binding->next = bm.global_orbits;
                bm.global_orbits = binding;
                continue;
            }
            if (!register_global(&bm, n)) continue;
            if (runtime_init_cnt == runtime_init_cap) {
                uint32_t nc = runtime_init_cap ? runtime_init_cap * 2 : 8;
                ASTNode **grown = arena_alloc(arena, sizeof(*grown) * nc);
                if (runtime_init_cnt) memcpy(grown, runtime_init_globals, sizeof(*grown) * runtime_init_cnt);
                runtime_init_globals = grown;
                runtime_init_cap = nc;
            }
            runtime_init_globals[runtime_init_cnt++] = n;
        }
    }

    /* Pass 2: pre-register all extern and user function signatures (preserving overload order). */
    OverloadEntry **bodies = NULL;
    uint32_t body_count = 0, body_cap = 0;
    for (ASTNode *n = root->next; n; n = n->next) {
        if (n->type == NODE_EXTERN_FN) {
            MirFunc *fn = mir_add_func(m, n->data.extern_fn.name,
                                       lower_type_bm(&bm, n->data.extern_fn.ret_type, resolve_src_line(n->line), n->data.extern_fn.name),
                                       resolve_src_line(n->line));
            fn->is_extern = 1;
            fn->is_variadic = n->data.extern_fn.is_variadic;
            fn->is_c_abi = n->data.extern_fn.is_c_abi;
            fn->is_pub = n->is_pub;
            fn->assurance.is_no_abort = n->data.extern_fn.is_no_abort;
            fn->assurance.is_total = n->data.extern_fn.is_total;
            fn->assurance.is_noalloc = n->data.extern_fn.is_noalloc;
            fn->assurance.is_fallible_alloc = n->data.extern_fn.is_fallible_alloc;
            fn->assurance.max_depth = n->data.extern_fn.max_depth;
            if (n->data.extern_fn.requires_expr)
                fn->requires_expr = arena_strdup(arena, n->data.extern_fn.requires_expr);
            if (n->data.extern_fn.ensures_expr)
                fn->ensures_expr = arena_strdup(arena, n->data.extern_fn.ensures_expr);
            if (n->data.extern_fn.ensures_ok_expr)
                fn->ensures_ok_expr = arena_strdup(arena, n->data.extern_fn.ensures_ok_expr);
            if (n->data.extern_fn.ensures_err_expr)
                fn->ensures_err_expr = arena_strdup(arena, n->data.extern_fn.ensures_err_expr);
            fn->assurance.has_unverified_ffi = 1;
            fn->assurance.effect_mask |= WKY_EFF_FFI;
            for (ASTNode *arg = n->data.extern_fn.args; arg; arg = arg->next) {
                MirType *pt = lower_type_bm(&bm, arg->data_type, resolve_src_line(arg->line), fn->name);
                MirAccessMode mode = param_access_mode(m, arg, pt);
                mir_add_local(m, fn, arg->data.var_decl.name, pt, 1, mode, (int)resolve_src_line(arg->line));
            }
            OverloadEntry *oe = arena_alloc(arena, sizeof(*oe));
            oe->source_name = fn->name;
            oe->mir_name = fn->name;
            oe->fn = fn;
            oe->decl = n;
            oe->next = bm.overloads;
            bm.overloads = oe;
        } else if (n->type == NODE_FUNC_DECL && !n->data.func.type_param_count && n->data.func.body) {
            OverloadEntry *oe = register_function_signature(&bm, n);
            if (oe) {
                if (body_count == body_cap) {
                    uint32_t nc = body_cap ? body_cap * 2 : 32;
                    OverloadEntry **grown = arena_alloc(arena, sizeof(*grown) * nc);
                    if (body_count) memcpy(grown, bodies, sizeof(*grown) * body_count);
                    bodies = grown; body_cap = nc;
                }
                bodies[body_count++] = oe;
            }
        } else if (n->type == NODE_IMPL_BLOCK && !n->data.impl.type_param_count) {
            /* The frontend checks conformance and specializes generic impls.
             * Their concrete methods use the same direct-call lowering as inherent methods. */
            for (ASTNode *meth = n->data.impl.methods; meth; meth = meth->next) {
                if (meth->type == NODE_FUNC_DECL && meth->data.func.body) {
                    if (meth->data.func.is_constructor) {
                        MirType *ret = lower_type_bm(&bm, meth->data.func.ret_type,
                            resolve_src_line(meth->line), meth->data.func.name);
                        if (ret->kind != MIR_TY_STRUCT || !ret->name ||
                            strcmp(ret->name, n->data.impl.struct_name)) {
                            mir_record_build_error(m, MIR_ERR_STRUCTURAL, resolve_src_line(meth->line),
                                meth->data.func.name, "constructor must return its enclosing struct");
                            continue;
                        }
                    }
                    OverloadEntry *oe = register_function_signature(&bm, meth);
                    if (oe) {
                        if (meth->data.func.is_destructor) {
                            MirStruct *s = mir_find_struct(m, n->data.impl.struct_name);
                            if (!s || s->destructor) {
                                mir_record_build_error(m, MIR_ERR_STRUCTURAL, resolve_src_line(meth->line),
                                    meth->data.func.name, "a struct must have at most one destructor");
                            } else {
                                s->destructor = oe->fn;
                                s->is_unique = 1;
                            }
                        }
                        if (body_count == body_cap) {
                            uint32_t nc = body_cap ? body_cap * 2 : 32;
                            OverloadEntry **grown = arena_alloc(arena, sizeof(*grown) * nc);
                            if (body_count) memcpy(grown, bodies, sizeof(*grown) * body_count);
                            bodies = grown; body_cap = nc;
                        }
                        bodies[body_count++] = oe;
                    }
                }
            }
        }
    }

    /* Pass 3: lower concrete function and impl-method bodies. */
    for (uint32_t i = 0; i < body_count; ++i) {
        lower_function_body(&bm, bodies[i], diags);
    }

    /* Pass 4: synthesize __wky_globals_init() if any mutable globals have non-constant initializers. */
    if (runtime_init_cnt > 0 || bm.global_orbits) {
        MirFunc *ginit = mir_add_func(m, "__wky_globals_init", mir_type_prim(m, MIR_TY_VOID), 0);
        BuildCtx gctx = { .arena = arena, .bm = &bm, .mod = m, .fn = ginit, .diags = diags, .in_unsafe = 1 };
        gctx.cur_bb = mir_add_block(m, ginit, "entry");
        for (LocalBind *binding = bm.global_orbits; binding; binding = binding->next)
            check_orbit_declaration(&gctx, binding, resolve_src_line(binding->orbit->line));
        for (uint32_t i = 0; i < runtime_init_cnt; ++i) {
            ASTNode *gn = runtime_init_globals[i];
            gctx.module_name = gn->module_name;
            uint32_t gln = resolve_src_line(gn->line);
            uint32_t gid = lookup_or_bind_global(&gctx, gn->data.var_decl.name, gln);
            if (gid == MIR_NO_LOCAL) continue;
            MirType *gty = ginit->locals[gid].type;
            uint32_t val = lower_expr_as(&gctx, gn->data.var_decl.init, gty);
            if (val != MIR_NO_LOCAL) {
                mir_emit(m, ginit, gctx.cur_bb, (MirInst){
                    .op = MIR_OP_GLOBAL_STORE, .line = gln, .dst_local = MIR_NO_LOCAL,
                    .has_dst_path = 1, .dst_path = mir_path_local(gid),
                    .has_src_path = 1, .src_path = mir_path_local(val),
                    .has_dst_overwrite = 1
                });
            }
        }
        if (ginit->blocks[gctx.cur_bb].term.kind == MIR_TERM_NONE)
            ginit->blocks[gctx.cur_bb].term = (MirTerm){ .kind = MIR_TERM_RET, .line = 0 };
    }
    return m;
}
