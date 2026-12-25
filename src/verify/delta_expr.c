#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#include "still/delta_expr.h"
#include <ctype.h>
#include <errno.h>
#include <spawn.h>
#include <stdarg.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

extern char **environ;

int dx_sort_from_mir_type(const MirType *ty, int force_math_int, DxSort *out) {
    if (!ty) return 0;
    if (ty->kind == MIR_TY_BOOL) {
        *out = (DxSort){ .kind = DX_SORT_BOOL };
        return 1;
    }
    if (ty->kind == MIR_TY_MATH_INT) {
        *out = (DxSort){ .kind = DX_SORT_INT };
        return 1;
    }
    uint32_t width = 0;
    int is_signed = 0;
    switch (ty->kind) {
    case MIR_TY_I8:   width = 8;  is_signed = 1; break;
    case MIR_TY_I16:  width = 16; is_signed = 1; break;
    case MIR_TY_I32:  width = 32; is_signed = 1; break;
    case MIR_TY_I64:  width = 64; is_signed = 1; break;
    case MIR_TY_U8:   width = 8;  is_signed = 0; break;
    case MIR_TY_U16:  width = 16; is_signed = 0; break;
    case MIR_TY_U32:  width = 32; is_signed = 0; break;
    case MIR_TY_U64:  width = 64; is_signed = 0; break;
    case MIR_TY_CHAR: width = 8; is_signed = 0; break;
    case MIR_TY_F16:
    case MIR_TY_BF16:
        if (force_math_int) return 0;
        *out = (DxSort){ .kind = DX_SORT_FLOAT, .width = 16, .is_signed = 1 };
        return 1;
    case MIR_TY_F32:
        if (force_math_int) return 0;
        *out = (DxSort){ .kind = DX_SORT_FLOAT, .width = 32, .is_signed = 1 };
        return 1;
    case MIR_TY_F64:
        if (force_math_int) return 0;
        *out = (DxSort){ .kind = DX_SORT_FLOAT, .width = 64, .is_signed = 1 };
        return 1;
    default:
        /* Struct/opaque/slice/ref values may be used through field projections (x.len). */
        if (ty->kind == MIR_TY_STRUCT || ty->kind == MIR_TY_VIEW_REF ||
            ty->kind == MIR_TY_VIEW_SLICE || ty->kind == MIR_TY_VEC ||
            ty->kind == MIR_TY_OWNER || ty->kind == MIR_TY_ARRAY) {
            *out = force_math_int
                       ? (DxSort){ .kind = DX_SORT_INT }
                       : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
            return 1;
        }
        return 0;
    }
    if (force_math_int) {
        *out = (DxSort){ .kind = DX_SORT_INT };
        return 1;
    }
    *out = (DxSort){ .kind = DX_SORT_BV, .width = width, .is_signed = is_signed };
    return 1;
}

int dx_sorts_equal(DxSort a, DxSort b) {
    return a.kind == b.kind && a.width == b.width && a.is_signed == b.is_signed;
}

void dx_emit_sort(FILE *f, DxSort s) {
    if (s.kind == DX_SORT_BOOL) {
        fputs("Bool", f);
    } else if (s.kind == DX_SORT_INT) {
        fputs("Int", f);
    } else {
        fprintf(f, "(_ BitVec %u)", s.width ? s.width : 64u);
    }
}

typedef struct {
    Arena *arena;
    const MirModule *mod;
    const char *p;
    uint32_t nodes;
    const DxVar *vars;
    uint32_t var_count;
    int force_math_int;
    int contract_v2_ensures;
    const char *active_specs[16];
    uint32_t spec_depth;
    int in_spec_body;
    char err[256];
    int failed;
} DxParser;

static void dx_fail(DxParser *dp, const char *msg) {
    if (!dp->failed) {
        dp->failed = 1;
        snprintf(dp->err, sizeof(dp->err), "%s", msg);
    }
}

static void dx_skip_ws(DxParser *dp) {
    while (*dp->p && isspace((unsigned char)*dp->p)) dp->p++;
}

static int dx_match(DxParser *dp, const char *tok) {
    dx_skip_ws(dp);
    size_t n = strlen(tok);
    if (!strncmp(dp->p, tok, n)) {
        if (n == 1 && (tok[0] == '&' || tok[0] == '|' || tok[0] == '<' ||
                       tok[0] == '>' || tok[0] == '=' || tok[0] == '!')) {
            char nx = dp->p[1];
            if ((tok[0] == '&' && nx == '&') || (tok[0] == '|' && nx == '|') ||
                (tok[0] == '<' && (nx == '=' || nx == '<')) ||
                (tok[0] == '>' && (nx == '=' || nx == '>')) ||
                ((tok[0] == '=' || tok[0] == '!') && nx == '='))
                return 0;
        }
        dp->p += n;
        return 1;
    }
    return 0;
}

static DxNode *dx_new(DxParser *dp, DxKind k) {
    dp->nodes++;
    DxNode *n = arena_alloc(dp->arena, sizeof(*n));
    memset(n, 0, sizeof(*n));
    n->kind = k;
    return n;
}

static const DxVar *find_var(const DxParser *dp, const char *name) {
    for (uint32_t i = 0; i < dp->var_count; ++i) {
        if (!strcmp(dp->vars[i].name, name)) return &dp->vars[i];
    }
    return NULL;
}

static const MirType *resolve_field_type(const MirModule *mod, const MirType *base,
                                         const char *field) {
    if (!mod || !base || !field) return NULL;
    if (base->kind == MIR_TY_VIEW_REF || base->kind == MIR_TY_OWNER) base = base->inner;
    if (!base) return NULL;
    if ((base->kind == MIR_TY_VIEW_SLICE || base->kind == MIR_TY_VEC) &&
        !strcmp(field, "len")) {
        return mir_type_prim((MirModule *)mod, MIR_TY_U64);
    }
    if (base->kind != MIR_TY_STRUCT) return NULL;
    const MirStruct *st = mir_find_struct(mod, base->name);
    if (!st) return NULL;
    for (uint32_t i = 0; i < st->field_count; ++i) {
        if (!strcmp(st->fields[i].name, field)) return st->fields[i].type;
    }
    return NULL;
}

static DxNode *dx_parse_or(DxParser *dp);
static int dx_typecheck(DxNode *n, int force_math_int, char *err, size_t err_cap);
static void resolve_lit_sort(DxNode *n, DxSort target);
static int unify_int_sorts(DxSort a, DxSort b, int force_math_int, DxSort *out,
                           char *err, size_t err_cap);

static uint64_t dx_mask_width(uint32_t w) {
    return (w == 0 || w >= 64u) ? UINT64_MAX : ((1ULL << w) - 1ULL);
}

static int64_t dx_sext(uint64_t v, uint32_t w) {
    if (w == 0 || w >= 64u) return (int64_t)v;
    uint64_t m = dx_mask_width(w);
    v &= m;
    uint64_t sbit = 1ULL << (w - 1u);
    if (v & sbit) return (int64_t)(v | ~m);
    return (int64_t)v;
}

static int dx_eval_const(const DxNode *n, int *is_bool_out, uint64_t *val_out) {
    if (!n) return 0;
    if (n->kind == DX_BOOL) {
        if (is_bool_out) *is_bool_out = 1;
        *val_out = n->uval ? 1ULL : 0ULL;
        return 1;
    }
    if (n->kind == DX_INT) {
        if (is_bool_out) *is_bool_out = 0;
        *val_out = n->uval;
        return 1;
    }
    if (n->kind == DX_ITE) {
        int cb = 0; uint64_t cv = 0;
        if (!dx_eval_const(n->cond, &cb, &cv) || !cb) return 0;
        return dx_eval_const(cv ? n->lhs : n->rhs, is_bool_out, val_out);
    }
    if (n->kind == DX_UNOP) {
        int lb = 0; uint64_t lv = 0;
        if (!dx_eval_const(n->lhs, &lb, &lv)) return 0;
        uint32_t w = (n->sort.kind == DX_SORT_BV && n->sort.width) ? n->sort.width : 64u;
        if (n->op == DOP_NOT && lb) {
            if (is_bool_out) *is_bool_out = 1;
            *val_out = lv ? 0ULL : 1ULL;
            return 1;
        }
        if (n->op == DOP_BNOT && !lb && n->sort.kind != DX_SORT_INT) {
            if (is_bool_out) *is_bool_out = 0;
            *val_out = (~lv) & dx_mask_width(w);
            return 1;
        }
        if (n->op == DOP_NEG && !lb && n->sort.kind != DX_SORT_INT) {
            if (is_bool_out) *is_bool_out = 0;
            *val_out = (0ULL - lv) & dx_mask_width(w);
            return 1;
        }
        return 0;
    }
    if (n->kind == DX_BINOP) {
        int lb = 0, rb = 0; uint64_t lv = 0, rv = 0;
        if (!dx_eval_const(n->lhs, &lb, &lv)) return 0;
        if (n->op == DOP_AND && lb) {
            if (!lv) { if (is_bool_out) *is_bool_out = 1; *val_out = 0; return 1; }
            return dx_eval_const(n->rhs, is_bool_out, val_out);
        }
        if (n->op == DOP_OR && lb) {
            if (lv) { if (is_bool_out) *is_bool_out = 1; *val_out = 1; return 1; }
            return dx_eval_const(n->rhs, is_bool_out, val_out);
        }
        if (!dx_eval_const(n->rhs, &rb, &rv)) return 0;
        if (lb && rb && (n->op == DOP_EQ || n->op == DOP_NE)) {
            if (is_bool_out) *is_bool_out = 1;
            *val_out = (n->op == DOP_EQ) ? (lv == rv) : (lv != rv);
            return 1;
        }
        if (lb || rb) return 0;
        DxSort cs = n->lhs->sort;
        if (cs.kind == DX_SORT_LIT_INT) cs = n->rhs->sort;
        if (cs.kind == DX_SORT_INT) return 0;
        uint32_t w = (cs.kind == DX_SORT_BV && cs.width) ? cs.width : 64u;
        int sgn = (cs.kind == DX_SORT_BV && cs.is_signed);
        uint64_t m = dx_mask_width(w);
        uint64_t ul = lv & m, ur = rv & m;
        int64_t sl = dx_sext(ul, w), sr = dx_sext(ur, w);
        if (n->op >= DOP_EQ && n->op <= DOP_GE) {
            if (is_bool_out) *is_bool_out = 1;
            switch (n->op) {
            case DOP_EQ: *val_out = (ul == ur); return 1;
            case DOP_NE: *val_out = (ul != ur); return 1;
            case DOP_LT: *val_out = sgn ? (sl < sr) : (ul < ur); return 1;
            case DOP_LE: *val_out = sgn ? (sl <= sr) : (ul <= ur); return 1;
            case DOP_GT: *val_out = sgn ? (sl > sr) : (ul > ur); return 1;
            case DOP_GE: *val_out = sgn ? (sl >= sr) : (ul >= ur); return 1;
            default: return 0;
            }
        }
        if (is_bool_out) *is_bool_out = 0;
        switch (n->op) {
        case DOP_ADD:  *val_out = (ul + ur) & m; return 1;
        case DOP_SUB:  *val_out = (ul - ur) & m; return 1;
        case DOP_MUL:  *val_out = (ul * ur) & m; return 1;
        case DOP_BAND: *val_out = ul & ur; return 1;
        case DOP_BOR:  *val_out = ul | ur; return 1;
        case DOP_BXOR: *val_out = ul ^ ur; return 1;
        case DOP_SHL:  if (ur >= w) return 0; *val_out = (ul << ur) & m; return 1;
        case DOP_SHR:
            if (ur >= w) return 0;
            *val_out = sgn ? (((uint64_t)(sl >> ur)) & m) : (ul >> ur);
            return 1;
        case DOP_DIV:
            if (ur == 0) return 0;
            if (sgn) {
                int64_t imin = (w >= 64u) ? INT64_MIN : -(1LL << (w - 1u));
                if (sl == imin && sr == -1) return 0;
                *val_out = ((uint64_t)(sl / sr)) & m;
            } else {
                *val_out = ul / ur;
            }
            return 1;
        case DOP_MOD:
            if (ur == 0) return 0;
            if (sgn) {
                int64_t imin = (w >= 64u) ? INT64_MIN : -(1LL << (w - 1u));
                if (sl == imin && sr == -1) return 0;
                *val_out = ((uint64_t)(sl % sr)) & m;
            } else {
                *val_out = ul % ur;
            }
            return 1;
        default: return 0;
        }
    }
    return 0;
}

static DxNode *dx_expand_spec_call(DxParser *dp, const MirFunc *callee,
                                   DxNode **args, uint32_t arg_cnt);

static DxNode *dx_build_spec_path_proj(DxParser *dp, const MirFunc *callee,
                                       DxNode *const *env, const MirPath *p) {
    if (!p || p->root_local >= callee->local_count) {
        dx_fail(dp, "spec fn references invalid local");
        return NULL;
    }
    DxNode *cur = env[p->root_local];
    if (!cur) {
        dx_fail(dp, "spec fn reads uninitialized local");
        return NULL;
    }
    for (uint32_t pj = 0; pj < p->proj_count; ++pj) {
        const MirProj *pr = &p->projs[pj];
        if (pr->kind == MIR_PROJ_FIELD) {
            const MirType *bt = cur->mir_type;
            if (bt && (bt->kind == MIR_TY_VIEW_REF || bt->kind == MIR_TY_OWNER)) bt = bt->inner;
            const MirStruct *st = (bt && bt->kind == MIR_TY_STRUCT && bt->name)
                                      ? mir_find_struct(dp->mod, bt->name) : NULL;
            const char *fname = (st && pr->field_index < st->field_count)
                                    ? st->fields[pr->field_index].name : NULL;
            const MirType *ft = (st && pr->field_index < st->field_count)
                                    ? st->fields[pr->field_index].type : NULL;
            if (!fname || !ft) {
                dx_fail(dp, "spec fn contains unsupported field projection");
                return NULL;
            }
            const char *base_sym = cur->flat_sym ? cur->flat_sym : cur->name;
            char flat[256];
            snprintf(flat, sizeof(flat), "%s__%s", base_sym ? base_sym : "obj", fname);
            DxNode *fn_nd = dx_new(dp, DX_FIELD);
            fn_nd->lhs = cur;
            fn_nd->field = fname;
            fn_nd->flat_sym = arena_strdup(dp->arena, flat);
            fn_nd->is_post = cur->is_post;
            fn_nd->mir_type = ft;
            if (!dx_sort_from_mir_type(ft, dp->force_math_int, &fn_nd->sort)) {
                dx_fail(dp, "spec fn field type unsupported in contract expression");
                return NULL;
            }
            cur = fn_nd;
        } else if (pr->kind == MIR_PROJ_INDEX) {
            const MirType *et = (cur->mir_type &&
                                 (cur->mir_type->kind == MIR_TY_ARRAY ||
                                  cur->mir_type->kind == MIR_TY_VEC ||
                                  cur->mir_type->kind == MIR_TY_VIEW_SLICE))
                                    ? cur->mir_type->inner : NULL;
            if (!et) {
                dx_fail(dp, "spec fn indexes non-array value");
                return NULL;
            }
            DxNode *idx_nd = NULL;
            DxSort idx_s = dp->force_math_int
                               ? (DxSort){ .kind = DX_SORT_INT }
                               : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
            if (pr->index_expr.kind == MIR_SYM_CONST && pr->index_expr.value >= 0) {
                idx_nd = dx_new(dp, DX_INT);
                idx_nd->uval = (uint64_t)pr->index_expr.value;
                idx_nd->sort = idx_s;
            } else if (pr->index_expr.kind == MIR_SYM_LOCAL &&
                       pr->index_expr.local_id < callee->local_count &&
                       env[pr->index_expr.local_id]) {
                idx_nd = env[pr->index_expr.local_id];
            } else {
                dx_fail(dp, "spec fn contains unsupported dynamic index expression");
                return NULL;
            }
            DxNode *ix = dx_new(dp, DX_INDEX);
            ix->lhs = cur;
            ix->rhs = idx_nd;
            ix->is_post = cur->is_post;
            ix->mir_type = et;
            if (!dx_sort_from_mir_type(et, dp->force_math_int, &ix->sort)) {
                dx_fail(dp, "spec fn array element type unsupported in contract expression");
                return NULL;
            }
            cur = ix;
        } else {
            dx_fail(dp, "spec fn contains unsupported projection kind");
            return NULL;
        }
    }
    return cur;
}

static DxNode *dx_lower_spec_block(DxParser *dp, const MirFunc *callee,
                                   uint32_t bb, DxNode **env,
                                   const unsigned char *visited) {
    if (dp->failed) return NULL;
    if (dp->nodes > 4096u) {
        dx_fail(dp, "spec fn expansion exceeded 4096-node limit; simplify or use a proof fn lemma");
        return NULL;
    }
    if (bb >= callee->block_count) {
        dx_fail(dp, "spec fn CFG target out of range");
        return NULL;
    }
    if (visited[bb]) {
        dx_fail(dp, "loops inside spec fn are not supported during contract unfolding");
        return NULL;
    }
    uint32_t lc = callee->local_count;
    unsigned char *vis = arena_alloc(dp->arena, callee->block_count);
    memcpy(vis, visited, callee->block_count);
    vis[bb] = 1;

    const MirBlock *blk = &callee->blocks[bb];
    for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
        const MirInst *in = &blk->insts[ii];
        if (in->is_ghost) continue;
        switch (in->op) {
        case MIR_OP_NOP:
        case MIR_OP_END_SCOPE:
        case MIR_OP_GHOST:
        case MIR_OP_ASSERT:
        case MIR_OP_ASSUME:
            break;
        case MIR_OP_CONST_INT: {
            if (in->dst_local >= lc) { dx_fail(dp, "spec fn invalid dst local"); return NULL; }
            DxSort ds;
            if (!dx_sort_from_mir_type(callee->locals[in->dst_local].type, dp->force_math_int, &ds)) {
                dx_fail(dp, "spec fn unsupported constant type");
                return NULL;
            }
            if (ds.kind == DX_SORT_BOOL) {
                DxNode *c = dx_new(dp, DX_BOOL);
                c->uval = in->int_imm ? 1 : 0;
                c->sort = ds;
                env[in->dst_local] = c;
            } else {
                DxNode *c = dx_new(dp, DX_INT);
                uint64_t v = (uint64_t)in->int_imm;
                if (ds.kind == DX_SORT_BV && ds.width < 64u) v &= dx_mask_width(ds.width);
                c->uval = v;
                c->sort = ds;
                env[in->dst_local] = c;
            }
            break;
        }
        case MIR_OP_CONST_BOOL: {
            if (in->dst_local >= lc) { dx_fail(dp, "spec fn invalid dst local"); return NULL; }
            DxNode *c = dx_new(dp, DX_BOOL);
            c->uval = in->int_imm ? 1 : 0;
            c->sort = (DxSort){ .kind = DX_SORT_BOOL };
            env[in->dst_local] = c;
            break;
        }
        case MIR_OP_COPY:
        case MIR_OP_MOVE:
        case MIR_OP_LOAD: {
            if (in->dst_local >= lc || !in->has_src_path) {
                dx_fail(dp, "spec fn invalid load/copy");
                return NULL;
            }
            DxNode *v = dx_build_spec_path_proj(dp, callee, env, &in->src_path);
            if (!v) return NULL;
            env[in->dst_local] = v;
            break;
        }
        case MIR_OP_STORE:
        case MIR_OP_REINIT: {
            if (!in->has_dst_path || in->dst_path.proj_count != 0 ||
                in->dst_path.root_local >= lc || !in->has_src_path) {
                dx_fail(dp, "spec fn contains unsupported mutation/store");
                return NULL;
            }
            DxNode *v = dx_build_spec_path_proj(dp, callee, env, &in->src_path);
            if (!v) return NULL;
            env[in->dst_path.root_local] = v;
            break;
        }
        case MIR_OP_UNOP: {
            if (in->dst_local >= lc || !in->has_src_path) {
                dx_fail(dp, "spec fn invalid unary op");
                return NULL;
            }
            DxNode *sv = dx_build_spec_path_proj(dp, callee, env, &in->src_path);
            if (!sv) return NULL;
            DxNode *u = dx_new(dp, DX_UNOP);
            u->lhs = sv;
            if (in->sub_op == MIR_UN_NOT) u->op = DOP_NOT;
            else if (in->sub_op == MIR_UN_BNOT) u->op = DOP_BNOT;
            else if (in->sub_op == MIR_UN_NEG) u->op = DOP_NEG;
            else { dx_fail(dp, "spec fn unsupported unary op"); return NULL; }
            if (!dx_typecheck(u, dp->force_math_int, dp->err, sizeof(dp->err))) {
                dp->failed = 1;
                return NULL;
            }
            env[in->dst_local] = u;
            break;
        }
        case MIR_OP_CHECKED_BINOP:
        case MIR_OP_WRAP_BINOP:
        case MIR_OP_CMP: {
            if (in->dst_local >= lc || !in->has_src_path || !in->has_src2_path) {
                dx_fail(dp, "spec fn invalid binary op");
                return NULL;
            }
            DxNode *lv = dx_build_spec_path_proj(dp, callee, env, &in->src_path);
            DxNode *rv = dx_build_spec_path_proj(dp, callee, env, &in->src2_path);
            if (!lv || !rv) return NULL;
            DxNode *b = dx_new(dp, DX_BINOP);
            b->lhs = lv; b->rhs = rv;
            if (in->op == MIR_OP_CMP) {
                switch (in->sub_op) {
                case MIR_CMP_EQ: b->op = DOP_EQ; break;
                case MIR_CMP_NE: b->op = DOP_NE; break;
                case MIR_CMP_LT: b->op = DOP_LT; break;
                case MIR_CMP_LE: b->op = DOP_LE; break;
                case MIR_CMP_GT: b->op = DOP_GT; break;
                case MIR_CMP_GE: b->op = DOP_GE; break;
                default: dx_fail(dp, "spec fn unsupported comparison"); return NULL;
                }
            } else {
                switch (in->sub_op) {
                case MIR_BIN_ADD: b->op = DOP_ADD; break;
                case MIR_BIN_SUB: b->op = DOP_SUB; break;
                case MIR_BIN_MUL: b->op = DOP_MUL; break;
                case MIR_BIN_DIV: b->op = DOP_DIV; break;
                case MIR_BIN_MOD: b->op = DOP_MOD; break;
                case MIR_BIN_AND: b->op = DOP_BAND; break;
                case MIR_BIN_OR:  b->op = DOP_BOR; break;
                case MIR_BIN_XOR: b->op = DOP_BXOR; break;
                case MIR_BIN_SHL: b->op = DOP_SHL; break;
                case MIR_BIN_SHR: b->op = DOP_SHR; break;
                default: dx_fail(dp, "spec fn unsupported binary op"); return NULL;
                }
            }
            if (!dx_typecheck(b, dp->force_math_int, dp->err, sizeof(dp->err))) {
                dp->failed = 1;
                return NULL;
            }
            env[in->dst_local] = b;
            break;
        }
        case MIR_OP_CAST: {
            if (in->dst_local >= lc || !in->has_src_path) {
                dx_fail(dp, "spec fn invalid cast");
                return NULL;
            }
            DxNode *sv = dx_build_spec_path_proj(dp, callee, env, &in->src_path);
            if (!sv) return NULL;
            DxSort ds;
            if (!dx_sort_from_mir_type(callee->locals[in->dst_local].type, dp->force_math_int, &ds)) {
                dx_fail(dp, "spec fn unsupported cast target type");
                return NULL;
            }
            if (sv->sort.kind == DX_SORT_LIT_INT) {
                resolve_lit_sort(sv, ds);
                env[in->dst_local] = sv;
            } else if (dx_sorts_equal(sv->sort, ds) ||
                       (sv->sort.kind == DX_SORT_BV && ds.kind == DX_SORT_BV &&
                        ds.width >= sv->sort.width && !(sv->sort.is_signed && !ds.is_signed))) {
                env[in->dst_local] = sv;
            } else {
                dx_fail(dp, "spec fn contains narrowing/signedness-changing cast unsupported in contract unfolding");
                return NULL;
            }
            break;
        }
        case MIR_OP_CALL: {
            const MirFunc *sub = in->callee_name ? mir_find_func(dp->mod, in->callee_name) : NULL;
            if (!sub || !sub->assurance.is_spec_fn) {
                dx_fail(dp, "spec fn can only call other pure spec fn functions");
                return NULL;
            }
            if (in->arg_count != sub->param_count || in->arg_count > 16u) {
                dx_fail(dp, "spec fn call argument count mismatch");
                return NULL;
            }
            DxNode *cargs[16] = {0};
            for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                cargs[ai] = dx_build_spec_path_proj(dp, callee, env, &in->args[ai].path);
                if (!cargs[ai]) return NULL;
            }
            DxNode *res = dx_expand_spec_call(dp, sub, cargs, in->arg_count);
            if (!res) return NULL;
            if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                env[in->dst_local] = res;
            break;
        }
        default: {
            char msg[256];
            snprintf(msg, sizeof(msg), "spec fn '%s' contains unsupported MIR opcode %d in contract unfolding",
                     callee->name, (int)in->op);
            dx_fail(dp, msg);
            return NULL;
        }
        }
    }

    const MirTerm *t = &blk->term;
    if (t->kind == MIR_TERM_RET) {
        if (!t->has_ret_path) {
            dx_fail(dp, "spec fn must return a value");
            return NULL;
        }
        return dx_build_spec_path_proj(dp, callee, env, &t->ret_path);
    }
    if (t->kind == MIR_TERM_BR) {
        return dx_lower_spec_block(dp, callee, t->target, env, vis);
    }
    if (t->kind == MIR_TERM_COND_BR) {
        if (t->cond_local >= lc || !env[t->cond_local]) {
            dx_fail(dp, "spec fn conditional branch reads uninitialized local");
            return NULL;
        }
        DxNode *cv = env[t->cond_local];
        if (cv->sort.kind != DX_SORT_BOOL) {
            dx_fail(dp, "spec fn branch condition must be Bool");
            return NULL;
        }
        int cb = 0; uint64_t cval = 0;
        if (dx_eval_const(cv, &cb, &cval) && cb) {
            return dx_lower_spec_block(dp, callee, cval ? t->target : t->else_target, env, vis);
        }
        DxNode **tenv = lc ? arena_alloc(dp->arena, sizeof(*tenv) * lc) : NULL;
        DxNode **eenv = lc ? arena_alloc(dp->arena, sizeof(*eenv) * lc) : NULL;
        if (lc) {
            memcpy(tenv, env, sizeof(*tenv) * lc);
            memcpy(eenv, env, sizeof(*eenv) * lc);
        }
        DxNode *tr = dx_lower_spec_block(dp, callee, t->target, tenv, vis);
        if (!tr) return NULL;
        DxNode *er = dx_lower_spec_block(dp, callee, t->else_target, eenv, vis);
        if (!er) return NULL;
        DxNode *ite = dx_new(dp, DX_ITE);
        ite->cond = cv;
        ite->lhs = tr;
        ite->rhs = er;
        if (!dx_typecheck(ite, dp->force_math_int, dp->err, sizeof(dp->err))) {
            dp->failed = 1;
            return NULL;
        }
        return ite;
    }
    dx_fail(dp, "spec fn contains unsupported terminator in contract unfolding");
    return NULL;
}

static DxNode *dx_expand_spec_call(DxParser *dp, const MirFunc *callee,
                                   DxNode **args, uint32_t arg_cnt) {
    if (!callee || !callee->assurance.is_spec_fn || callee->is_extern) {
        dx_fail(dp, "only pure spec fn functions may be called in contracts");
        return NULL;
    }
    if (!callee->ret_type || callee->ret_type->kind == MIR_TY_VOID) {
        dx_fail(dp, "spec fn called in contract must return a value");
        return NULL;
    }
    DxSort ret_s;
    if (!dx_sort_from_mir_type(callee->ret_type, dp->force_math_int, &ret_s) ||
        (ret_s.kind != DX_SORT_BOOL && ret_s.kind != DX_SORT_BV && ret_s.kind != DX_SORT_INT)) {
        dx_fail(dp, "spec fn return type must be scalar bool/integer in contract expressions");
        return NULL;
    }
    if (arg_cnt != callee->param_count) {
        char msg[256];
        snprintf(msg, sizeof(msg), "spec fn '%s' expects %u argument(s), got %u",
                 callee->name, callee->param_count, arg_cnt);
        dx_fail(dp, msg);
        return NULL;
    }
    uint32_t active_hits = 0;
    for (uint32_t i = 0; i < dp->spec_depth; ++i) {
        if (!strcmp(dp->active_specs[i], callee->name)) active_hits++;
    }
    uint32_t max_fuel = callee->assurance.fuel > 0 ? (uint32_t)callee->assurance.fuel : 1u;
    if (active_hits >= max_fuel) {
        char msg[256];
        snprintf(msg, sizeof(msg),
                 "recursive spec fn '%s' exceeded @fuel(%u) unfolding depth (fail-closed)",
                 callee->name, max_fuel);
        dx_fail(dp, msg);
        return NULL;
    }
    if (dp->spec_depth >= 16u) {
        dx_fail(dp, "spec fn call nesting exceeded depth limit (16)");
        return NULL;
    }
    if (callee->block_count == 0) {
        dx_fail(dp, "spec fn has empty body");
        return NULL;
    }

    uint32_t lc = callee->local_count;
    DxNode **env = lc ? arena_alloc(dp->arena, sizeof(*env) * lc) : NULL;
    if (lc) memset(env, 0, sizeof(*env) * lc);
    for (uint32_t pi = 0; pi < arg_cnt; ++pi) {
        if (callee->params[pi].mode == MIR_MODE_MUT || callee->params[pi].mode == MIR_MODE_OUT) {
            dx_fail(dp, "spec fn cannot accept mut/out parameters");
            return NULL;
        }
        DxSort ps;
        if (!dx_sort_from_mir_type(callee->params[pi].type, dp->force_math_int, &ps)) {
            dx_fail(dp, "spec fn parameter type unsupported in contract expression");
            return NULL;
        }
        if (!dx_typecheck(args[pi], dp->force_math_int, dp->err, sizeof(dp->err))) {
            dp->failed = 1;
            return NULL;
        }
        const MirType *pt = callee->params[pi].type;
        if (pt && (pt->kind == MIR_TY_ARRAY || pt->kind == MIR_TY_STRUCT ||
                   pt->kind == MIR_TY_VIEW_REF || pt->kind == MIR_TY_VIEW_SLICE || pt->kind == MIR_TY_VEC)) {
            if (!args[pi]->mir_type || args[pi]->mir_type->kind != pt->kind) {
                dx_fail(dp, "spec fn aggregate argument type mismatch");
                return NULL;
            }
            if (pt->kind == MIR_TY_ARRAY && args[pi]->mir_type->array_len != pt->array_len) {
                dx_fail(dp, "spec fn array length mismatch");
                return NULL;
            }
        } else if (ps.kind == DX_SORT_BOOL) {
            if (args[pi]->sort.kind != DX_SORT_BOOL) {
                dx_fail(dp, "spec fn expected Bool argument");
                return NULL;
            }
        } else {
            DxSort common;
            if (!unify_int_sorts(args[pi]->sort, ps, dp->force_math_int, &common, dp->err, sizeof(dp->err))) {
                dp->failed = 1;
                return NULL;
            }
            if (args[pi]->sort.kind == DX_SORT_LIT_INT)
                resolve_lit_sort(args[pi], ps);
            else if (!dx_sorts_equal(args[pi]->sort, ps) &&
                     !(args[pi]->sort.kind == DX_SORT_BV && ps.kind == DX_SORT_BV &&
                       ps.width >= args[pi]->sort.width && !(args[pi]->sort.is_signed && !ps.is_signed))) {
                dx_fail(dp, "spec fn integer argument width/signedness mismatch");
                return NULL;
            }
        }
        if (callee->params[pi].local_id < lc)
            env[callee->params[pi].local_id] = args[pi];
    }

    unsigned char *visited = arena_alloc(dp->arena, callee->block_count);
    memset(visited, 0, callee->block_count);
    dp->active_specs[dp->spec_depth++] = callee->name;
    int prev_in_spec = dp->in_spec_body;
    dp->in_spec_body = 1;
    DxNode *res = dx_lower_spec_block(dp, callee, 0, env, visited);
    dp->in_spec_body = prev_in_spec;
    dp->spec_depth--;
    if (!res) return NULL;
    if (!dx_typecheck(res, dp->force_math_int, dp->err, sizeof(dp->err))) {
        dp->failed = 1;
        return NULL;
    }
    if (res->sort.kind == DX_SORT_LIT_INT)
        resolve_lit_sort(res, ret_s);
    return res;
}

static DxNode *dx_parse_primary(DxParser *dp) {
    dx_skip_ws(dp);
    if (dp->failed) return NULL;
    if (*dp->p == '(') {
        dp->p++;
        DxNode *e = dx_parse_or(dp);
        dx_skip_ws(dp);
        if (*dp->p != ')') { dx_fail(dp, "expected ')'"); return NULL; }
        dp->p++;
        return e;
    }
    if (isdigit((unsigned char)*dp->p)) {
        char *end = NULL;
        errno = 0;
        unsigned long long v = strtoull(dp->p, &end, 0);
        if (end == dp->p || errno == ERANGE) {
            dx_fail(dp, "invalid integer literal");
            return NULL;
        }
        dp->p = end;
        DxNode *n = dx_new(dp, DX_INT);
        n->uval = v;
        n->sort = (DxSort){ .kind = DX_SORT_LIT_INT };
        return n;
    }
    if (isalpha((unsigned char)*dp->p) || *dp->p == '_') {
        const char *start = dp->p;
        while (isalnum((unsigned char)*dp->p) || *dp->p == '_') dp->p++;
        size_t len = (size_t)(dp->p - start);
        char *ident = arena_alloc(dp->arena, len + 1);
        memcpy(ident, start, len);
        ident[len] = '\0';
        dx_skip_ws(dp);
        if (*dp->p == '(') {
            int is_old = !strcmp(ident, "old");
            int is_post = !strcmp(ident, "post");
            if (!is_old && !is_post) {
                const MirFunc *sf = dp->mod ? mir_find_func(dp->mod, ident) : NULL;
                if (sf && sf->assurance.is_spec_fn) {
                    dp->p++; /* '(' */
                    dx_skip_ws(dp);
                    DxNode *sargs[16] = {0};
                    uint32_t sargc = 0;
                    if (*dp->p != ')') {
                        while (1) {
                            if (sargc >= 16u) {
                                dx_fail(dp, "spec fn call exceeds maximum 16 arguments");
                                return NULL;
                            }
                            DxNode *a = dx_parse_or(dp);
                            if (!a || dp->failed) return NULL;
                            sargs[sargc++] = a;
                            dx_skip_ws(dp);
                            if (*dp->p == ',') { dp->p++; continue; }
                            if (*dp->p == ')') break;
                            dx_fail(dp, "expected ',' or ')' in spec fn call");
                            return NULL;
                        }
                    }
                    dp->p++; /* ')' */
                    return dx_expand_spec_call(dp, sf, sargs, sargc);
                }
                dx_fail(dp, "calls to helpers, P_old, or P_new are forbidden in the Primitive Delta DSL");
                return NULL;
            }
            dp->p++; /* '(' */
            dx_skip_ws(dp);
            if (!(isalpha((unsigned char)*dp->p) || *dp->p == '_')) {
                dx_fail(dp, "expected parameter identifier inside old(...)/post(...)");
                return NULL;
            }
            const char *ts = dp->p;
            while (isalnum((unsigned char)*dp->p) || *dp->p == '_') dp->p++;
            size_t tlen = (size_t)(dp->p - ts);
            char *tident = arena_alloc(dp->arena, tlen + 1);
            memcpy(tident, ts, tlen);
            tident[tlen] = '\0';
            if (is_post && !strcmp(tident, "ret")) {
                dx_fail(dp, "post(...) applies to mut/out parameters, not 'ret'");
                return NULL;
            }
            const DxVar *dv = find_var(dp, tident);
            if (!dv) {
                char msg[256];
                snprintf(msg, sizeof(msg), "identifier '%s' in %s(...) is not a parameter of this boundary",
                         tident, is_post ? "post" : "old");
                dx_fail(dp, msg);
                return NULL;
            }
            char flat[256];
            if (is_post) snprintf(flat, sizeof(flat), "post_%s", tident);
            else snprintf(flat, sizeof(flat), "%s", tident);
            DxNode *n = dx_new(dp, DX_VAR);
            n->name = arena_strdup(dp->arena, flat);
            n->is_post = is_post;
            n->sort = dv->sort;
            n->mir_type = dv->mir_type;
            while (dx_match(dp, ".")) {
                dx_skip_ws(dp);
                const char *fs = dp->p;
                while (isalnum((unsigned char)*dp->p) || *dp->p == '_') dp->p++;
                size_t fl = (size_t)(dp->p - fs);
                if (!fl) { dx_fail(dp, "expected field name after '.'"); return NULL; }
                char *fn = arena_alloc(dp->arena, fl + 1);
                memcpy(fn, fs, fl);
                fn[fl] = '\0';
                size_t cur_len = strlen(flat);
                if (cur_len + 2 + fl < sizeof(flat))
                    snprintf(flat + cur_len, sizeof(flat) - cur_len, "__%s", fn);
                const MirType *ft = resolve_field_type(dp->mod, n->mir_type, fn);
                DxNode *proj = dx_new(dp, DX_FIELD);
                proj->lhs = n;
                proj->field = fn;
                proj->flat_sym = arena_strdup(dp->arena, flat);
                proj->is_post = is_post;
                proj->mir_type = ft;
                if (ft && dx_sort_from_mir_type(ft, dp->force_math_int, &proj->sort)) {
                    /* exact field sort */
                } else {
                    proj->sort = dp->force_math_int
                                     ? (DxSort){ .kind = DX_SORT_INT }
                                     : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
                }
                n = proj;
            }
            while (dx_match(dp, "[")) {
                DxNode *idx = dx_parse_or(dp);
                if (!idx || !dx_match(dp, "]")) {
                    dx_fail(dp, "expected ']' closing index expression");
                    return NULL;
                }
                const MirType *et = (n->mir_type &&
                                     (n->mir_type->kind == MIR_TY_ARRAY ||
                                      n->mir_type->kind == MIR_TY_VEC ||
                                      n->mir_type->kind == MIR_TY_VIEW_SLICE))
                                        ? n->mir_type->inner : NULL;
                if (!et) {
                    dx_fail(dp, "index '[...]' requires an array, slice, or vec");
                    return NULL;
                }
                DxNode *ix = dx_new(dp, DX_INDEX);
                ix->lhs = n;
                ix->rhs = idx;
                ix->is_post = is_post;
                ix->mir_type = et;
                if (!dx_sort_from_mir_type(et, dp->force_math_int, &ix->sort))
                    ix->sort = dp->force_math_int ? (DxSort){ .kind = DX_SORT_INT }
                                                  : (DxSort){ .kind = DX_SORT_BV, .width = 32, .is_signed = 1 };
                n = ix;
            }
            dx_skip_ws(dp);
            if (*dp->p != ')') {
                dx_fail(dp, "expected ')' closing old(...)/post(...)");
                return NULL;
            }
            dp->p++;
            /* Also support trailing `[idx]` outside `old(arr)[i]` / `post(arr)[i]`. */
            while (dx_match(dp, "[")) {
                DxNode *idx = dx_parse_or(dp);
                if (!idx || !dx_match(dp, "]")) {
                    dx_fail(dp, "expected ']' closing index expression");
                    return NULL;
                }
                const MirType *et = (n->mir_type &&
                                     (n->mir_type->kind == MIR_TY_ARRAY ||
                                      n->mir_type->kind == MIR_TY_VEC ||
                                      n->mir_type->kind == MIR_TY_VIEW_SLICE))
                                        ? n->mir_type->inner : NULL;
                if (!et) {
                    dx_fail(dp, "index '[...]' requires an array, slice, or vec");
                    return NULL;
                }
                DxNode *ix = dx_new(dp, DX_INDEX);
                ix->lhs = n;
                ix->rhs = idx;
                ix->is_post = is_post;
                ix->mir_type = et;
                if (!dx_sort_from_mir_type(et, dp->force_math_int, &ix->sort))
                    ix->sort = dp->force_math_int ? (DxSort){ .kind = DX_SORT_INT }
                                                  : (DxSort){ .kind = DX_SORT_BV, .width = 32, .is_signed = 1 };
                n = ix;
            }
            return n;
        }
        if (!strcmp(ident, "true") || !strcmp(ident, "false")) {
            DxNode *n = dx_new(dp, DX_BOOL);
            n->uval = (!strcmp(ident, "true")) ? 1 : 0;
            n->sort = (DxSort){ .kind = DX_SORT_BOOL };
            return n;
        }
        const DxVar *dv = find_var(dp, ident);
        if (!dv && !strcmp(ident, "result")) {
            dv = find_var(dp, "ret");
            if (dv) ident = "ret";
        }
        if (!dv) {
            char msg[256];
            snprintf(msg, sizeof(msg), "identifier '%s' is not a parameter of this boundary", ident);
            dx_fail(dp, msg);
            return NULL;
        }
        DxNode *n = dx_new(dp, DX_VAR);
        if (dp->contract_v2_ensures && dv->is_mut_param) {
            char pbuf[256];
            snprintf(pbuf, sizeof(pbuf), "post_%s", ident);
            n->name = arena_strdup(dp->arena, pbuf);
            n->is_post = 1;
        } else {
            n->name = ident;
        }
        n->sort = dv->sort;
        n->mir_type = dv->mir_type;
        char flat[256];
        snprintf(flat, sizeof(flat), "%s", n->name);
        while (dx_match(dp, ".")) {
            dx_skip_ws(dp);
            const char *fs = dp->p;
            while (isalnum((unsigned char)*dp->p) || *dp->p == '_') dp->p++;
            size_t fl = (size_t)(dp->p - fs);
            if (!fl) { dx_fail(dp, "expected field name after '.'"); return NULL; }
            char *fn = arena_alloc(dp->arena, fl + 1);
            memcpy(fn, fs, fl);
            fn[fl] = '\0';
            size_t cur_len = strlen(flat);
            if (cur_len + 2 + fl < sizeof(flat))
                snprintf(flat + cur_len, sizeof(flat) - cur_len, "__%s", fn);
            const MirType *ft = resolve_field_type(dp->mod, n->mir_type, fn);
            DxNode *proj = dx_new(dp, DX_FIELD);
            proj->lhs = n;
            proj->field = fn;
            proj->flat_sym = arena_strdup(dp->arena, flat);
            proj->mir_type = ft;
            if (ft && dx_sort_from_mir_type(ft, dp->force_math_int, &proj->sort)) {
                /* exact field sort */
            } else {
                proj->sort = dp->force_math_int
                                 ? (DxSort){ .kind = DX_SORT_INT }
                                 : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
            }
            n = proj;
        }
        while (dx_match(dp, "[")) {
            DxNode *idx = dx_parse_or(dp);
            if (!idx || !dx_match(dp, "]")) {
                dx_fail(dp, "expected ']' closing index expression");
                return NULL;
            }
            const MirType *et = (n->mir_type &&
                                 (n->mir_type->kind == MIR_TY_ARRAY ||
                                  n->mir_type->kind == MIR_TY_VEC ||
                                  n->mir_type->kind == MIR_TY_VIEW_SLICE))
                                    ? n->mir_type->inner : NULL;
            if (!et) {
                dx_fail(dp, "index '[...]' requires an array, slice, or vec");
                return NULL;
            }
            DxNode *ix = dx_new(dp, DX_INDEX);
            ix->lhs = n;
            ix->rhs = idx;
            ix->mir_type = et;
            if (!dx_sort_from_mir_type(et, dp->force_math_int, &ix->sort))
                ix->sort = dp->force_math_int ? (DxSort){ .kind = DX_SORT_INT }
                                              : (DxSort){ .kind = DX_SORT_BV, .width = 32, .is_signed = 1 };
            n = ix;
        }
        return n;
    }
    dx_fail(dp, "unexpected token in contract/delta expression");
    return NULL;
}

static DxNode *dx_parse_unary(DxParser *dp) {
    if (dx_match(dp, "!")) {
        DxNode *n = dx_new(dp, DX_UNOP); n->op = DOP_NOT; n->lhs = dx_parse_unary(dp); return n;
    }
    if (dx_match(dp, "~")) {
        DxNode *n = dx_new(dp, DX_UNOP); n->op = DOP_BNOT; n->lhs = dx_parse_unary(dp); return n;
    }
    if (dx_match(dp, "-")) {
        DxNode *n = dx_new(dp, DX_UNOP); n->op = DOP_NEG; n->lhs = dx_parse_unary(dp); return n;
    }
    return dx_parse_primary(dp);
}

static DxNode *dx_parse_mul(DxParser *dp) {
    DxNode *l = dx_parse_unary(dp);
    for (;;) {
        DxOp op;
        if (dx_match(dp, "*")) op = DOP_MUL;
        else if (dx_match(dp, "/")) op = DOP_DIV;
        else if (dx_match(dp, "%")) op = DOP_MOD;
        else break;
        DxNode *n = dx_new(dp, DX_BINOP); n->op = op; n->lhs = l; n->rhs = dx_parse_unary(dp); l = n;
    }
    return l;
}

static DxNode *dx_parse_add(DxParser *dp) {
    DxNode *l = dx_parse_mul(dp);
    for (;;) {
        DxOp op;
        if (dx_match(dp, "+")) op = DOP_ADD;
        else if (dx_match(dp, "-")) op = DOP_SUB;
        else break;
        DxNode *n = dx_new(dp, DX_BINOP); n->op = op; n->lhs = l; n->rhs = dx_parse_mul(dp); l = n;
    }
    return l;
}

static DxNode *dx_parse_shift(DxParser *dp) {
    DxNode *l = dx_parse_add(dp);
    for (;;) {
        DxOp op;
        if (dx_match(dp, "<<")) op = DOP_SHL;
        else if (dx_match(dp, ">>")) op = DOP_SHR;
        else break;
        DxNode *n = dx_new(dp, DX_BINOP); n->op = op; n->lhs = l; n->rhs = dx_parse_add(dp); l = n;
    }
    return l;
}

static DxNode *dx_parse_band(DxParser *dp) {
    DxNode *l = dx_parse_shift(dp);
    while (dx_match(dp, "&")) {
        DxNode *n = dx_new(dp, DX_BINOP); n->op = DOP_BAND; n->lhs = l; n->rhs = dx_parse_shift(dp); l = n;
    }
    return l;
}

static DxNode *dx_parse_bxor(DxParser *dp) {
    DxNode *l = dx_parse_band(dp);
    while (dx_match(dp, "^")) {
        DxNode *n = dx_new(dp, DX_BINOP); n->op = DOP_BXOR; n->lhs = l; n->rhs = dx_parse_band(dp); l = n;
    }
    return l;
}

static DxNode *dx_parse_bor(DxParser *dp) {
    DxNode *l = dx_parse_bxor(dp);
    while (dx_match(dp, "|")) {
        DxNode *n = dx_new(dp, DX_BINOP); n->op = DOP_BOR; n->lhs = l; n->rhs = dx_parse_bxor(dp); l = n;
    }
    return l;
}

static DxNode *dx_parse_cmp(DxParser *dp) {
    DxNode *l = dx_parse_bor(dp);
    for (;;) {
        DxOp op;
        if (dx_match(dp, "==")) op = DOP_EQ;
        else if (dx_match(dp, "!=")) op = DOP_NE;
        else if (dx_match(dp, "<=")) op = DOP_LE;
        else if (dx_match(dp, ">=")) op = DOP_GE;
        else if (dx_match(dp, "<")) op = DOP_LT;
        else if (dx_match(dp, ">")) op = DOP_GT;
        else break;
        DxNode *n = dx_new(dp, DX_BINOP); n->op = op; n->lhs = l; n->rhs = dx_parse_bor(dp); l = n;
    }
    return l;
}

static DxNode *dx_parse_and(DxParser *dp) {
    DxNode *l = dx_parse_cmp(dp);
    while (dx_match(dp, "&&")) {
        DxNode *n = dx_new(dp, DX_BINOP); n->op = DOP_AND; n->lhs = l; n->rhs = dx_parse_cmp(dp); l = n;
    }
    return l;
}

static DxNode *dx_parse_or(DxParser *dp) {
    DxNode *l = dx_parse_and(dp);
    while (dx_match(dp, "||")) {
        DxNode *n = dx_new(dp, DX_BINOP); n->op = DOP_OR; n->lhs = l; n->rhs = dx_parse_and(dp); l = n;
    }
    return l;
}

static int unify_int_sorts(DxSort a, DxSort b, int force_math_int, DxSort *out,
                           char *err, size_t err_cap) {
    if (a.kind == DX_SORT_FLOAT || b.kind == DX_SORT_FLOAT) {
        snprintf(err, err_cap, "floating-point arithmetic/comparisons are not modeled in BV contract expressions");
        return 0;
    }
    if (a.kind == DX_SORT_BOOL || b.kind == DX_SORT_BOOL) {
        snprintf(err, err_cap, "cannot mix Bool with integer operand");
        return 0;
    }
    if (a.kind == DX_SORT_LIT_INT && b.kind == DX_SORT_LIT_INT) {
        *out = force_math_int
                   ? (DxSort){ .kind = DX_SORT_INT }
                   : (DxSort){ .kind = DX_SORT_LIT_INT };
        return 1;
    }
    if (a.kind == DX_SORT_LIT_INT) { *out = b; return 1; }
    if (b.kind == DX_SORT_LIT_INT) { *out = a; return 1; }
    if (a.kind == DX_SORT_INT && b.kind == DX_SORT_INT) { *out = a; return 1; }
    if (a.kind != DX_SORT_BV || b.kind != DX_SORT_BV) {
        snprintf(err, err_cap, "cannot mix Int and BitVec operands");
        return 0;
    }
    if (a.width == b.width) {
        if (a.is_signed != b.is_signed) {
            snprintf(err, err_cap, "cannot mix signed and unsigned %u-bit operands", a.width);
            return 0;
        }
        *out = a;
        return 1;
    }
    /* Lossless widening only. */
    DxSort narrow = a.width < b.width ? a : b;
    DxSort wide = a.width < b.width ? b : a;
    if (narrow.is_signed && !wide.is_signed) {
        snprintf(err, err_cap, "cannot implicitly widen signed %u-bit to unsigned %u-bit",
                 narrow.width, wide.width);
        return 0;
    }
    *out = wide;
    return 1;
}

static void resolve_lit_sort(DxNode *n, DxSort target) {
    if (!n) return;
    if (n->kind == DX_INT && n->sort.kind == DX_SORT_LIT_INT) {
        n->sort = target;
    } else if (n->kind == DX_ITE && n->sort.kind == DX_SORT_LIT_INT) {
        n->sort = target;
        resolve_lit_sort(n->lhs, target);
        resolve_lit_sort(n->rhs, target);
    } else if (n->kind == DX_UNOP && (n->op == DOP_NEG || n->op == DOP_BNOT) &&
               n->sort.kind == DX_SORT_LIT_INT) {
        n->sort = target;
        resolve_lit_sort(n->lhs, target);
    } else if (n->kind == DX_BINOP && n->sort.kind == DX_SORT_LIT_INT &&
               !(n->op == DOP_OR || n->op == DOP_AND || (n->op >= DOP_EQ && n->op <= DOP_GE))) {
        n->sort = target;
        resolve_lit_sort(n->lhs, target);
        resolve_lit_sort(n->rhs, target);
    }
}

static int dx_typecheck(DxNode *n, int force_math_int, char *err, size_t err_cap) {
    if (!n) return 0;
    switch (n->kind) {
    case DX_BOOL:
    case DX_INT:
    case DX_VAR:
    case DX_FIELD:
        return 1;
    case DX_INDEX:
        if (!dx_typecheck(n->lhs, force_math_int, err, err_cap)) return 0;
        if (!dx_typecheck(n->rhs, force_math_int, err, err_cap)) return 0;
        if (n->rhs->sort.kind == DX_SORT_BOOL || n->rhs->sort.kind == DX_SORT_FLOAT) {
            snprintf(err, err_cap, "array index must be an integer expression");
            return 0;
        }
        if (n->rhs->sort.kind == DX_SORT_LIT_INT) {
            resolve_lit_sort(n->rhs, force_math_int
                                         ? (DxSort){ .kind = DX_SORT_INT }
                                         : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 });
        }
        return 1;
    case DX_ITE: {
        if (!dx_typecheck(n->cond, force_math_int, err, err_cap)) return 0;
        if (n->cond->sort.kind != DX_SORT_BOOL) {
            snprintf(err, err_cap, "conditional expression condition must be Bool");
            return 0;
        }
        if (!dx_typecheck(n->lhs, force_math_int, err, err_cap)) return 0;
        if (!dx_typecheck(n->rhs, force_math_int, err, err_cap)) return 0;
        if (n->lhs->sort.kind == DX_SORT_BOOL && n->rhs->sort.kind == DX_SORT_BOOL) {
            n->sort = (DxSort){ .kind = DX_SORT_BOOL };
            return 1;
        }
        DxSort common;
        if (!unify_int_sorts(n->lhs->sort, n->rhs->sort, force_math_int, &common, err, err_cap))
            return 0;
        if (common.kind != DX_SORT_LIT_INT) {
            resolve_lit_sort(n->lhs, common);
            resolve_lit_sort(n->rhs, common);
        }
        n->sort = common;
        return 1;
    }
    case DX_UNOP:
        if (!dx_typecheck(n->lhs, force_math_int, err, err_cap)) return 0;
        if (n->op == DOP_NOT) {
            if (n->lhs->sort.kind != DX_SORT_BOOL) {
                snprintf(err, err_cap, "'!' requires a Bool operand");
                return 0;
            }
            n->sort = (DxSort){ .kind = DX_SORT_BOOL };
            return 1;
        }
        if (n->lhs->sort.kind == DX_SORT_FLOAT) {
            snprintf(err, err_cap, "floating-point unary ops are not modeled in BV contract expressions");
            return 0;
        }
        if (n->lhs->sort.kind == DX_SORT_BOOL) {
            snprintf(err, err_cap, "unary arithmetic/bitwise op requires integer operand");
            return 0;
        }
        if (n->op == DOP_BNOT && n->lhs->sort.kind == DX_SORT_INT) {
            snprintf(err, err_cap, "bitwise '~' is not supported on unbounded Int");
            return 0;
        }
        n->sort = n->lhs->sort;
        return 1;
    case DX_BINOP:
        if (!dx_typecheck(n->lhs, force_math_int, err, err_cap)) return 0;
        if (!dx_typecheck(n->rhs, force_math_int, err, err_cap)) return 0;
        if (n->op == DOP_AND || n->op == DOP_OR) {
            if (n->lhs->sort.kind != DX_SORT_BOOL || n->rhs->sort.kind != DX_SORT_BOOL) {
                snprintf(err, err_cap, "'&&'/'||' require Bool operands");
                return 0;
            }
            n->sort = (DxSort){ .kind = DX_SORT_BOOL };
            return 1;
        }
        if (n->op == DOP_EQ || n->op == DOP_NE) {
            if (n->lhs->sort.kind == DX_SORT_BOOL && n->rhs->sort.kind == DX_SORT_BOOL) {
                n->sort = (DxSort){ .kind = DX_SORT_BOOL };
                return 1;
            }
            DxSort common;
            if (!unify_int_sorts(n->lhs->sort, n->rhs->sort, force_math_int, &common, err, err_cap))
                return 0;
            if (common.kind == DX_SORT_LIT_INT)
                common = force_math_int
                             ? (DxSort){ .kind = DX_SORT_INT }
                             : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
            resolve_lit_sort(n->lhs, common);
            resolve_lit_sort(n->rhs, common);
            n->sort = (DxSort){ .kind = DX_SORT_BOOL };
            return 1;
        }
        if (n->op >= DOP_LT && n->op <= DOP_GE) {
            DxSort common;
            if (!unify_int_sorts(n->lhs->sort, n->rhs->sort, force_math_int, &common, err, err_cap))
                return 0;
            if (common.kind == DX_SORT_LIT_INT)
                common = force_math_int
                             ? (DxSort){ .kind = DX_SORT_INT }
                             : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
            resolve_lit_sort(n->lhs, common);
            resolve_lit_sort(n->rhs, common);
            n->sort = (DxSort){ .kind = DX_SORT_BOOL };
            return 1;
        }
        if ((n->op >= DOP_BOR && n->op <= DOP_SHR) &&
            (n->lhs->sort.kind == DX_SORT_INT || n->rhs->sort.kind == DX_SORT_INT)) {
            snprintf(err, err_cap, "bitwise/shift operators are not supported on unbounded Int");
            return 0;
        }
        {
            DxSort common;
            if (!unify_int_sorts(n->lhs->sort, n->rhs->sort, force_math_int, &common, err, err_cap))
                return 0;
            if (common.kind != DX_SORT_LIT_INT) {
                resolve_lit_sort(n->lhs, common);
                resolve_lit_sort(n->rhs, common);
            }
            n->sort = common;
            return 1;
        }
    }
    return 0;
}

int dx_parse_and_check_v2(Arena *arena, const MirModule *mod, const char *expr,
                          const DxVar *vars, uint32_t var_count,
                          int force_math_int, int enforce_cap, int require_bool,
                          int contract_v2_ensures,
                          DxNode **out, uint32_t *node_count_out,
                          int *escalated_out, char *err_buf, size_t err_cap) {
    if (escalated_out) *escalated_out = 0;
    if (node_count_out) *node_count_out = 0;
    DxParser dp = {
        .arena = arena, .mod = mod, .p = expr,
        .vars = vars, .var_count = var_count,
        .force_math_int = force_math_int,
        .contract_v2_ensures = contract_v2_ensures
    };
    DxNode *n = dx_parse_or(&dp);
    dx_skip_ws(&dp);
    if (!dp.failed && *dp.p != '\0') dx_fail(&dp, "trailing tokens in expression");
    if (dp.failed) {
        snprintf(err_buf, err_cap, "%s", dp.err);
        return 0;
    }
    if (!dx_typecheck(n, force_math_int, err_buf, err_cap)) return 0;
    if (require_bool && n->sort.kind != DX_SORT_BOOL) {
        snprintf(err_buf, err_cap, "contract/delta expression must be boolean");
        return 0;
    }
    if (node_count_out) *node_count_out = dp.nodes;
    if (enforce_cap && dp.nodes > WKY_DELTA_MAX_NODES) {
        if (escalated_out) *escalated_out = 1;
        snprintf(err_buf, err_cap,
                 "FULL_SPEC_REWRITE_AUDIT: delta expression uses %u nodes (cap is %u)",
                 dp.nodes, WKY_DELTA_MAX_NODES);
        return 0;
    }
    *out = n;
    return 1;
}

int dx_parse_and_check(Arena *arena, const MirModule *mod, const char *expr,
                       const DxVar *vars, uint32_t var_count,
                       int force_math_int, int enforce_cap, int require_bool,
                       DxNode **out, uint32_t *node_count_out,
                       int *escalated_out, char *err_buf, size_t err_cap) {
    return dx_parse_and_check_v2(arena, mod, expr, vars, var_count,
                                 force_math_int, enforce_cap, require_bool, 0,
                                 out, node_count_out, escalated_out, err_buf, err_cap);
}

void dx_collect_fields(Arena *arena, const DxNode *n,
                       DxVar *out_vars, uint32_t *count, uint32_t max) {
    if (!n) return;
    if (n->kind == DX_FIELD && n->flat_sym) {
        for (uint32_t i = 0; i < *count; ++i)
            if (!strcmp(out_vars[i].name, n->flat_sym)) return;
        if (*count < max) {
            out_vars[*count] = (DxVar){
                .name = arena_strdup(arena, n->flat_sym),
                .sort = n->sort,
                .mir_type = n->mir_type
            };
            (*count)++;
        }
        return;
    }
    if (n->kind == DX_VAR && n->is_post && n->name) {
        for (uint32_t i = 0; i < *count; ++i)
            if (!strcmp(out_vars[i].name, n->name)) return;
        if (*count < max) {
            out_vars[*count] = (DxVar){
                .name = arena_strdup(arena, n->name),
                .sort = n->sort,
                .mir_type = n->mir_type
            };
            (*count)++;
        }
        return;
    }
    dx_collect_fields(arena, n->cond, out_vars, count, max);
    dx_collect_fields(arena, n->lhs, out_vars, count, max);
    dx_collect_fields(arena, n->rhs, out_vars, count, max);
}

int dx_has_post(const DxNode *n) {
    if (!n) return 0;
    if (n->is_post) return 1;
    return dx_has_post(n->cond) || dx_has_post(n->lhs) || dx_has_post(n->rhs);
}

static const DxNode *find_subst(const char *name, const DxSubst *substs, uint32_t count) {
    for (uint32_t i = 0; i < count; ++i) {
        if (!strcmp(substs[i].name, name)) return substs[i].expr;
    }
    return NULL;
}

static DxSort effective_sort(const DxNode *n) {
    if (n->sort.kind == DX_SORT_LIT_INT)
        return (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
    return n->sort;
}

void dx_emit_smt_as(FILE *f, const DxNode *n, DxSort target, const char *var_prefix,
                    const DxSubst *substs, uint32_t subst_count) {
    if (!n) { fputs("false", f); return; }
    DxSort src = effective_sort(n);
    if (n->sort.kind == DX_SORT_LIT_INT) {
        if (target.kind == DX_SORT_INT) {
            fprintf(f, "%llu", (unsigned long long)n->uval);
        } else if (target.kind == DX_SORT_BV) {
            if (n->kind == DX_INT) {
                fprintf(f, "(_ bv%llu %u)", (unsigned long long)n->uval, target.width);
            } else {
                DxNode tmp = *n;
                tmp.sort = target;
                dx_emit_smt(f, &tmp, var_prefix, substs, subst_count);
            }
        } else {
            dx_emit_smt(f, n, var_prefix, substs, subst_count);
        }
        return;
    }
    if (target.kind == DX_SORT_BV && src.kind == DX_SORT_BV && target.width > src.width) {
        uint32_t diff = target.width - src.width;
        fprintf(f, "((_ %s %u) ", src.is_signed ? "sign_extend" : "zero_extend", diff);
        dx_emit_smt(f, n, var_prefix, substs, subst_count);
        fputc(')', f);
        return;
    }
    dx_emit_smt(f, n, var_prefix, substs, subst_count);
}

void dx_emit_smt_measure66(FILE *f, const DxNode *n, const char *var_prefix,
                           const DxSubst *substs, uint32_t subst_count) {
    if (!n) { fputs("(_ bv0 66)", f); return; }
    if (n->kind == DX_INT) {
        fprintf(f, "(_ bv%llu 66)", (unsigned long long)n->uval);
        return;
    }
    if (n->kind == DX_ITE) {
        fputs("(ite ", f);
        dx_emit_smt(f, n->cond, var_prefix, substs, subst_count);
        fputc(' ', f);
        dx_emit_smt_measure66(f, n->lhs, var_prefix, substs, subst_count);
        fputc(' ', f);
        dx_emit_smt_measure66(f, n->rhs, var_prefix, substs, subst_count);
        fputc(')', f);
        return;
    }
    if (n->kind == DX_UNOP && n->op == DOP_NEG) {
        fputs("(bvneg ", f);
        dx_emit_smt_measure66(f, n->lhs, var_prefix, substs, subst_count);
        fputc(')', f);
        return;
    }
    if (n->kind == DX_BINOP && (n->op == DOP_ADD || n->op == DOP_SUB)) {
        fprintf(f, "(%s ", n->op == DOP_ADD ? "bvadd" : "bvsub");
        dx_emit_smt_measure66(f, n->lhs, var_prefix, substs, subst_count);
        fputc(' ', f);
        dx_emit_smt_measure66(f, n->rhs, var_prefix, substs, subst_count);
        fputc(')', f);
        return;
    }
    DxSort s = effective_sort(n);
    if (s.kind == DX_SORT_BV && s.width > 0 && s.width < 66) {
        uint32_t diff = 66u - s.width;
        fprintf(f, "((_ %s %u) ", s.is_signed ? "sign_extend" : "zero_extend", diff);
        dx_emit_smt(f, n, var_prefix, substs, subst_count);
        fputc(')', f);
        return;
    }
    dx_emit_smt(f, n, var_prefix, substs, subst_count);
}

void dx_collect_all_refs(const DxNode *n, const char **out_names,
                         uint32_t *count, uint32_t max) {
    if (!n) return;
    if (n->kind == DX_VAR && !n->is_raw_smt && n->name) {
        for (uint32_t i = 0; i < *count; ++i)
            if (!strcmp(out_names[i], n->name)) return;
        if (*count < max) out_names[(*count)++] = n->name;
        return;
    }
    if (n->kind == DX_FIELD && n->flat_sym) {
        for (uint32_t i = 0; i < *count; ++i)
            if (!strcmp(out_names[i], n->flat_sym)) return;
        if (*count < max) out_names[(*count)++] = n->flat_sym;
        return;
    }
    dx_collect_all_refs(n->cond, out_names, count, max);
    dx_collect_all_refs(n->lhs, out_names, count, max);
    dx_collect_all_refs(n->rhs, out_names, count, max);
}

void dx_emit_smt(FILE *f, const DxNode *n, const char *var_prefix,
                 const DxSubst *substs, uint32_t subst_count) {
    if (!n) { fputs("false", f); return; }
    const char *pfx = var_prefix ? var_prefix : "v_";
    switch (n->kind) {
    case DX_BOOL:
        fputs(n->uval ? "true" : "false", f);
        break;
    case DX_INT: {
        DxSort s = effective_sort(n);
        if (s.kind == DX_SORT_INT)
            fprintf(f, "%llu", (unsigned long long)n->uval);
        else
            fprintf(f, "(_ bv%llu %u)", (unsigned long long)n->uval, s.width);
        break;
    }
    case DX_VAR: {
        if (n->is_raw_smt) {
            fputs(n->name, f);
            break;
        }
        const DxNode *sub = find_subst(n->name, substs, subst_count);
        if (sub) {
            if (n->mir_type && (n->mir_type->kind == MIR_TY_ARRAY ||
                                n->mir_type->kind == MIR_TY_VEC ||
                                n->mir_type->kind == MIR_TY_VIEW_SLICE))
                fputs(sub->name, f);
            else
                dx_emit_smt_as(f, sub, effective_sort(n), var_prefix, NULL, 0);
        } else {
            fprintf(f, "%s%s", pfx, n->name);
        }
        break;
    }
    case DX_INDEX: {
        DxSort idx_s = (n->rhs->sort.kind == DX_SORT_INT)
                           ? (DxSort){ .kind = DX_SORT_INT }
                           : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
        const DxNode *arr_sub = (n->lhs && n->lhs->kind == DX_VAR && !n->lhs->is_raw_smt)
                                    ? find_subst(n->lhs->name, substs, subst_count) : NULL;
        if (arr_sub && arr_sub->arr_elems && arr_sub->arr_len > 0) {
            if (n->rhs->kind == DX_INT && n->rhs->uval < arr_sub->arr_len) {
                fputs(arr_sub->arr_elems[n->rhs->uval], f);
                break;
            }
            char *ibuf = NULL; size_t isz = 0;
            FILE *imf = open_memstream(&ibuf, &isz);
            dx_emit_smt_as(imf, n->rhs, idx_s, var_prefix, substs, subst_count);
            fclose(imf);
            for (uint64_t k = 0; k + 1 < arr_sub->arr_len; ++k) {
                if (idx_s.kind == DX_SORT_INT)
                    fprintf(f, "(ite (= %s %llu) %s ", ibuf, (unsigned long long)k, arr_sub->arr_elems[k]);
                else
                    fprintf(f, "(ite (= %s (_ bv%llu 64)) %s ", ibuf, (unsigned long long)k, arr_sub->arr_elems[k]);
            }
            fputs(arr_sub->arr_elems[arr_sub->arr_len - 1], f);
            for (uint64_t k = 0; k + 1 < arr_sub->arr_len; ++k) fputc(')', f);
            free(ibuf);
            break;
        }
        fputs("(select ", f);
        dx_emit_smt(f, n->lhs, var_prefix, substs, subst_count);
        fputc(' ', f);
        dx_emit_smt_as(f, n->rhs, idx_s, var_prefix, substs, subst_count);
        fputc(')', f);
        break;
    }
    case DX_FIELD: {
        if (n->flat_sym) {
            const DxNode *sub = find_subst(n->flat_sym, substs, subst_count);
            if (sub) {
                dx_emit_smt_as(f, sub, effective_sort(n), var_prefix, NULL, 0);
                break;
            }
        }
        fprintf(f, "%s%s", pfx, n->flat_sym ? n->flat_sym : "field");
        break;
    }
    case DX_ITE: {
        DxSort s = effective_sort(n);
        fputs("(ite ", f);
        dx_emit_smt(f, n->cond, var_prefix, substs, subst_count);
        fputc(' ', f);
        if (s.kind == DX_SORT_BOOL) dx_emit_smt(f, n->lhs, var_prefix, substs, subst_count);
        else dx_emit_smt_as(f, n->lhs, s, var_prefix, substs, subst_count);
        fputc(' ', f);
        if (s.kind == DX_SORT_BOOL) dx_emit_smt(f, n->rhs, var_prefix, substs, subst_count);
        else dx_emit_smt_as(f, n->rhs, s, var_prefix, substs, subst_count);
        fputc(')', f);
        break;
    }
    case DX_UNOP: {
        DxSort s = effective_sort(n);
        if (n->op == DOP_NOT) {
            fputs("(not ", f);
            dx_emit_smt(f, n->lhs, var_prefix, substs, subst_count);
            fputc(')', f);
        } else if (n->op == DOP_BNOT) {
            fputs("(bvnot ", f);
            dx_emit_smt_as(f, n->lhs, s, var_prefix, substs, subst_count);
            fputc(')', f);
        } else {
            fputs(s.kind == DX_SORT_INT ? "(- " : "(bvneg ", f);
            dx_emit_smt_as(f, n->lhs, s, var_prefix, substs, subst_count);
            fputc(')', f);
        }
        break;
    }
    case DX_BINOP: {
        if (n->op == DOP_OR || n->op == DOP_AND) {
            fprintf(f, "(%s ", n->op == DOP_OR ? "or" : "and");
            dx_emit_smt(f, n->lhs, var_prefix, substs, subst_count);
            fputc(' ', f);
            dx_emit_smt(f, n->rhs, var_prefix, substs, subst_count);
            fputc(')', f);
            break;
        }
        if ((n->op == DOP_EQ || n->op == DOP_NE) &&
            n->lhs->sort.kind == DX_SORT_BOOL && n->rhs->sort.kind == DX_SORT_BOOL) {
            fprintf(f, "(%s ", n->op == DOP_EQ ? "=" : "distinct");
            dx_emit_smt(f, n->lhs, var_prefix, substs, subst_count);
            fputc(' ', f);
            dx_emit_smt(f, n->rhs, var_prefix, substs, subst_count);
            fputc(')', f);
            break;
        }
        DxSort ls = effective_sort(n->lhs), rs = effective_sort(n->rhs);
        DxSort cs = effective_sort(n);
        if (n->op >= DOP_EQ && n->op <= DOP_GE) {
            if (n->lhs->sort.kind == DX_SORT_LIT_INT) cs = rs;
            else if (n->rhs->sort.kind == DX_SORT_LIT_INT) cs = ls;
            else if (ls.kind == DX_SORT_BV && rs.kind == DX_SORT_BV)
                cs = ls.width >= rs.width ? ls : rs;
            else cs = ls;
        }
        int is_int = (cs.kind == DX_SORT_INT);
        int is_sgn = (cs.kind == DX_SORT_BV && cs.is_signed);
        const char *op = "=";
        switch (n->op) {
        case DOP_EQ:   op = "="; break;
        case DOP_NE:   op = "distinct"; break;
        case DOP_LT:   op = is_int ? "<"   : (is_sgn ? "bvslt" : "bvult"); break;
        case DOP_LE:   op = is_int ? "<="  : (is_sgn ? "bvsle" : "bvule"); break;
        case DOP_GT:   op = is_int ? ">"   : (is_sgn ? "bvsgt" : "bvugt"); break;
        case DOP_GE:   op = is_int ? ">="  : (is_sgn ? "bvsge" : "bvuge"); break;
        case DOP_BOR:  op = "bvor"; break;
        case DOP_BXOR: op = "bvxor"; break;
        case DOP_BAND: op = "bvand"; break;
        case DOP_SHL:  op = "bvshl"; break;
        case DOP_SHR:  op = is_sgn ? "bvashr" : "bvlshr"; break;
        case DOP_ADD:  op = is_int ? "+"   : "bvadd"; break;
        case DOP_SUB:  op = is_int ? "-"   : "bvsub"; break;
        case DOP_MUL:  op = is_int ? "*"   : "bvmul"; break;
        case DOP_DIV:  op = is_int ? "div" : (is_sgn ? "bvsdiv" : "bvudiv"); break;
        case DOP_MOD:  op = is_int ? "mod" : (is_sgn ? "bvsrem" : "bvurem"); break;
        default: break;
        }
        fprintf(f, "(%s ", op);
        dx_emit_smt_as(f, n->lhs, cs, var_prefix, substs, subst_count);
        fputc(' ', f);
        dx_emit_smt_as(f, n->rhs, cs, var_prefix, substs, subst_count);
        fputc(')', f);
        break;
    }
    }
}

WkyZ3Status wky_z3_check_smt(const char *smt_source,
                             char *counterexample, size_t ce_cap,
                             char *err_buf, size_t err_cap) {
    char smt_path[] = "/tmp/wky_smt_XXXXXX";
    int fd = mkstemp(smt_path);
    if (fd < 0) {
        snprintf(err_buf, err_cap, "cannot create temp SMT file: %s", strerror(errno));
        return WKY_Z3_ERROR;
    }
    size_t slen = strlen(smt_source);
    size_t written = 0;
    while (written < slen) {
        ssize_t w = write(fd, smt_source + written, slen - written);
        if (w < 0) {
            if (errno == EINTR) continue;
            close(fd);
            unlink(smt_path);
            snprintf(err_buf, err_cap, "failed writing SMT query: %s", strerror(errno));
            return WKY_Z3_ERROR;
        }
        written += (size_t)w;
    }
    close(fd);

    int pipefd[2];
    if (pipe(pipefd) != 0) {
        unlink(smt_path);
        snprintf(err_buf, err_cap, "pipe failed: %s", strerror(errno));
        return WKY_Z3_ERROR;
    }
    posix_spawn_file_actions_t fa;
    posix_spawn_file_actions_init(&fa);
    posix_spawn_file_actions_adddup2(&fa, pipefd[1], STDOUT_FILENO);
    posix_spawn_file_actions_adddup2(&fa, pipefd[1], STDERR_FILENO);
    posix_spawn_file_actions_addclose(&fa, pipefd[0]);
    posix_spawn_file_actions_addclose(&fa, pipefd[1]);
    char *argv[] = { "z3", "-T:10", "-smt2", smt_path, NULL };
    pid_t pid;
    int sr = posix_spawnp(&pid, "z3", &fa, NULL, argv, environ);
    posix_spawn_file_actions_destroy(&fa);
    close(pipefd[1]);
    if (sr != 0) {
        close(pipefd[0]);
        unlink(smt_path);
        snprintf(err_buf, err_cap, "failed to launch z3 SMT solver: %s (fail-closed)", strerror(sr));
        return WKY_Z3_ERROR;
    }
    char out[4096];
    size_t total = 0;
    ssize_t n;
    while (total + 1 < sizeof(out) && (n = read(pipefd[0], out + total, sizeof(out) - 1 - total)) > 0)
        total += (size_t)n;
    out[total] = '\0';
    close(pipefd[0]);
    int status = 0;
    while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
    unlink(smt_path);

    if (!strncmp(out, "unsat", 5) &&
        (out[5] == '\n' || out[5] == '\r' || out[5] == '\0' || out[5] == ' '))
        return WKY_Z3_UNSAT;
    if (!strncmp(out, "sat", 3) &&
        (out[3] == '\n' || out[3] == '\r' || out[3] == '\0' || out[3] == ' ')) {
        if (counterexample && ce_cap) {
            size_t j = 0;
            for (size_t i = 0; i < total && j + 1 < ce_cap; ++i) {
                char ch = (out[i] == '\n' || out[i] == '\r') ? ' ' : out[i];
                if (ch == ' ' && j > 0 && counterexample[j - 1] == ' ') continue;
                counterexample[j++] = ch;
            }
            counterexample[j] = '\0';
        }
        return WKY_Z3_SAT;
    }
    snprintf(err_buf, err_cap, "z3 did not return unsat/sat (fail-closed): %.200s", out);
    return WKY_Z3_ERROR;
}

static char *dx_smt_to_arena(Arena *arena, const DxNode *n, const char *var_prefix,
                             const DxSubst *substs, uint32_t subst_count,
                             const DxSort *as_sort) {
    char *buf = NULL;
    size_t sz = 0;
    FILE *f = open_memstream(&buf, &sz);
    if (!f) return arena_strdup(arena, "false");
    if (as_sort) dx_emit_smt_as(f, n, *as_sort, var_prefix, substs, subst_count);
    else dx_emit_smt(f, n, var_prefix, substs, subst_count);
    fclose(f);
    char *out = arena_strdup(arena, buf ? buf : "false");
    free(buf);
    return out;
}

static char *dx_fmt_arena(Arena *arena, const char *fmt, ...) {
    char stack[512];
    va_list ap, ap2;
    va_start(ap, fmt);
    va_copy(ap2, ap);
    int n = vsnprintf(stack, sizeof(stack), fmt, ap);
    va_end(ap);
    if (n < 0) { va_end(ap2); return arena_strdup(arena, ""); }
    if ((size_t)n < sizeof(stack)) { va_end(ap2); return arena_strdup(arena, stack); }
    char *buf = arena_alloc(arena, (size_t)n + 1);
    vsnprintf(buf, (size_t)n + 1, fmt, ap2);
    va_end(ap2);
    return buf;
}

static void dx_push_def(Arena *arena, DxDefinedOb **arr, uint32_t *cnt, uint32_t *cap,
                        const char *pred, const char *kind, const char *desc, const char *guard) {
    const char *eff_g = (guard && guard[0]) ? guard : "true";
    for (uint32_t i = 0; i < *cnt; ++i) {
        if (!strcmp((*arr)[i].smt_pred, pred) && !strcmp((*arr)[i].guard_smt, eff_g) &&
            !strcmp((*arr)[i].kind, kind))
            return;
    }
    if (*cnt == *cap) {
        uint32_t nc = *cap ? *cap * 2 : 8;
        DxDefinedOb *g = arena_alloc(arena, sizeof(*g) * nc);
        if (*cnt) memcpy(g, *arr, sizeof(*g) * (*cnt));
        *arr = g;
        *cap = nc;
    }
    (*arr)[(*cnt)++] = (DxDefinedOb){
        .smt_pred = pred, .kind = kind, .desc = desc,
        .guard_smt = eff_g
    };
}

static void dx_walk_definedness(Arena *arena, const DxNode *n,
                                const char *var_prefix,
                                const DxSubst *substs, uint32_t subst_count,
                                const char *guard,
                                DxDefinedOb **arr, uint32_t *cnt, uint32_t *cap) {
    if (!n) return;
    if (n->kind == DX_ITE) {
        dx_walk_definedness(arena, n->cond, var_prefix, substs, subst_count, guard, arr, cnt, cap);
        char *cs = dx_smt_to_arena(arena, n->cond, var_prefix, substs, subst_count, NULL);
        char *tg = (!strcmp(guard, "true")) ? cs : dx_fmt_arena(arena, "(and %s %s)", guard, cs);
        char *ncs = dx_fmt_arena(arena, "(not %s)", cs);
        char *eg = (!strcmp(guard, "true")) ? ncs : dx_fmt_arena(arena, "(and %s %s)", guard, ncs);
        dx_walk_definedness(arena, n->lhs, var_prefix, substs, subst_count, tg, arr, cnt, cap);
        dx_walk_definedness(arena, n->rhs, var_prefix, substs, subst_count, eg, arr, cnt, cap);
        return;
    }
    if (n->kind == DX_BINOP && n->op == DOP_AND) {
        dx_walk_definedness(arena, n->lhs, var_prefix, substs, subst_count, guard, arr, cnt, cap);
        char *ls = dx_smt_to_arena(arena, n->lhs, var_prefix, substs, subst_count, NULL);
        char *rg = (!strcmp(guard, "true")) ? ls : dx_fmt_arena(arena, "(and %s %s)", guard, ls);
        dx_walk_definedness(arena, n->rhs, var_prefix, substs, subst_count, rg, arr, cnt, cap);
        return;
    }
    if (n->kind == DX_BINOP && n->op == DOP_OR) {
        dx_walk_definedness(arena, n->lhs, var_prefix, substs, subst_count, guard, arr, cnt, cap);
        char *ls = dx_smt_to_arena(arena, n->lhs, var_prefix, substs, subst_count, NULL);
        char *n_ls = dx_fmt_arena(arena, "(not %s)", ls);
        char *rg = (!strcmp(guard, "true")) ? n_ls : dx_fmt_arena(arena, "(and %s %s)", guard, n_ls);
        dx_walk_definedness(arena, n->rhs, var_prefix, substs, subst_count, rg, arr, cnt, cap);
        return;
    }
    if (n->lhs) dx_walk_definedness(arena, n->lhs, var_prefix, substs, subst_count, guard, arr, cnt, cap);
    if (n->rhs) dx_walk_definedness(arena, n->rhs, var_prefix, substs, subst_count, guard, arr, cnt, cap);

    if (n->kind == DX_BINOP && (n->op == DOP_DIV || n->op == DOP_MOD)) {
        DxSort cs = effective_sort(n);
        if (cs.kind == DX_SORT_INT) {
            char *rs = dx_smt_to_arena(arena, n->rhs, var_prefix, substs, subst_count, &cs);
            dx_push_def(arena, arr, cnt, cap,
                        dx_fmt_arena(arena, "(distinct %s 0)", rs),
                        "div0", "division/modulo divisor in specification may be zero", guard);
        } else if (cs.kind == DX_SORT_BV) {
            uint32_t w = cs.width ? cs.width : 64u;
            char *rs = dx_smt_to_arena(arena, n->rhs, var_prefix, substs, subst_count, &cs);
            dx_push_def(arena, arr, cnt, cap,
                        dx_fmt_arena(arena, "(distinct %s (_ bv0 %u))", rs, w),
                        "div0", "division/modulo divisor in specification may be zero", guard);
            if (cs.is_signed) {
                char *ls = dx_smt_to_arena(arena, n->lhs, var_prefix, substs, subst_count, &cs);
                uint64_t imin = (w >= 64u) ? (1ULL << 63) : (1ULL << (w - 1u));
                uint64_t neg1 = (w >= 64u) ? ~0ULL : ((1ULL << w) - 1ULL);
                dx_push_def(arena, arr, cnt, cap,
                            dx_fmt_arena(arena, "(not (and (= %s (_ bv%llu %u)) (= %s (_ bv%llu %u))))",
                                         ls, (unsigned long long)imin, w,
                                         rs, (unsigned long long)neg1, w),
                            "div0", "signed INT_MIN / -1 or INT_MIN % -1 in specification may overflow", guard);
            }
        }
    } else if (n->kind == DX_BINOP && (n->op == DOP_SHL || n->op == DOP_SHR)) {
        DxSort ls = effective_sort(n->lhs);
        DxSort rs = effective_sort(n->rhs);
        uint32_t w = (ls.kind == DX_SORT_BV && ls.width) ? ls.width : 64u;
        if (rs.kind == DX_SORT_INT) {
            char *rs_s = dx_smt_to_arena(arena, n->rhs, var_prefix, substs, subst_count, &rs);
            dx_push_def(arena, arr, cnt, cap,
                        dx_fmt_arena(arena, "(and (<= 0 %s) (< %s %u))", rs_s, rs_s, w),
                        "shift", "shift count in specification may be out of range", guard);
        } else if (rs.kind == DX_SORT_BV) {
            uint32_t rw = rs.width ? rs.width : 64u;
            DxSort target = (ls.kind == DX_SORT_BV && ls.width > rw) ? ls : rs;
            uint32_t tw = target.width ? target.width : 64u;
            char *rs_s = dx_smt_to_arena(arena, n->rhs, var_prefix, substs, subst_count, &target);
            dx_push_def(arena, arr, cnt, cap,
                        dx_fmt_arena(arena, "(bvult %s (_ bv%u %u))", rs_s, w, tw),
                        "shift", "shift count in specification may be >= bit width", guard);
        }
    } else if (n->kind == DX_INDEX) {
        if (n->lhs && n->lhs->mir_type &&
            n->lhs->mir_type->kind == MIR_TY_ARRAY && n->lhs->mir_type->array_len > 0) {
            uint64_t len = n->lhs->mir_type->array_len;
            DxSort is = effective_sort(n->rhs);
            if (is.kind == DX_SORT_INT) {
                char *is_s = dx_smt_to_arena(arena, n->rhs, var_prefix, substs, subst_count, &is);
                dx_push_def(arena, arr, cnt, cap,
                            dx_fmt_arena(arena, "(and (<= 0 %s) (< %s %llu))",
                                         is_s, is_s, (unsigned long long)len),
                            "bounds", "array index in specification may be out of bounds", guard);
            } else {
                DxSort idx64 = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
                char *is_s = dx_smt_to_arena(arena, n->rhs, var_prefix, substs, subst_count, &idx64);
                dx_push_def(arena, arr, cnt, cap,
                            dx_fmt_arena(arena, "(bvult %s (_ bv%llu 64))",
                                         is_s, (unsigned long long)len),
                            "bounds", "array index in specification may be out of bounds", guard);
            }
        }
    }
}

int dx_collect_definedness(Arena *arena, const DxNode *n,
                           const char *var_prefix,
                           const DxSubst *substs, uint32_t subst_count,
                           const char *guard_smt,
                           DxDefinedOb **obs_out, uint32_t *count_out) {
    DxDefinedOb *arr = NULL;
    uint32_t cnt = 0, cap = 0;
    dx_walk_definedness(arena, n, var_prefix, substs, subst_count,
                        (guard_smt && guard_smt[0]) ? guard_smt : "true",
                        &arr, &cnt, &cap);
    if (obs_out) *obs_out = arr;
    if (count_out) *count_out = cnt;
    return 1;
}

int dx_compile_func_contracts(Arena *arena, const MirModule *mod, MirFunc *fn,
                              int force_math_int, char *err_buf, size_t err_cap) {
    if (!fn) return 1;
    int mode = force_math_int ? 1 : 0;
    if (fn->contracts_ast_mode == mode) return 1;
    uint32_t pc = fn->param_count;
    DxVar *pvars = pc ? arena_alloc(arena, sizeof(*pvars) * pc) : NULL;
    uint32_t dx_pc = 0;
    for (uint32_t i = 0; i < pc; ++i) {
        DxSort s;
        if (!dx_sort_from_mir_type(fn->params[i].type, force_math_int, &s)) continue;
        pvars[dx_pc++] = (DxVar){
            .name = fn->params[i].name,
            .sort = s,
            .mir_type = fn->params[i].type,
            .is_mut_param = (fn->params[i].mode == MIR_MODE_MUT || fn->params[i].mode == MIR_MODE_OUT)
        };
    }
    DxSort ret_sort = force_math_int
                          ? (DxSort){ .kind = DX_SORT_INT }
                          : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
    if (fn->ret_type && fn->ret_type->kind != MIR_TY_VOID)
        (void)dx_sort_from_mir_type(fn->ret_type, force_math_int, &ret_sort);
    DxVar *qvars = arena_alloc(arena, sizeof(*qvars) * (dx_pc + 1u));
    if (dx_pc) memcpy(qvars, pvars, sizeof(*qvars) * dx_pc);
    qvars[dx_pc] = (DxVar){ .name = "ret", .sort = ret_sort, .mir_type = fn->ret_type };

    DxNode *req_n = NULL, *ens_n = NULL, *ok_n = NULL, *err_n = NULL;
    int esc = 0;
    int v2 = fn->assurance.is_contract_v2;
    if (fn->requires_expr && fn->requires_expr[0] &&
        !dx_parse_and_check_v2(arena, mod, fn->requires_expr, pvars, dx_pc,
                               force_math_int, 0, 1, 0, &req_n, NULL, &esc, err_buf, err_cap))
        return 0;
    if (fn->ensures_expr && fn->ensures_expr[0] &&
        !dx_parse_and_check_v2(arena, mod, fn->ensures_expr, qvars, dx_pc + 1u,
                               force_math_int, 0, 1, v2, &ens_n, NULL, &esc, err_buf, err_cap))
        return 0;
    if (fn->ensures_ok_expr && fn->ensures_ok_expr[0] &&
        !dx_parse_and_check_v2(arena, mod, fn->ensures_ok_expr, qvars, dx_pc + 1u,
                               force_math_int, 0, 1, v2, &ok_n, NULL, &esc, err_buf, err_cap))
        return 0;
    if (fn->ensures_err_expr && fn->ensures_err_expr[0] &&
        !dx_parse_and_check_v2(arena, mod, fn->ensures_err_expr, qvars, dx_pc + 1u,
                               force_math_int, 0, 1, v2, &err_n, NULL, &esc, err_buf, err_cap))
        return 0;
    fn->req_ast = req_n;
    fn->ens_ast = ens_n;
    fn->ens_ok_ast = ok_n;
    fn->ens_err_ast = err_n;
    fn->contracts_ast_mode = mode;
    return 1;
}
