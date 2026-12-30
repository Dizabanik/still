#include "delta_expr_internal.h"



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
    if (ty->kind == MIR_TY_SEQ && ty->inner) {
        DxSort es = { .kind = DX_SORT_BV, .width = 32, .is_signed = 1 };
        (void)dx_sort_from_mir_type(ty->inner, force_math_int, &es);
        *out = (DxSort){ .kind = DX_SORT_SEQ, .width = es.width ? es.width : 64u, .is_signed = es.is_signed };
        return 1;
    }
    uint32_t width = 0;
    int is_signed = 0;
    switch (ty->kind) {
    case MIR_TY_I8:   width = 8;  is_signed = 1; break;
    case MIR_TY_I16:  width = 16; is_signed = 1; break;
    case MIR_TY_I32:  width = 32; is_signed = 1; break;
    case MIR_TY_I64:  width = 64; is_signed = 1; break;
    case MIR_TY_I128: width = 128; is_signed = 1; break;
    case MIR_TY_U8:   width = 8;  is_signed = 0; break;
    case MIR_TY_U16:  width = 16; is_signed = 0; break;
    case MIR_TY_U32:  width = 32; is_signed = 0; break;
    case MIR_TY_U64:  width = 64; is_signed = 0; break;
    case MIR_TY_U128: width = 128; is_signed = 0; break;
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
        if (ty->kind == MIR_TY_ENUM) {
            *out = force_math_int
                       ? (DxSort){ .kind = DX_SORT_INT }
                       : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
            return 1;
        }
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
    } else if (s.kind == DX_SORT_FLOAT) {
        const DxFloatTheoryOps *ft = dx_get_float_theory();
        if (ft && ft->emit_sort && ft->emit_sort(f, s.width ? s.width : 64u))
            return;
        fprintf(f, "(_ BitVec %u)", s.width ? s.width : 64u);
    } else {
        fprintf(f, "(_ BitVec %u)", s.width ? s.width : 64u);
    }
}


void dx_fail(DxParser *dp, const char *msg) {
    if (!dp->failed) {
        dp->failed = 1;
        snprintf(dp->err, sizeof(dp->err), "%s", msg);
    }
}

void dx_skip_ws(DxParser *dp) {
    while (*dp->p && isspace((unsigned char)*dp->p)) dp->p++;
}

int dx_match(DxParser *dp, const char *tok) {
    dx_skip_ws(dp);
    size_t n = strlen(tok);
    if (!strncmp(dp->p, tok, n)) {
        if (n == 1) {
            char nx = dp->p[1];
            if ((tok[0] == '&' && nx == '&') || (tok[0] == '|' && nx == '|') ||
                (tok[0] == '.' && nx == '.') ||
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

DxNode *dx_new(DxParser *dp, DxKind k) {
    dp->nodes++;
    DxNode *n = arena_alloc(dp->arena, sizeof(*n));
    memset(n, 0, sizeof(*n));
    n->kind = k;
    return n;
}

const DxVar *find_var(const DxParser *dp, const char *name) {
    for (uint32_t i = 0; i < dp->var_count; ++i) {
        if (!strcmp(dp->vars[i].name, name)) return &dp->vars[i];
    }
    return NULL;
}

const MirType *resolve_field_type(const MirModule *mod, const MirType *base,
                                         const char *field) {
    if (!mod || !base || !field) return NULL;
    if (base->kind == MIR_TY_VIEW_REF || base->kind == MIR_TY_OWNER) base = base->inner;
    if (!base) return NULL;
    if ((base->kind == MIR_TY_VIEW_SLICE || base->kind == MIR_TY_STRIDE || base->kind == MIR_TY_VEC) &&
        !strcmp(field, "len")) {
        return mir_type_prim((MirModule *)mod, MIR_TY_I64);
    }
    if (base->kind != MIR_TY_STRUCT) return NULL;
    const MirStruct *st = mir_find_struct(mod, base->name);
    if (!st) return NULL;
    for (uint32_t i = 0; i < st->field_count; ++i) {
        if (!strcmp(st->fields[i].name, field)) return st->fields[i].type;
    }
    return NULL;
}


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
        if (n->has_uval_hi) return 0;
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
        if (w > 64u) return 0;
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
        if (n->lhs->sort.kind == DX_SORT_LIT_INT || n->rhs->sort.kind == DX_SORT_LIT_INT)
            return 0;
        DxSort cs = n->lhs->sort;
        if (cs.kind == DX_SORT_INT) return 0;
        uint32_t w = (cs.kind == DX_SORT_BV && cs.width) ? cs.width : 64u;
        if (w > 64u) return 0;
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
    if (dp->nodes > 65536u) {
        dx_fail(dp, "spec fn expansion exceeded 65536-node limit; simplify or use a proof fn lemma");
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
                if (in->has_int_imm_hi) {
                    c->uval = v;
                    c->uval_hi = in->int_imm_hi;
                    c->has_uval_hi = 1;
                } else {
                    if (ds.kind == DX_SORT_BV && ds.width < 64u) v &= dx_mask_width(ds.width);
                    c->uval = v;
                }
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
            } else if (sv->kind == DX_INT && sv->sort.kind == DX_SORT_BV &&
                       (ds.kind == DX_SORT_BV || ds.kind == DX_SORT_INT)) {
                unsigned __int128 raw = sv->has_uval_hi
                    ? ((((unsigned __int128)sv->uval_hi) << 64) | (unsigned __int128)sv->uval)
                    : (unsigned __int128)sv->uval;
                int src_neg = (sv->sort.is_signed && sv->sort.width > 0 && sv->sort.width <= 128u &&
                               ((raw >> (sv->sort.width - 1u)) & 1u) != 0);
                if (src_neg && ds.kind == DX_SORT_BV && !ds.is_signed) {
                    dx_fail(dp, "spec fn casts negative constant to unsigned type");
                    return NULL;
                }
                if (src_neg && ds.kind == DX_SORT_BV && ds.width < sv->sort.width) {
                    unsigned __int128 smask = (sv->sort.width >= 128u) ? ~((unsigned __int128)0)
                                              : ((((unsigned __int128)1) << sv->sort.width) - 1u);
                    unsigned __int128 mag = ((~raw) + 1u) & smask;
                    unsigned __int128 dlim = ((unsigned __int128)1) << (ds.width - 1u);
                    if (mag > dlim) {
                        dx_fail(dp, "spec fn negative constant cast overflows target type");
                        return NULL;
                    }
                }
                if (ds.kind == DX_SORT_BV && !src_neg && ds.width <= 128u) {
                    unsigned __int128 maxv = (ds.width >= 128u)
                        ? (ds.is_signed ? ((((unsigned __int128)1) << 127) - 1u) : ~((unsigned __int128)0))
                        : (ds.is_signed ? ((((unsigned __int128)1) << (ds.width - 1u)) - 1u)
                                        : ((((unsigned __int128)1) << ds.width) - 1u));
                    if (raw > maxv) {
                        dx_fail(dp, "spec fn constant cast overflows target type");
                        return NULL;
                    }
                }
                if (src_neg && ds.kind == DX_SORT_INT) {
                    dx_fail(dp, "spec fn negative constant cast to math Int unsupported");
                    return NULL;
                }
                DxNode *c = dx_new(dp, DX_INT);
                unsigned __int128 cv = raw;
                if (src_neg && ds.kind == DX_SORT_BV && ds.width > sv->sort.width) {
                    unsigned __int128 smask = (sv->sort.width >= 128u) ? ~((unsigned __int128)0)
                                              : ((((unsigned __int128)1) << sv->sort.width) - 1u);
                    unsigned __int128 dmask = (ds.width >= 128u) ? ~((unsigned __int128)0)
                                              : ((((unsigned __int128)1) << ds.width) - 1u);
                    cv = (raw | ~smask) & dmask;
                } else if (src_neg && ds.kind == DX_SORT_BV && ds.width < sv->sort.width) {
                    unsigned __int128 dmask = (ds.width >= 128u) ? ~((unsigned __int128)0)
                                              : ((((unsigned __int128)1) << ds.width) - 1u);
                    cv = raw & dmask;
                }
                c->uval = (uint64_t)cv;
                if (ds.kind == DX_SORT_BV && ds.width == 128u && (cv >> 64) != 0) {
                    c->uval_hi = (uint64_t)(cv >> 64);
                    c->has_uval_hi = 1;
                }
                c->sort = ds;
                env[in->dst_local] = c;
            } else if (dx_sorts_equal(sv->sort, ds)) {
                env[in->dst_local] = sv;
            } else if (sv->sort.kind == DX_SORT_BV && ds.kind == DX_SORT_BV &&
                       ds.width >= sv->sort.width && !(sv->sort.is_signed && !ds.is_signed)) {
                DxNode *cn = dx_new(dp, DX_CAST);
                cn->lhs = sv;
                cn->sort = ds;
                env[in->dst_local] = cn;
            } else {
                dx_fail(dp, "spec fn contains narrowing/signedness-changing cast unsupported in contract unfolding");
                return NULL;
            }
            break;
        }
        case MIR_OP_SLICE_LEN: {
            if (in->dst_local >= lc || !in->has_src_path) {
                dx_fail(dp, "spec fn invalid slice_len");
                return NULL;
            }
            DxNode *sv = dx_build_spec_path_proj(dp, callee, env, &in->src_path);
            if (!sv) return NULL;
            if (sv->mir_type && sv->mir_type->kind == MIR_TY_ARRAY && sv->mir_type->array_len > 0) {
                DxNode *ln = dx_new(dp, DX_INT);
                ln->uval = sv->mir_type->array_len;
                ln->sort = dp->force_math_int ? (DxSort){ .kind = DX_SORT_INT }
                                              : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
                env[in->dst_local] = ln;
            } else {
                DxNode *ln = dx_new(dp, DX_FIELD);
                ln->lhs = sv;
                ln->field = "len";
                ln->flat_sym = sv->name ? sv->name : "slice__len";
                ln->sort = dp->force_math_int ? (DxSort){ .kind = DX_SORT_INT }
                                              : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
                env[in->dst_local] = ln;
            }
            break;
        }
        case MIR_OP_ENUM_CONSTRUCT: {
            if (in->dst_local >= lc) { dx_fail(dp, "spec/math fn invalid enum construct"); return NULL; }
            const MirType *dt = callee->locals[in->dst_local].type;
            if (!dt || dt->kind != MIR_TY_ENUM || in->arg_count != 0) {
                dx_fail(dp, "spec/math fn enum constructor with payload unsupported in unfolding");
                return NULL;
            }
            DxNode *c = dx_new(dp, DX_INT);
            c->uval = (uint64_t)in->int_imm;
            c->sort = dp->force_math_int ? (DxSort){ .kind = DX_SORT_INT }
                                         : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
            c->mir_type = dt;
            env[in->dst_local] = c;
            break;
        }
        case MIR_OP_ENUM_TAG: {
            if (in->dst_local >= lc || !in->has_src_path) {
                dx_fail(dp, "spec/math fn invalid enum tag");
                return NULL;
            }
            DxNode *sv = dx_build_spec_path_proj(dp, callee, env, &in->src_path);
            if (!sv) return NULL;
            DxNode *tn = dx_new(dp, sv->kind);
            *tn = *sv;
            tn->sort = dp->force_math_int ? (DxSort){ .kind = DX_SORT_INT }
                                          : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
            tn->mir_type = mir_type_prim((MirModule *)dp->mod, MIR_TY_I64);
            env[in->dst_local] = tn;
            break;
        }
        case MIR_OP_CALL: {
            const MirFunc *sub = in->callee_name ? mir_find_func(dp->mod, in->callee_name) : NULL;
            if (!sub || (!sub->assurance.is_spec_fn && !sub->assurance.is_math_fn)) {
                dx_fail(dp, "spec/math fn can only call other pure spec/math fn functions");
                return NULL;
            }
            if (in->arg_count != sub->param_count) {
                dx_fail(dp, "spec fn call argument count mismatch");
                return NULL;
            }
            DxNode **cargs = in->arg_count ? arena_alloc(dp->arena, sizeof(*cargs) * in->arg_count) : NULL;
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
        if (tr->is_unreach) return er;
        if (er->is_unreach) return tr;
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
    if (t->kind == MIR_TERM_UNREACHABLE) {
        DxNode *u = dx_new(dp, DX_BOOL);
        u->is_unreach = 1;
        u->sort = (DxSort){ .kind = DX_SORT_BOOL };
        return u;
    }
    dx_fail(dp, "spec fn contains unsupported terminator in contract unfolding");
    return NULL;
}

DxNode *dx_expand_spec_call(DxParser *dp, const MirFunc *callee,
                                   DxNode **args, uint32_t arg_cnt) {
    if (!callee || (!callee->assurance.is_spec_fn && !callee->assurance.is_math_fn) || callee->is_extern) {
        dx_fail(dp, "only pure spec fn or admitted math fn functions may be called in contracts");
        return NULL;
    }
    if (callee->assurance.is_math_fn &&
        (callee->evidence.no_abort == WKY_PROP_FAILED || callee->evidence.total == WKY_PROP_FAILED)) {
        dx_fail(dp, "math fn failed admission checks and cannot enter proof context");
        return NULL;
    }
    if (!callee->ret_type || callee->ret_type->kind == MIR_TY_VOID) {
        dx_fail(dp, "spec fn called in contract must return a value");
        return NULL;
    }
    DxSort ret_s;
    if (!dx_sort_from_mir_type(callee->ret_type, dp->force_math_int, &ret_s) ||
        (ret_s.kind != DX_SORT_BOOL && ret_s.kind != DX_SORT_BV &&
         ret_s.kind != DX_SORT_INT && ret_s.kind != DX_SORT_SEQ)) {
        dx_fail(dp, "spec fn return type must be scalar bool/integer/seq in contract expressions");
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
    if (!callee->spec_body_expr && callee->block_count == 0) {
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
        } else if (ps.kind == DX_SORT_SEQ) {
            if (args[pi]->sort.kind != DX_SORT_SEQ) {
                dx_fail(dp, "spec fn expected seq<T> argument");
                return NULL;
            }
            if (args[pi]->sort.width == 0 && ps.width != 0) {
                args[pi]->sort = ps;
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

    if (callee->spec_body_expr) {
        DxNode *raw = NULL;
        DxVar *svars = arg_cnt ? arena_alloc(dp->arena, sizeof(*svars) * arg_cnt) : NULL;
        int want_math = dp->force_math_int || (callee->ret_type && callee->ret_type->kind == MIR_TY_MATH_INT);
        for (uint32_t pi = 0; pi < arg_cnt; ++pi) {
            DxSort ps = { .kind = DX_SORT_INT };
            (void)dx_sort_from_mir_type(callee->params[pi].type, want_math, &ps);
            svars[pi] = (DxVar){
                .name = callee->params[pi].name,
                .sort = ps,
                .mir_type = callee->params[pi].type,
                .is_mut_param = 0
            };
        }
        dp->active_specs[dp->spec_depth++] = callee->name;
        int prev_in_spec = dp->in_spec_body;
        int saved_math = dp->force_math_int;
        const MirParam *saved_ap = dp->active_params;
        DxNode *const *saved_aa = dp->active_args;
        uint32_t saved_ac = dp->active_arg_cnt;
        dp->in_spec_body = 1;
        dp->force_math_int = want_math;
        dp->active_params = callee->params;
        dp->active_args = args;
        dp->active_arg_cnt = arg_cnt;
        const char *saved_p = dp->p;
        const DxVar *saved_vars = dp->vars;
        uint32_t saved_vc = dp->var_count;
        dp->p = callee->spec_body_expr;
        dp->vars = svars;
        dp->var_count = arg_cnt;
        raw = dx_parse_or_pub(dp);
        dp->p = saved_p;
        dp->vars = saved_vars;
        dp->var_count = saved_vc;
        dp->active_params = saved_ap;
        dp->active_args = saved_aa;
        dp->active_arg_cnt = saved_ac;
        dp->force_math_int = saved_math;
        dp->in_spec_body = prev_in_spec;
        dp->spec_depth--;
        if (!raw || dp->failed) return NULL;
        if (!dx_typecheck(raw, want_math, dp->err, sizeof(dp->err))) {
            dp->failed = 1;
            return NULL;
        }
        if (raw->sort.kind == DX_SORT_LIT_INT) resolve_lit_sort(raw, ret_s);
        return raw;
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
    if (callee->assurance.is_math_fn && callee->requires_expr && callee->requires_expr[0] &&
        active_hits == 0) {
        DxVar *svars = arg_cnt ? arena_alloc(dp->arena, sizeof(*svars) * arg_cnt) : NULL;
        for (uint32_t pi = 0; pi < arg_cnt; ++pi) {
            DxSort ps = args[pi]->sort;
            svars[pi] = (DxVar){
                .name = callee->params[pi].name,
                .sort = ps,
                .mir_type = callee->params[pi].type,
                .is_mut_param = 0
            };
        }
        const char *saved_p = dp->p;
        const DxVar *saved_vars = dp->vars;
        uint32_t saved_vc = dp->var_count;
        const MirParam *saved_ap = dp->active_params;
        DxNode *const *saved_aa = dp->active_args;
        uint32_t saved_ac = dp->active_arg_cnt;
        dp->p = callee->requires_expr;
        dp->vars = svars;
        dp->var_count = arg_cnt;
        dp->active_params = callee->params;
        dp->active_args = args;
        dp->active_arg_cnt = arg_cnt;
        dp->active_specs[dp->spec_depth++] = callee->name;
        DxNode *dom = dx_parse_or_pub(dp);
        dp->spec_depth--;
        dp->p = saved_p;
        dp->vars = saved_vars;
        dp->var_count = saved_vc;
        dp->active_params = saved_ap;
        dp->active_args = saved_aa;
        dp->active_arg_cnt = saved_ac;
        if (!dom || dp->failed) return NULL;
        if (!dx_typecheck(dom, dp->force_math_int, dp->err, sizeof(dp->err)) ||
            dom->sort.kind != DX_SORT_BOOL) {
            dx_fail(dp, "math fn domain requires clause failed typecheck");
            return NULL;
        }
        DxNode *fallback = dx_new(dp, DX_VAR);
        static uint32_t undef_seq = 0;
        char ubuf[96];
        snprintf(ubuf, sizeof(ubuf), "__wky_math_undef_%u", ++undef_seq);
        fallback->name = arena_strdup(dp->arena, ubuf);
        fallback->is_raw_smt = 1;
        fallback->sort = res->sort;
        DxNode *guard_ite = dx_new(dp, DX_ITE);
        guard_ite->is_domain_guard = 1;
        guard_ite->cond = dom;
        guard_ite->lhs = res;
        guard_ite->rhs = fallback;
        guard_ite->sort = res->sort;
        guard_ite->mir_type = res->mir_type;
        return guard_ite;
    }
    return res;
}

static const DxFloatTheoryOps *g_dx_float_theory = NULL;

void dx_register_float_theory(const DxFloatTheoryOps *ops) {
    g_dx_float_theory = ops;
}

const DxFloatTheoryOps *dx_get_float_theory(void) {
    return g_dx_float_theory;
}

