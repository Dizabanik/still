#include "delta_expr_internal.h"

static DxNode *dx_parse_or(DxParser *dp);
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
                if (!strcmp(ident, "wrap_add") || !strcmp(ident, "wrap_sub") || !strcmp(ident, "wrap_mul")) {
                    dp->p++; /* '(' */
                    DxNode *wa = dx_parse_or(dp);
                    if (!wa || dp->failed || !dx_match(dp, ",")) {
                        dx_fail(dp, "expected two arguments in wrap_add/wrap_sub/wrap_mul");
                        return NULL;
                    }
                    DxNode *wb = dx_parse_or(dp);
                    dx_skip_ws(dp);
                    if (!wb || dp->failed || *dp->p != ')') {
                        dx_fail(dp, "expected ')' closing wrap_add/wrap_sub/wrap_mul");
                        return NULL;
                    }
                    dp->p++;
                    DxNode *wn = dx_new(dp, DX_BINOP);
                    wn->op = !strcmp(ident, "wrap_add") ? DOP_ADD : (!strcmp(ident, "wrap_sub") ? DOP_SUB : DOP_MUL);
                    wn->lhs = wa;
                    wn->rhs = wb;
                    wn->is_wrap = 1;
                    return wn;
                }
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
            if (!strcmp(tident, "return")) {
                dx_fail(dp, is_post ? "post(...) applies to mut/out parameters, not 'return'"
                                    : "old(...) applies to parameters, not 'return'");
                return NULL;
            }
            const DxVar *dv = find_var(dp, tident);
            if (is_post && !strcmp(tident, "ret") && (!dv || !dv->is_mut_param)) {
                dx_fail(dp, "post(...) applies to mut/out parameters, not 'ret'");
                return NULL;
            }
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
            /* Also support trailing `.field` and `[idx]` outside `old(s).f[i]` / `post(s).f[i]`. */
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
            return n;
        }
        if (!strcmp(ident, "true") || !strcmp(ident, "false")) {
            DxNode *n = dx_new(dp, DX_BOOL);
            n->uval = (!strcmp(ident, "true")) ? 1 : 0;
            n->sort = (DxSort){ .kind = DX_SORT_BOOL };
            return n;
        }
        const DxVar *dv = NULL;
        if (!strcmp(ident, "return")) {
            /* D3 canonical return-value binding (freeing `ret` and avoiding `result<T, E>`). */
            dv = find_var(dp, "return");
            if (!dv) {
                for (uint32_t vi = dp->var_count; vi > 0; --vi) {
                    if (dp->vars[vi - 1].name && !strcmp(dp->vars[vi - 1].name, "ret")) {
                        dv = &dp->vars[vi - 1];
                        ident = "ret";
                        break;
                    }
                }
            }
        } else {
            dv = find_var(dp, ident);
            if (!dv && !strcmp(ident, "result")) {
                dv = find_var(dp, "return");
                if (dv) ident = "return";
                else {
                    dv = find_var(dp, "ret");
                    if (dv) ident = "ret";
                }
            }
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

int unify_int_sorts(DxSort a, DxSort b, int force_math_int, DxSort *out,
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

void resolve_lit_sort(DxNode *n, DxSort target) {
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

int dx_typecheck(DxNode *n, int force_math_int, char *err, size_t err_cap) {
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

const DxNode *find_subst(const char *name, const DxSubst *substs, uint32_t count) {
    for (uint32_t i = 0; i < count; ++i) {
        if (!strcmp(substs[i].name, name)) return substs[i].expr;
    }
    return NULL;
}

DxSort effective_sort(const DxNode *n) {
    if (n->sort.kind == DX_SORT_LIT_INT)
        return (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
    return n->sort;
}

void dx_emit_smt_as_ex(FILE *f, const DxNode *n, DxSort target, const char *var_prefix,
                       const DxSubst *substs, uint32_t subst_count, int in_bv_wrap) {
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
                dx_emit_smt_ex(f, &tmp, var_prefix, substs, subst_count, in_bv_wrap);
            }
        } else {
            dx_emit_smt_ex(f, n, var_prefix, substs, subst_count, in_bv_wrap);
        }
        return;
    }
    if (target.kind == DX_SORT_BV && src.kind == DX_SORT_BV && target.width > src.width) {
        uint32_t diff = target.width - src.width;
        fprintf(f, "((_ %s %u) ", src.is_signed ? "sign_extend" : "zero_extend", diff);
        dx_emit_smt_ex(f, n, var_prefix, substs, subst_count, in_bv_wrap);
        fputc(')', f);
        return;
    }
    dx_emit_smt_ex(f, n, var_prefix, substs, subst_count, in_bv_wrap);
}

void dx_emit_smt_as(FILE *f, const DxNode *n, DxSort target, const char *var_prefix,
                    const DxSubst *substs, uint32_t subst_count) {
    dx_emit_smt_as_ex(f, n, target, var_prefix, substs, subst_count, 1);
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
        dx_emit_smt_ex(f, n, var_prefix, substs, subst_count, 1);
        fputc(')', f);
        return;
    }
    dx_emit_smt_ex(f, n, var_prefix, substs, subst_count, 1);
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

