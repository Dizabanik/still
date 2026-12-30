#include "delta_expr_internal.h"

static DxNode *dx_parse_or(DxParser *dp);
static DxNode *dx_parse_cmp(DxParser *dp);
static DxNode *dx_parse_unary(DxParser *dp);

static int dx_parse_cast_type(const char *name, int force_math_int, DxSort *out) {
    if (!name || !out) return 0;
    if (!strcmp(name, "math_int")) { *out = (DxSort){ .kind = DX_SORT_INT }; return 1; }
    if (!strcmp(name, "bool")) { *out = (DxSort){ .kind = DX_SORT_BOOL }; return 1; }
    if (force_math_int) {
        if (!strcmp(name, "i8") || !strcmp(name, "u8") || !strcmp(name, "i16") || !strcmp(name, "u16") ||
            !strcmp(name, "i32") || !strcmp(name, "u32") || !strcmp(name, "i64") || !strcmp(name, "u64") ||
            !strcmp(name, "i128") || !strcmp(name, "u128") || !strcmp(name, "isize") || !strcmp(name, "usize")) {
            *out = (DxSort){ .kind = DX_SORT_INT };
            return 1;
        }
        return 0;
    }
    if (!strcmp(name, "i8"))    { *out = (DxSort){ .kind = DX_SORT_BV, .width = 8, .is_signed = 1 }; return 1; }
    if (!strcmp(name, "u8"))    { *out = (DxSort){ .kind = DX_SORT_BV, .width = 8, .is_signed = 0 }; return 1; }
    if (!strcmp(name, "i16"))   { *out = (DxSort){ .kind = DX_SORT_BV, .width = 16, .is_signed = 1 }; return 1; }
    if (!strcmp(name, "u16"))   { *out = (DxSort){ .kind = DX_SORT_BV, .width = 16, .is_signed = 0 }; return 1; }
    if (!strcmp(name, "i32"))   { *out = (DxSort){ .kind = DX_SORT_BV, .width = 32, .is_signed = 1 }; return 1; }
    if (!strcmp(name, "u32"))   { *out = (DxSort){ .kind = DX_SORT_BV, .width = 32, .is_signed = 0 }; return 1; }
    if (!strcmp(name, "i64") || !strcmp(name, "isize")) {
        *out = (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 1 }; return 1;
    }
    if (!strcmp(name, "u64") || !strcmp(name, "usize")) {
        *out = (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 }; return 1;
    }
    if (!strcmp(name, "i128"))  { *out = (DxSort){ .kind = DX_SORT_BV, .width = 128, .is_signed = 1 }; return 1; }
    if (!strcmp(name, "u128"))  { *out = (DxSort){ .kind = DX_SORT_BV, .width = 128, .is_signed = 0 }; return 1; }
    return 0;
}
static DxNode *dx_parse_seq_postfix(DxParser *dp, DxNode *n) {
    for (;;) {
        if (dx_match(dp, ".")) {
            dx_skip_ws(dp);
            const char *fs = dp->p;
            while (isalnum((unsigned char)*dp->p) || *dp->p == '_') dp->p++;
            size_t fl = (size_t)(dp->p - fs);
            if (!fl) { dx_fail(dp, "expected field name after '.'"); return NULL; }
            char *fn = arena_alloc(dp->arena, fl + 1);
            memcpy(fn, fs, fl);
            fn[fl] = '\0';
            if (!strcmp(fn, "len")) {
                DxNode *ln = dx_new(dp, DX_SEQ_LEN);
                ln->lhs = n;
                ln->sort = dp->force_math_int ? (DxSort){ .kind = DX_SORT_INT }
                                              : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
                n = ln;
                continue;
            }
            if (!strcmp(fn, "slice") && dx_match(dp, "(")) {
                DxNode *lo = dx_parse_or(dp);
                if (!lo || dp->failed || !dx_match(dp, ",")) {
                    dx_fail(dp, "slice requires (lo, hi)");
                    return NULL;
                }
                DxNode *hi = dx_parse_or(dp);
                dx_skip_ws(dp);
                if (!hi || dp->failed || *dp->p != ')') {
                    dx_fail(dp, "expected ')' closing slice(lo, hi)");
                    return NULL;
                }
                dp->p++;
                DxNode *sl = dx_new(dp, DX_SEQ_SLICE);
                sl->cond = n; sl->lhs = lo; sl->rhs = hi;
                sl->sort = n->sort;
                n = sl;
                continue;
            }
            dx_fail(dp, "expected '.len' or '.slice(lo, hi)' on seq<T>");
            return NULL;
        }
        if (dx_match(dp, "[")) {
            DxNode *idx = dx_parse_or(dp);
            if (!idx || !dx_match(dp, "]")) {
                dx_fail(dp, "expected ']' closing index expression");
                return NULL;
            }
            DxNode *ix = dx_new(dp, DX_INDEX);
            ix->lhs = n; ix->rhs = idx; ix->is_post = n->is_post;
            ix->sort = (DxSort){ .kind = DX_SORT_BV, .width = n->sort.width ? n->sort.width : 64u, .is_signed = n->sort.is_signed };
            n = ix;
            continue;
        }
        break;
    }
    return n;
}

static DxNode *dx_parse_primary(DxParser *dp) {
    dx_skip_ws(dp);
    if (dp->failed) return NULL;
    if (*dp->p == '[') {
        dp->p++;
        dx_skip_ws(dp);
        DxNode *em = dx_new(dp, DX_SEQ_EMPTY);
        em->sort = (DxSort){ .kind = DX_SORT_SEQ, .width = 0, .is_signed = 0 };
        if (*dp->p == ']') {
            dp->p++;
            return dx_parse_seq_postfix(dp, em);
        }
        DxNode *elem = dx_parse_or(dp);
        if (!elem || dp->failed) return NULL;
        DxNode *sq = dx_new(dp, DX_SEQ_PUSH);
        sq->lhs = em;
        sq->rhs = elem;
        sq->sort = (DxSort){ .kind = DX_SORT_SEQ, .width = 0, .is_signed = 0 };
        while (dx_match(dp, ",")) {
            DxNode *more = dx_parse_or(dp);
            if (!more || dp->failed) return NULL;
            DxNode *next_sq = dx_new(dp, DX_SEQ_PUSH);
            next_sq->lhs = sq;
            next_sq->rhs = more;
            next_sq->sort = (DxSort){ .kind = DX_SORT_SEQ, .width = 0, .is_signed = 0 };
            sq = next_sq;
        }
        dx_skip_ws(dp);
        if (*dp->p != ']') {
            dx_fail(dp, "expected ']' closing sequence literal");
            return NULL;
        }
        dp->p++;
        return dx_parse_seq_postfix(dp, sq);
    }
    if (*dp->p == '(') {
        const char *saved = dp->p;
        dp->p++;
        dx_skip_ws(dp);
        if (isalpha((unsigned char)*dp->p) || *dp->p == '_') {
            const char *ts = dp->p;
            while (isalnum((unsigned char)*dp->p) || *dp->p == '_') dp->p++;
            size_t tlen = (size_t)(dp->p - ts);
            if (tlen > 0 && tlen < 32) {
                char tname[32];
                memcpy(tname, ts, tlen);
                tname[tlen] = '\0';
                dx_skip_ws(dp);
                DxSort cast_sort = {0};
                if (*dp->p == ')' && !find_var(dp, tname) &&
                    dx_parse_cast_type(tname, dp->force_math_int, &cast_sort)) {
                    dp->p++;
                    dx_skip_ws(dp);
                    char nx = *dp->p;
                    if (nx == '(' || nx == '[' || nx == '-' || nx == '!' || nx == '~' ||
                        isdigit((unsigned char)nx) || isalpha((unsigned char)nx) || nx == '_') {
                        DxNode *arg = dx_parse_unary(dp);
                        if (!arg || dp->failed) return NULL;
                        DxNode *cn = dx_new(dp, DX_CAST);
                        cn->lhs = arg;
                        cn->sort = cast_sort;
                        return cn;
                    }
                }
            }
        }
        dp->p = saved + 1;
        DxNode *e = dx_parse_or_pub(dp);
        dx_skip_ws(dp);
        if (*dp->p != ')') { dx_fail(dp, "expected ')'"); return NULL; }
        dp->p++;
        return e;
    }
    if (isdigit((unsigned char)*dp->p) ||
        (*dp->p == '.' && isdigit((unsigned char)dp->p[1]))) {
        const char *q = dp->p;
        unsigned base = 10;
        if (q[0] == '0' && (q[1] == 'x' || q[1] == 'X')) { base = 16; q += 2; }
        else if (q[0] == '0' && (q[1] == 'b' || q[1] == 'B')) { base = 2; q += 2; }
        else if (q[0] == '0' && (q[1] == 'o' || q[1] == 'O')) { base = 8; q += 2; }
        unsigned __int128 acc = 0;
        int saw_digit = 0, overflow = 0;
        while (*q) {
            unsigned d = 255;
            if (*q == '_') { q++; continue; }
            if (*q >= '0' && *q <= '9') d = (unsigned)(*q - '0');
            else if (*q >= 'a' && *q <= 'f') d = (unsigned)(*q - 'a' + 10);
            else if (*q >= 'A' && *q <= 'F') d = (unsigned)(*q - 'A' + 10);
            else break;
            if (d >= base) break;
            saw_digit = 1;
            if (acc > (~((unsigned __int128)0) - d) / base) overflow = 1;
            else acc = acc * base + d;
            q++;
        }
        if ((*q == '.' && q[1] != '.') || *q == 'e' || *q == 'E' ||
            !strncmp(q, "f16", 3) || !strncmp(q, "bf16", 4) ||
            !strncmp(q, "f32", 3) || !strncmp(q, "f64", 3)) {
            const DxFloatTheoryOps *ft = dx_get_float_theory();
            if (ft && ft->parse_literal) {
                DxNode *fn = dx_new(dp, DX_INT);
                const char *fend = NULL;
                if (ft->parse_literal(dp->arena, dp->p, &fend, fn) && fend && fend > dp->p) {
                    dp->p = fend;
                    return fn;
                }
            }
            dx_fail(dp, "floating-point literals are not supported in verification contracts");
            return NULL;
        }
        if (!saw_digit || overflow) {
            dx_fail(dp, "invalid integer literal");
            return NULL;
        }
        dp->p = q;
        DxNode *n = dx_new(dp, DX_INT);
        n->uval = (uint64_t)acc;
        if (acc > UINT64_MAX) {
            n->uval_hi = (uint64_t)(acc >> 64);
            n->has_uval_hi = 1;
        }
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
                if (!strcmp(ident, "forall") || !strcmp(ident, "exists")) {
                    int is_fa = !strcmp(ident, "forall");
                    dp->p++; /* '(' */
                    dx_skip_ws(dp);
                    if (!(isalpha((unsigned char)*dp->p) || *dp->p == '_')) {
                        dx_fail(dp, is_fa ? "expected bound variable name in forall(i in lo..hi)"
                                          : "expected bound variable name in exists(i in lo..hi)");
                        return NULL;
                    }
                    const char *vs = dp->p;
                    while (isalnum((unsigned char)*dp->p) || *dp->p == '_') dp->p++;
                    size_t vlen = (size_t)(dp->p - vs);
                    char *vname = arena_alloc(dp->arena, vlen + 1);
                    memcpy(vname, vs, vlen);
                    vname[vlen] = '\0';
                    dx_skip_ws(dp);
                    if (strncmp(dp->p, "in", 2) != 0 || (isalnum((unsigned char)dp->p[2]) || dp->p[2] == '_')) {
                        dx_fail(dp, is_fa ? "expected 'in' after bound variable in forall(i in lo..hi)"
                                          : "expected 'in' after bound variable in exists(i in lo..hi)");
                        return NULL;
                    }
                    dp->p += 2;
                    DxNode *lo = dx_parse_or(dp);
                    if (!lo || dp->failed) return NULL;
                    dx_skip_ws(dp);
                    int incl = 0;
                    if (!strncmp(dp->p, "..=", 3)) { incl = 1; dp->p += 3; }
                    else if (!strncmp(dp->p, "..", 2)) { incl = 0; dp->p += 2; }
                    else { dx_fail(dp, "expected '..' or '..=' in quantifier range"); return NULL; }
                    DxNode *hi = dx_parse_or(dp);
                    if (!hi || dp->failed) return NULL;
                    dx_skip_ws(dp);
                    if (*dp->p != ')') { dx_fail(dp, "expected ')' closing quantifier range"); return NULL; }
                    dp->p++;
                    const DxVar *saved_vars = dp->vars;
                    uint32_t saved_vc = dp->var_count;
                    DxVar *nvars = arena_alloc(dp->arena, sizeof(*nvars) * (saved_vc + 1u));
                    if (saved_vc) memcpy(nvars, saved_vars, sizeof(*nvars) * saved_vc);
                    nvars[saved_vc] = (DxVar){
                        .name = vname,
                        .sort = dp->force_math_int
                                    ? (DxSort){ .kind = DX_SORT_INT }
                                    : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 },
                        .mir_type = NULL,
                        .is_mut_param = 0
                    };
                    dp->vars = nvars;
                    dp->var_count = saved_vc + 1u;
                    DxNode *body = dx_parse_cmp(dp);
                    dp->vars = saved_vars;
                    dp->var_count = saved_vc;
                    if (!body || dp->failed) return NULL;
                    DxNode *fn = dx_new(dp, is_fa ? DX_FORALL : DX_EXISTS);
                    fn->name = vname;
                    fn->cond = lo;
                    fn->lhs = hi;
                    fn->rhs = body;
                    fn->uval = (uint64_t)incl;
                    fn->sort = (DxSort){ .kind = DX_SORT_BOOL };
                    return fn;
                }
                if (!strcmp(ident, "seq_empty")) {
                    dp->p++; /* '(' */
                    dx_skip_ws(dp);
                    if (*dp->p != ')') { dx_fail(dp, "seq_empty() takes no arguments"); return NULL; }
                    dp->p++;
                    DxNode *sn = dx_new(dp, DX_SEQ_EMPTY);
                    sn->sort = (DxSort){ .kind = DX_SORT_SEQ, .width = 0, .is_signed = 0 };
                    return dx_parse_seq_postfix(dp, sn);
                }
                if (!strcmp(ident, "seq_push")) {
                    dp->p++; /* '(' */
                    DxNode *sq = dx_parse_or(dp);
                    if (!sq || dp->failed || !dx_match(dp, ",")) {
                        dx_fail(dp, "seq_push requires (seq, elem)");
                        return NULL;
                    }
                    DxNode *el = dx_parse_or(dp);
                    dx_skip_ws(dp);
                    if (!el || dp->failed || *dp->p != ')') {
                        dx_fail(dp, "expected ')' closing seq_push");
                        return NULL;
                    }
                    dp->p++;
                    DxNode *sn = dx_new(dp, DX_SEQ_PUSH);
                    sn->lhs = sq; sn->rhs = el;
                    sn->sort = (DxSort){ .kind = DX_SORT_SEQ, .width = 0, .is_signed = 0 };
                    return dx_parse_seq_postfix(dp, sn);
                }
                if (!strcmp(ident, "seq_concat")) {
                    dp->p++; /* '(' */
                    DxNode *sa = dx_parse_or(dp);
                    if (!sa || dp->failed || !dx_match(dp, ",")) {
                        dx_fail(dp, "seq_concat requires (seq_a, seq_b)");
                        return NULL;
                    }
                    DxNode *sb = dx_parse_or(dp);
                    dx_skip_ws(dp);
                    if (!sb || dp->failed || *dp->p != ')') {
                        dx_fail(dp, "expected ')' closing seq_concat");
                        return NULL;
                    }
                    dp->p++;
                    DxNode *sn = dx_new(dp, DX_SEQ_CONCAT);
                    sn->lhs = sa; sn->rhs = sb;
                    sn->sort = (DxSort){ .kind = DX_SORT_SEQ, .width = 0, .is_signed = 0 };
                    return dx_parse_seq_postfix(dp, sn);
                }
                if (!strcmp(ident, "seq_slice")) {
                    dp->p++; /* '(' */
                    DxNode *sq = dx_parse_or(dp);
                    if (!sq || dp->failed || !dx_match(dp, ",")) {
                        dx_fail(dp, "seq_slice requires (seq, lo, hi)");
                        return NULL;
                    }
                    DxNode *lo = dx_parse_or(dp);
                    if (!lo || dp->failed || !dx_match(dp, ",")) {
                        dx_fail(dp, "seq_slice requires (seq, lo, hi)");
                        return NULL;
                    }
                    DxNode *hi = dx_parse_or(dp);
                    dx_skip_ws(dp);
                    if (!hi || dp->failed || *dp->p != ')') {
                        dx_fail(dp, "expected ')' closing seq_slice");
                        return NULL;
                    }
                    dp->p++;
                    DxNode *sn = dx_new(dp, DX_SEQ_SLICE);
                    sn->cond = sq; sn->lhs = lo; sn->rhs = hi;
                    sn->sort = (DxSort){ .kind = DX_SORT_SEQ, .width = 0, .is_signed = 0 };
                    return dx_parse_seq_postfix(dp, sn);
                }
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
                if (sf && (sf->assurance.is_spec_fn || sf->assurance.is_math_fn)) {
                    dp->p++; /* '(' */
                    dx_skip_ws(dp);
                    uint32_t sarg_cap = 16u, sargc = 0;
                    DxNode **sargs = arena_alloc(dp->arena, sizeof(*sargs) * sarg_cap);
                    memset(sargs, 0, sizeof(*sargs) * sarg_cap);
                    if (*dp->p != ')') {
                        while (1) {
                            if (sargc == sarg_cap) {
                                uint32_t ncap = sarg_cap * 2u;
                                DxNode **ns = arena_alloc(dp->arena, sizeof(*ns) * ncap);
                                memcpy(ns, sargs, sizeof(*ns) * sargc);
                                sargs = ns; sarg_cap = ncap;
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
                    if (dp->skip_expand) {
                        DxNode *dummy = dx_new(dp, DX_INT);
                        dummy->uval = 0;
                        dummy->sort = (DxSort){ .kind = DX_SORT_LIT_INT };
                        return dx_parse_seq_postfix(dp, dummy);
                    }
                    DxNode *sc = dx_expand_spec_call(dp, sf, sargs, sargc);
                    if (!sc || dp->failed) return NULL;
                    return dx_parse_seq_postfix(dp, sc);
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
        DxNode *n = NULL;
        int matched_active = 0;
        for (uint32_t ai = 0; ai < dp->active_arg_cnt; ++ai) {
            if (dp->active_params[ai].name && !strcmp(dp->active_params[ai].name, ident)) {
                n = dp->active_args[ai];
                matched_active = 1;
                break;
            }
        }
        char flat[256];
        if (!matched_active) {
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
                /* Resolve payloadless enum variants: `EnumName.Variant` or unique `Variant`. */
                const MirEnum *en = dp->mod ? mir_find_enum(dp->mod, ident) : NULL;
                if (en && dx_match(dp, ".")) {
                    dx_skip_ws(dp);
                    const char *vs = dp->p;
                    while (isalnum((unsigned char)*dp->p) || *dp->p == '_') dp->p++;
                    size_t vl = (size_t)(dp->p - vs);
                    if (vl > 0) {
                        char *vn = arena_alloc(dp->arena, vl + 1);
                        memcpy(vn, vs, vl);
                        vn[vl] = '\0';
                        const MirEnumVariant *ev = mir_find_enum_variant(en, vn);
                        if (ev && ev->payload_count == 0) {
                            DxNode *ec = dx_new(dp, DX_INT);
                            ec->uval = (uint64_t)ev->tag;
                            ec->sort = dp->force_math_int
                                           ? (DxSort){ .kind = DX_SORT_INT }
                                           : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
                            MirType *et = mir_type_prim((MirModule *)dp->mod, MIR_TY_ENUM);
                            et->name = en->name;
                            ec->mir_type = et;
                            return ec;
                        }
                    }
                    dx_fail(dp, "unknown or payload-carrying enum variant in contract expression");
                    return NULL;
                }
                if (dp->mod) {
                    const MirEnum *found_en = NULL;
                    const MirEnumVariant *found_ev = NULL;
                    int ambig = 0;
                    for (const MirEnum *cand = dp->mod->enums; cand; cand = cand->next) {
                        if (cand->type_param_count > 0) continue;
                        const MirEnumVariant *ev = mir_find_enum_variant(cand, ident);
                        if (ev) {
                            if (found_ev) { ambig = 1; break; }
                            found_en = cand; found_ev = ev;
                        }
                    }
                    if (ambig) {
                        dx_fail(dp, "ambiguous enum variant in contract expression; qualify as EnumName.Variant");
                        return NULL;
                    }
                    if (found_ev && found_ev->payload_count == 0) {
                        DxNode *ec = dx_new(dp, DX_INT);
                        ec->uval = (uint64_t)found_ev->tag;
                        ec->sort = dp->force_math_int
                                       ? (DxSort){ .kind = DX_SORT_INT }
                                       : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
                        MirType *et = mir_type_prim((MirModule *)dp->mod, MIR_TY_ENUM);
                        et->name = found_en->name;
                        ec->mir_type = et;
                        return ec;
                    }
                }
                char msg[256];
                snprintf(msg, sizeof(msg), "identifier '%s' is not a parameter of this boundary", ident);
                dx_fail(dp, msg);
                return NULL;
            }
            n = dx_new(dp, DX_VAR);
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
            snprintf(flat, sizeof(flat), "%s", n->name);
        } else {
            const char *base_nm = n->flat_sym ? n->flat_sym : (n->name ? n->name : ident);
            snprintf(flat, sizeof(flat), "%s", base_nm);
        }
        while (dx_match(dp, ".")) {
            dx_skip_ws(dp);
            const char *fs = dp->p;
            while (isalnum((unsigned char)*dp->p) || *dp->p == '_') dp->p++;
            size_t fl = (size_t)(dp->p - fs);
            if (!fl) { dx_fail(dp, "expected field name after '.'"); return NULL; }
            char *fn = arena_alloc(dp->arena, fl + 1);
            memcpy(fn, fs, fl);
            fn[fl] = '\0';
            if (!strcmp(fn, "contents") && n->mir_type && n->mir_type->kind == MIR_TY_ARRAY && n->mir_type->inner) {
                DxSort es = { .kind = DX_SORT_BV, .width = 32, .is_signed = 1 };
                (void)dx_sort_from_mir_type(n->mir_type->inner, dp->force_math_int, &es);
                DxNode *sq = dx_new(dp, DX_SEQ_CONTENTS);
                sq->lhs = n;
                sq->mir_type = n->mir_type;
                sq->sort = (DxSort){ .kind = DX_SORT_SEQ, .width = es.width ? es.width : 64u, .is_signed = es.is_signed };
                n = sq;
                continue;
            }
            if (!strcmp(fn, "len") && n->mir_type && n->mir_type->kind == MIR_TY_ARRAY &&
                n->mir_type->array_len > 0) {
                DxNode *ln = dx_new(dp, DX_INT);
                ln->uval = n->mir_type->array_len;
                ln->sort = dp->force_math_int ? (DxSort){ .kind = DX_SORT_INT }
                                              : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
                n = ln;
                continue;
            }
            if (!strcmp(fn, "len") &&
                (n->kind == DX_SEQ_EMPTY || n->kind == DX_SEQ_CONTENTS || n->kind == DX_SEQ_SLICE ||
                 n->kind == DX_SEQ_CONCAT || n->kind == DX_SEQ_PUSH || n->sort.kind == DX_SORT_SEQ)) {
                DxNode *ln = dx_new(dp, DX_SEQ_LEN);
                ln->lhs = n;
                ln->sort = dp->force_math_int ? (DxSort){ .kind = DX_SORT_INT }
                                              : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
                n = ln;
                continue;
            }
            if (!strcmp(fn, "slice") && dx_match(dp, "(")) {
                DxNode *lo = dx_parse_or(dp);
                if (!lo || dp->failed || !dx_match(dp, ",")) {
                    dx_fail(dp, "slice requires (lo, hi)");
                    return NULL;
                }
                DxNode *hi = dx_parse_or(dp);
                dx_skip_ws(dp);
                if (!hi || dp->failed || *dp->p != ')') {
                    dx_fail(dp, "expected ')' closing slice(lo, hi)");
                    return NULL;
                }
                dp->p++;
                DxNode *sl = dx_new(dp, DX_SEQ_SLICE);
                sl->cond = n; sl->lhs = lo; sl->rhs = hi;
                sl->sort = (DxSort){ .kind = DX_SORT_SEQ, .width = n->sort.width, .is_signed = n->sort.is_signed };
                n = sl;
                continue;
            }
            dx_skip_ws(dp);
            if (*dp->p == '(') {
                dx_fail(dp, "method calls are not supported in verification contracts; use a spec fn");
                return NULL;
            }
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
            dx_skip_ws(dp);
            int is_seq = (n->kind == DX_SEQ_EMPTY || n->kind == DX_SEQ_CONTENTS || n->kind == DX_SEQ_SLICE ||
                          n->kind == DX_SEQ_CONCAT || n->kind == DX_SEQ_PUSH || n->sort.kind == DX_SORT_SEQ);
            if (!strncmp(dp->p, "..", 2)) {
                dp->p += 2;
                DxNode *hi = dx_parse_or(dp);
                if (!hi || !dx_match(dp, "]")) {
                    dx_fail(dp, "expected ']' closing slice shorthand '[..hi]'");
                    return NULL;
                }
                DxNode *zero = dx_new(dp, DX_INT);
                zero->uval = 0;
                zero->sort = (DxSort){ .kind = DX_SORT_LIT_INT };
                DxNode *base = n;
                if (!is_seq) {
                    DxSort es = { .kind = DX_SORT_BV, .width = 32, .is_signed = 1 };
                    if (n->mir_type && n->mir_type->inner)
                        (void)dx_sort_from_mir_type(n->mir_type->inner, dp->force_math_int, &es);
                    else if (n->sort.kind == DX_SORT_BV)
                        es = n->sort;
                    base = dx_new(dp, DX_SEQ_CONTENTS);
                    base->lhs = n;
                    base->mir_type = n->mir_type;
                    base->sort = (DxSort){ .kind = DX_SORT_SEQ, .width = es.width ? es.width : 64u, .is_signed = es.is_signed };
                }
                DxNode *sl = dx_new(dp, DX_SEQ_SLICE);
                sl->cond = base; sl->lhs = zero; sl->rhs = hi;
                sl->sort = (DxSort){ .kind = DX_SORT_SEQ, .width = base->sort.width, .is_signed = base->sort.is_signed };
                n = sl;
                continue;
            }
            DxNode *idx = dx_parse_or(dp);
            if (!idx) return NULL;
            dx_skip_ws(dp);
            if (!strncmp(dp->p, "..", 2)) {
                dp->p += 2;
                dx_skip_ws(dp);
                DxNode *base = n;
                if (!is_seq) {
                    DxSort es = { .kind = DX_SORT_BV, .width = 32, .is_signed = 1 };
                    if (n->mir_type && n->mir_type->inner)
                        (void)dx_sort_from_mir_type(n->mir_type->inner, dp->force_math_int, &es);
                    else if (n->sort.kind == DX_SORT_BV)
                        es = n->sort;
                    base = dx_new(dp, DX_SEQ_CONTENTS);
                    base->lhs = n;
                    base->mir_type = n->mir_type;
                    base->sort = (DxSort){ .kind = DX_SORT_SEQ, .width = es.width ? es.width : 64u, .is_signed = es.is_signed };
                }
                DxNode *hi = NULL;
                if (*dp->p == ']') {
                    dp->p++;
                    hi = dx_new(dp, DX_SEQ_LEN);
                    hi->lhs = base;
                    hi->sort = dp->force_math_int ? (DxSort){ .kind = DX_SORT_INT }
                                                  : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
                } else {
                    hi = dx_parse_or(dp);
                    if (!hi || !dx_match(dp, "]")) {
                        dx_fail(dp, "expected ']' closing slice shorthand '[lo..hi]'");
                        return NULL;
                    }
                }
                DxNode *sl = dx_new(dp, DX_SEQ_SLICE);
                sl->cond = base; sl->lhs = idx; sl->rhs = hi;
                sl->sort = (DxSort){ .kind = DX_SORT_SEQ, .width = base->sort.width, .is_signed = base->sort.is_signed };
                n = sl;
                continue;
            }
            if (!dx_match(dp, "]")) {
                dx_fail(dp, "expected ']' closing index expression");
                return NULL;
            }
            if (is_seq) {
                DxNode *ix = dx_new(dp, DX_INDEX);
                ix->lhs = n;
                ix->rhs = idx;
                ix->is_post = n->is_post;
                ix->sort = dp->force_math_int
                               ? (DxSort){ .kind = DX_SORT_INT }
                               : (DxSort){ .kind = DX_SORT_BV, .width = n->sort.width ? n->sort.width : 64u, .is_signed = n->sort.is_signed };
                n = ix;
                continue;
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
        int wrap = 0;
        if (dx_match(dp, "*%")) { op = DOP_MUL; wrap = 1; }
        else if (dx_match(dp, "*")) op = DOP_MUL;
        else if (dx_match(dp, "/")) op = DOP_DIV;
        else if (dx_match(dp, "%")) op = DOP_MOD;
        else break;
        DxNode *n = dx_new(dp, DX_BINOP); n->op = op; n->is_wrap = wrap; n->lhs = l; n->rhs = dx_parse_unary(dp); l = n;
    }
    return l;
}

static DxNode *dx_parse_add(DxParser *dp) {
    DxNode *l = dx_parse_mul(dp);
    for (;;) {
        if (dx_match(dp, "++")) {
            DxNode *n = dx_new(dp, DX_SEQ_CONCAT);
            n->lhs = l; n->rhs = dx_parse_mul(dp);
            n->sort = (DxSort){ .kind = DX_SORT_SEQ, .width = 0, .is_signed = 0 };
            l = n;
            continue;
        }
        DxOp op;
        int wrap = 0;
        if (dx_match(dp, "+%")) { op = DOP_ADD; wrap = 1; }
        else if (dx_match(dp, "-%")) { op = DOP_SUB; wrap = 1; }
        else if (dx_match(dp, "+")) op = DOP_ADD;
        else if (dx_match(dp, "-")) op = DOP_SUB;
        else break;
        DxNode *n = dx_new(dp, DX_BINOP); n->op = op; n->is_wrap = wrap; n->lhs = l; n->rhs = dx_parse_mul(dp); l = n;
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

static int dx_seq_const_len(const DxNode *n, uint64_t *out) {
    if (!n) return 0;
    if (n->kind == DX_SEQ_EMPTY) { *out = 0; return 1; }
    if (n->kind == DX_SEQ_PUSH) {
        uint64_t l = 0;
        if (!dx_seq_const_len(n->lhs, &l)) return 0;
        *out = l + 1;
        return 1;
    }
    if (n->kind == DX_SEQ_CONCAT) {
        uint64_t a = 0, b = 0;
        if (!dx_seq_const_len(n->lhs, &a) || !dx_seq_const_len(n->rhs, &b)) return 0;
        *out = a + b;
        return 1;
    }
    if (n->kind == DX_SEQ_SLICE) {
        uint64_t s_len = 0;
        if (!dx_seq_const_len(n->cond, &s_len)) return 0;
        uint64_t lo = 0, hi = 0;
        if (!n->lhs || n->lhs->kind != DX_INT) return 0;
        lo = n->lhs->uval;
        if (n->rhs && n->rhs->kind == DX_INT) hi = n->rhs->uval;
        else if (n->rhs && n->rhs->kind == DX_SEQ_LEN && n->rhs->lhs == n->cond) hi = s_len;
        else return 0;
        if (hi > s_len) hi = s_len;
        *out = (hi >= lo) ? (hi - lo) : 0;
        return 1;
    }
    if (n->kind == DX_SEQ_CONTENTS && n->lhs && n->lhs->mir_type && n->lhs->mir_type->kind == MIR_TY_ARRAY) {
        *out = n->lhs->mir_type->array_len;
        return 1;
    }
    return 0;
}

static int dx_eval_seq_cond(const DxNode *c, int *val_out) {
    if (!c || c->kind != DX_BINOP || c->op < DOP_EQ || c->op > DOP_GE) return 0;
    uint64_t lv = 0, rv = 0;
    int lok = 0, rok = 0;
    if (c->lhs->kind == DX_SEQ_LEN) lok = dx_seq_const_len(c->lhs->lhs, &lv);
    else if (c->lhs->kind == DX_INT) { lv = c->lhs->uval; lok = 1; }
    if (c->rhs->kind == DX_SEQ_LEN) rok = dx_seq_const_len(c->rhs->lhs, &rv);
    else if (c->rhs->kind == DX_INT) { rv = c->rhs->uval; rok = 1; }
    if (!lok || !rok || (c->lhs->kind != DX_SEQ_LEN && c->rhs->kind != DX_SEQ_LEN)) return 0;
    switch (c->op) {
    case DOP_EQ: *val_out = (lv == rv); return 1;
    case DOP_NE: *val_out = (lv != rv); return 1;
    case DOP_LT: *val_out = (lv < rv); return 1;
    case DOP_LE: *val_out = (lv <= rv); return 1;
    case DOP_GT: *val_out = (lv > rv); return 1;
    case DOP_GE: *val_out = (lv >= rv); return 1;
    default: return 0;
    }
}

static DxNode *dx_parse_ternary(DxParser *dp) {
    DxNode *c = dx_parse_or(dp);
    if (dx_match(dp, "?")) {
        int cval = 0;
        int has_const = dp->in_spec_body && dx_eval_seq_cond(c, &cval);
        int saved_skip = dp->skip_expand;
        if (has_const && !cval) dp->skip_expand = 1;
        DxNode *t = dx_parse_ternary(dp);
        dp->skip_expand = saved_skip;
        if (!t || dp->failed || !dx_match(dp, ":")) {
            dx_fail(dp, "expected ':' in conditional expression");
            return NULL;
        }
        if (has_const && cval) dp->skip_expand = 1;
        DxNode *e = dx_parse_ternary(dp);
        dp->skip_expand = saved_skip;
        if (!e || dp->failed) return NULL;
        if (has_const) return cval ? t : e;
        DxNode *ite = dx_new(dp, DX_ITE);
        ite->cond = c; ite->lhs = t; ite->rhs = e;
        return ite;
    }
    return c;
}

DxNode *dx_parse_or_pub(DxParser *dp) {
    return dx_parse_ternary(dp);
}

static DxNode *dx_subst_rec(Arena *arena, const DxNode *n,
                            const MirParam *params, DxNode *const *args, uint32_t arg_cnt,
                            const char *const *shadow, uint32_t shadow_cnt) {
    if (!n) return NULL;
    if (n->kind == DX_VAR && !n->is_raw_smt && !n->is_post && n->name) {
        for (uint32_t si = 0; si < shadow_cnt; ++si) {
            if (shadow[si] && !strcmp(shadow[si], n->name)) return (DxNode *)n;
        }
        for (uint32_t i = 0; i < arg_cnt; ++i) {
            if (params[i].name && !strcmp(params[i].name, n->name)) return args[i];
        }
        return (DxNode *)n;
    }
    DxNode *c = arena_alloc(arena, sizeof(*c));
    *c = *n;
    if (n->kind == DX_FORALL || n->kind == DX_EXISTS) {
        c->cond = dx_subst_rec(arena, n->cond, params, args, arg_cnt, shadow, shadow_cnt);
        c->lhs = dx_subst_rec(arena, n->lhs, params, args, arg_cnt, shadow, shadow_cnt);
        const char **nsh = arena_alloc(arena, sizeof(*nsh) * (shadow_cnt + 1u));
        if (shadow_cnt) memcpy(nsh, shadow, sizeof(*nsh) * shadow_cnt);
        nsh[shadow_cnt] = n->name;
        c->rhs = dx_subst_rec(arena, n->rhs, params, args, arg_cnt, nsh, shadow_cnt + 1u);
        return c;
    }
    c->cond = dx_subst_rec(arena, n->cond, params, args, arg_cnt, shadow, shadow_cnt);
    c->lhs = dx_subst_rec(arena, n->lhs, params, args, arg_cnt, shadow, shadow_cnt);
    c->rhs = dx_subst_rec(arena, n->rhs, params, args, arg_cnt, shadow, shadow_cnt);
    if (n->kind == DX_FIELD && c->lhs != n->lhs && c->lhs && n->field) {
        const char *base = c->lhs->flat_sym ? c->lhs->flat_sym : c->lhs->name;
        if (base && base[0]) {
            size_t bl = strlen(base), fl = strlen(n->field);
            char *fs = arena_alloc(arena, bl + 2 + fl + 1);
            memcpy(fs, base, bl);
            fs[bl] = '_'; fs[bl + 1] = '_';
            memcpy(fs + bl + 2, n->field, fl);
            fs[bl + 2 + fl] = '\0';
            c->flat_sym = fs;
        }
        c->is_post = c->lhs->is_post;
    }
    return c;
}

DxNode *dx_subst_args_pub(Arena *arena, const DxNode *n,
                          const MirParam *params, DxNode *const *args, uint32_t arg_cnt) {
    return dx_subst_rec(arena, n, params, args, arg_cnt, NULL, 0);
}

int unify_int_sorts(DxSort a, DxSort b, int force_math_int, DxSort *out,
                           char *err, size_t err_cap) {
    if (a.kind == DX_SORT_FLOAT || b.kind == DX_SORT_FLOAT) {
        const DxFloatTheoryOps *ft = dx_get_float_theory();
        if (ft && ft->emit_binop && a.kind == DX_SORT_FLOAT && b.kind == DX_SORT_FLOAT && a.width == b.width) {
            *out = a;
            return 1;
        }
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
        if (dx_lit_fits_sort(n, target)) n->sort = target;
    } else if (n->kind == DX_ITE && n->sort.kind == DX_SORT_LIT_INT) {
        resolve_lit_sort(n->lhs, target);
        resolve_lit_sort(n->rhs, target);
        if (n->lhs && n->rhs &&
            n->lhs->sort.kind != DX_SORT_LIT_INT &&
            n->rhs->sort.kind != DX_SORT_LIT_INT)
            n->sort = target;
    } else if (n->kind == DX_UNOP && n->op == DOP_NEG &&
               n->sort.kind == DX_SORT_LIT_INT) {
        if (dx_lit_fits_sort(n, target) && n->lhs && dx_lit_fits_sort(n->lhs, target)) {
            n->sort = target;
            if (n->lhs->sort.kind == DX_SORT_LIT_INT)
                n->lhs->sort = target;
        }
    } else if (n->kind == DX_UNOP && n->op == DOP_BNOT &&
               n->sort.kind == DX_SORT_LIT_INT) {
        resolve_lit_sort(n->lhs, target);
        if (n->lhs && n->lhs->sort.kind != DX_SORT_LIT_INT) n->sort = target;
    } else if (n->kind == DX_BINOP && n->sort.kind == DX_SORT_LIT_INT &&
               !(n->op == DOP_OR || n->op == DOP_AND || (n->op >= DOP_EQ && n->op <= DOP_GE))) {
        resolve_lit_sort(n->lhs, target);
        resolve_lit_sort(n->rhs, target);
        if (n->lhs && n->rhs &&
            n->lhs->sort.kind != DX_SORT_LIT_INT &&
            n->rhs->sort.kind != DX_SORT_LIT_INT)
            n->sort = target;
    }
}

static int dx_has_slice_index(const DxNode *n) {
    if (!n) return 0;
    if (n->kind == DX_INDEX && n->lhs && n->lhs->mir_type &&
        n->lhs->mir_type->kind == MIR_TY_VIEW_SLICE)
        return 1;
    return dx_has_slice_index(n->cond) || dx_has_slice_index(n->lhs) || dx_has_slice_index(n->rhs);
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
            snprintf(err, err_cap, "array/seq index must be an integer expression");
            return 0;
        }
        if (n->rhs->sort.kind == DX_SORT_LIT_INT) {
            resolve_lit_sort(n->rhs, force_math_int
                                         ? (DxSort){ .kind = DX_SORT_INT }
                                         : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 });
        }
        if (n->lhs->sort.kind == DX_SORT_SEQ && n->sort.kind != DX_SORT_INT) {
            uint32_t ew = n->lhs->sort.width ? n->lhs->sort.width : 64u;
            n->sort = force_math_int ? (DxSort){ .kind = DX_SORT_INT }
                                     : (DxSort){ .kind = DX_SORT_BV, .width = ew, .is_signed = n->lhs->sort.is_signed };
        }
        return 1;
    case DX_SEQ_EMPTY:
        return 1;
    case DX_SEQ_CONTENTS:
        if (!dx_typecheck(n->lhs, force_math_int, err, err_cap)) return 0;
        return 1;
    case DX_SEQ_LEN:
        if (!dx_typecheck(n->lhs, force_math_int, err, err_cap)) return 0;
        if (n->lhs->sort.kind != DX_SORT_SEQ) {
            snprintf(err, err_cap, "seq length requires a seq<T> operand");
            return 0;
        }
        n->sort = force_math_int ? (DxSort){ .kind = DX_SORT_INT }
                                 : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
        return 1;
    case DX_SEQ_SLICE:
        if (!dx_typecheck(n->cond, force_math_int, err, err_cap)) return 0;
        if (!dx_typecheck(n->lhs, force_math_int, err, err_cap)) return 0;
        if (!dx_typecheck(n->rhs, force_math_int, err, err_cap)) return 0;
        if (n->cond->sort.kind != DX_SORT_SEQ) {
            snprintf(err, err_cap, "seq slice requires a seq<T> base");
            return 0;
        }
        n->sort = n->cond->sort;
        return 1;
    case DX_SEQ_CONCAT:
        if (!dx_typecheck(n->lhs, force_math_int, err, err_cap)) return 0;
        if (!dx_typecheck(n->rhs, force_math_int, err, err_cap)) return 0;
        if (n->lhs->sort.kind != DX_SORT_SEQ || n->rhs->sort.kind != DX_SORT_SEQ) {
            snprintf(err, err_cap, "seq concatenation requires two seq<T> operands");
            return 0;
        }
        if (n->lhs->sort.width == 0) n->sort = n->rhs->sort;
        else if (n->rhs->sort.width == 0) n->sort = n->lhs->sort;
        else if (n->lhs->sort.width == n->rhs->sort.width && n->lhs->sort.is_signed == n->rhs->sort.is_signed) n->sort = n->lhs->sort;
        else if (n->lhs->kind == DX_SEQ_EMPTY) n->sort = n->rhs->sort;
        else if (n->rhs->kind == DX_SEQ_EMPTY) n->sort = n->lhs->sort;
        else if (n->lhs->kind == DX_SEQ_PUSH && n->lhs->rhs && n->lhs->rhs->kind == DX_INT) {
            n->sort = n->rhs->sort;
            n->lhs->sort = n->rhs->sort;
            n->lhs->rhs->sort = (DxSort){ .kind = DX_SORT_BV, .width = n->rhs->sort.width, .is_signed = n->rhs->sort.is_signed };
        } else if (n->rhs->kind == DX_SEQ_PUSH && n->rhs->rhs && n->rhs->rhs->kind == DX_INT) {
            n->sort = n->lhs->sort;
            n->rhs->sort = n->lhs->sort;
            n->rhs->rhs->sort = (DxSort){ .kind = DX_SORT_BV, .width = n->lhs->sort.width, .is_signed = n->lhs->sort.is_signed };
        } else { snprintf(err, err_cap, "seq concatenation element types must match"); return 0; }
        return 1;
    case DX_SEQ_PUSH:
        if (!dx_typecheck(n->lhs, force_math_int, err, err_cap)) return 0;
        if (!dx_typecheck(n->rhs, force_math_int, err, err_cap)) return 0;
        if (n->lhs->sort.kind != DX_SORT_SEQ) {
            snprintf(err, err_cap, "seq_push first argument must be a seq<T>");
            return 0;
        }
        if (n->lhs->sort.width > 0) {
            DxSort es = { .kind = DX_SORT_BV, .width = n->lhs->sort.width, .is_signed = n->lhs->sort.is_signed };
            if (n->rhs->sort.kind == DX_SORT_LIT_INT) resolve_lit_sort(n->rhs, es);
            n->sort = n->lhs->sort;
        } else if (n->rhs->sort.kind == DX_SORT_LIT_INT) {
            n->sort = (DxSort){ .kind = DX_SORT_SEQ, .width = 0, .is_signed = 0 };
        } else {
            DxSort es = effective_sort(n->rhs);
            n->sort = (DxSort){ .kind = DX_SORT_SEQ, .width = es.width ? es.width : 64u, .is_signed = es.is_signed };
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
    case DX_CAST:
        if (!dx_typecheck(n->lhs, force_math_int, err, err_cap)) return 0;
        if (n->lhs->sort.kind == DX_SORT_LIT_INT && n->sort.kind == DX_SORT_BV) {
            resolve_lit_sort(n->lhs, n->sort);
            return 1;
        }
        if (n->lhs->sort.kind == DX_SORT_FLOAT || n->lhs->sort.kind == DX_SORT_SEQ ||
            n->lhs->sort.kind == DX_SORT_UNKNOWN) {
            snprintf(err, err_cap, "cast operand must be an integer or bool in verification contract");
            return 0;
        }
        return 1;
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
            const DxFloatTheoryOps *ft = dx_get_float_theory();
            if (ft && ft->emit_unop && n->op == DOP_NEG) {
                n->sort = n->lhs->sort;
                return 1;
            }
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
    case DX_FORALL:
    case DX_EXISTS:
        if (dx_has_slice_index(n->cond) || dx_has_slice_index(n->lhs) ||
            (n->kind == DX_EXISTS && dx_has_slice_index(n->rhs))) {
            snprintf(err, err_cap, "slice indexing in quantified expressions requires a forall body");
            return 0;
        }
        if (!dx_typecheck(n->cond, force_math_int, err, err_cap)) return 0;
        if (!dx_typecheck(n->lhs, force_math_int, err, err_cap)) return 0;
        if (!dx_typecheck(n->rhs, force_math_int, err, err_cap)) return 0;
        if (n->cond->sort.kind == DX_SORT_BOOL || n->cond->sort.kind == DX_SORT_FLOAT ||
            n->lhs->sort.kind == DX_SORT_BOOL || n->lhs->sort.kind == DX_SORT_FLOAT) {
            snprintf(err, err_cap, "quantifier range bounds must be integer expressions");
            return 0;
        }
        if (n->rhs->sort.kind != DX_SORT_BOOL) {
            snprintf(err, err_cap, "quantifier body must be boolean");
            return 0;
        }
        n->sort = (DxSort){ .kind = DX_SORT_BOOL };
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
            if (n->lhs->sort.kind == DX_SORT_SEQ && n->rhs->sort.kind == DX_SORT_SEQ) {
                n->sort = (DxSort){ .kind = DX_SORT_BOOL };
                return 1;
            }
            if (n->lhs->sort.kind == DX_SORT_BOOL && n->rhs->sort.kind == DX_SORT_BOOL) {
                n->sort = (DxSort){ .kind = DX_SORT_BOOL };
                return 1;
            }
        }
        if (n->op >= DOP_EQ && n->op <= DOP_GE) {
            DxSort common;
            DxSort left = n->lhs->sort, right = n->rhs->sort;
            if (left.kind == DX_SORT_BV && right.kind == DX_SORT_BV &&
                left.is_signed != right.is_signed) {
                common = dx_math_cmp_sort(n->lhs, n->rhs);
            } else if (!unify_int_sorts(left, right, force_math_int, &common, err, err_cap)) {
                return 0;
            }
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

static void dx_lower_seq_eq(Arena *arena, DxNode *n, int force_math_int) {
    if (!n) return;
    dx_lower_seq_eq(arena, n->cond, force_math_int);
    dx_lower_seq_eq(arena, n->lhs, force_math_int);
    dx_lower_seq_eq(arena, n->rhs, force_math_int);
    if (n->kind == DX_BINOP && (n->op == DOP_EQ || n->op == DOP_NE) &&
        n->lhs && n->rhs && n->lhs->sort.kind == DX_SORT_SEQ && n->rhs->sort.kind == DX_SORT_SEQ) {
        int is_ne = (n->op == DOP_NE);
        DxNode *s1 = n->lhs, *s2 = n->rhs;
        DxSort is = force_math_int ? (DxSort){ .kind = DX_SORT_INT }
                                   : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
        uint32_t ew = s1->sort.width ? s1->sort.width : (s2->sort.width ? s2->sort.width : 64u);
        int esgn = s1->sort.width ? s1->sort.is_signed : s2->sort.is_signed;
        DxSort es = force_math_int ? (DxSort){ .kind = DX_SORT_INT }
                                   : (DxSort){ .kind = DX_SORT_BV, .width = ew, .is_signed = esgn };
        const char *qvar = is_ne ? "_sqe" : "_sqi";
        DxNode *l1 = arena_alloc(arena, sizeof(*l1)); memset(l1, 0, sizeof(*l1));
        l1->kind = DX_SEQ_LEN; l1->lhs = s1; l1->sort = is;
        DxNode *l2 = arena_alloc(arena, sizeof(*l2)); memset(l2, 0, sizeof(*l2));
        l2->kind = DX_SEQ_LEN; l2->lhs = s2; l2->sort = is;
        DxNode *len_cmp = arena_alloc(arena, sizeof(*len_cmp)); memset(len_cmp, 0, sizeof(*len_cmp));
        len_cmp->kind = DX_BINOP; len_cmp->op = is_ne ? DOP_NE : DOP_EQ;
        len_cmp->lhs = l1; len_cmp->rhs = l2;
        len_cmp->sort = (DxSort){ .kind = DX_SORT_BOOL };
        DxNode *zero = arena_alloc(arena, sizeof(*zero)); memset(zero, 0, sizeof(*zero));
        zero->kind = DX_INT; zero->uval = 0; zero->sort = is;
        DxNode *l1b = arena_alloc(arena, sizeof(*l1b)); memset(l1b, 0, sizeof(*l1b));
        l1b->kind = DX_SEQ_LEN; l1b->lhs = s1; l1b->sort = is;
        DxNode *iv = arena_alloc(arena, sizeof(*iv)); memset(iv, 0, sizeof(*iv));
        iv->kind = DX_VAR; iv->name = qvar; iv->sort = is;
        DxNode *i1 = arena_alloc(arena, sizeof(*i1)); memset(i1, 0, sizeof(*i1));
        i1->kind = DX_INDEX; i1->lhs = s1; i1->rhs = iv; i1->sort = es;
        DxNode *i2 = arena_alloc(arena, sizeof(*i2)); memset(i2, 0, sizeof(*i2));
        i2->kind = DX_INDEX; i2->lhs = s2; i2->rhs = iv; i2->sort = es;
        DxNode *el_cmp = arena_alloc(arena, sizeof(*el_cmp)); memset(el_cmp, 0, sizeof(*el_cmp));
        el_cmp->kind = DX_BINOP; el_cmp->op = is_ne ? DOP_NE : DOP_EQ;
        el_cmp->lhs = i1; el_cmp->rhs = i2;
        el_cmp->sort = (DxSort){ .kind = DX_SORT_BOOL };
        DxNode *qnd = arena_alloc(arena, sizeof(*qnd)); memset(qnd, 0, sizeof(*qnd));
        qnd->kind = is_ne ? DX_EXISTS : DX_FORALL;
        qnd->name = qvar; qnd->cond = zero; qnd->lhs = l1b; qnd->rhs = el_cmp;
        qnd->uval = 0; qnd->sort = (DxSort){ .kind = DX_SORT_BOOL };
        n->kind = DX_BINOP; n->op = is_ne ? DOP_OR : DOP_AND;
        n->lhs = len_cmp; n->rhs = qnd;
        n->sort = (DxSort){ .kind = DX_SORT_BOOL };
    }
}

static DxNode *dx_negate_quant(Arena *arena, DxNode *n) {
    if (!n) return n;
    if (n->kind == DX_UNOP && n->op == DOP_NOT && n->lhs) return n->lhs;
    if (n->kind == DX_FORALL) {
        n->kind = DX_EXISTS;
        n->rhs = dx_negate_quant(arena, n->rhs);
        return n;
    }
    if (n->kind == DX_EXISTS) {
        n->kind = DX_FORALL;
        n->rhs = dx_negate_quant(arena, n->rhs);
        return n;
    }
    if (n->kind == DX_BINOP && (n->op == DOP_AND || n->op == DOP_OR)) {
        n->op = (n->op == DOP_AND) ? DOP_OR : DOP_AND;
        n->lhs = dx_negate_quant(arena, n->lhs);
        n->rhs = dx_negate_quant(arena, n->rhs);
        return n;
    }
    DxNode *neg = arena_alloc(arena, sizeof(*neg));
    memset(neg, 0, sizeof(*neg));
    neg->kind = DX_UNOP;
    neg->op = DOP_NOT;
    neg->lhs = n;
    neg->sort = (DxSort){ .kind = DX_SORT_BOOL };
    return neg;
}

static DxNode *dx_push_quant_neg(Arena *arena, DxNode *n) {
    if (!n) return n;
    if (n->kind == DX_UNOP && n->op == DOP_NOT && n->lhs &&
        (dx_has_forall(n->lhs) || dx_has_exists(n->lhs))) {
        return dx_push_quant_neg(arena, dx_negate_quant(arena, n->lhs));
    }
    if (n->kind == DX_BINOP && (n->op == DOP_AND || n->op == DOP_OR)) {
        n->lhs = dx_push_quant_neg(arena, n->lhs);
        n->rhs = dx_push_quant_neg(arena, n->rhs);
    } else if (n->kind == DX_FORALL || n->kind == DX_EXISTS) {
        n->rhs = dx_push_quant_neg(arena, n->rhs);
    }
    return n;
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
    DxNode *n = dx_parse_ternary(&dp);
    dx_skip_ws(&dp);
    if (!dp.failed && *dp.p != '\0') dx_fail(&dp, "trailing tokens in expression");
    if (dp.failed) {
        snprintf(err_buf, err_cap, "%s", dp.err);
        return 0;
    }
    if (!dx_typecheck(n, force_math_int, err_buf, err_cap)) return 0;
    dx_lower_seq_eq(arena, n, force_math_int);
    if (dx_has_forall(n) || dx_has_exists(n))
        n = dx_push_quant_neg(arena, n);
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

int dx_has_forall(const DxNode *n) {
    if (!n) return 0;
    if (n->kind == DX_FORALL) return 1;
    return dx_has_forall(n->cond) || dx_has_forall(n->lhs) || dx_has_forall(n->rhs);
}

int dx_has_exists(const DxNode *n) {
    if (!n) return 0;
    if (n->kind == DX_EXISTS) return 1;
    return dx_has_exists(n->cond) || dx_has_exists(n->lhs) || dx_has_exists(n->rhs);
}

static int dx_exists_pos_ok(const DxNode *n, int allow_ex) {
    if (!n) return 1;
    if (n->kind == DX_EXISTS) {
        if (!allow_ex) return 0;
        return !dx_has_exists(n->cond) && !dx_has_exists(n->lhs) && dx_exists_pos_ok(n->rhs, 1);
    }
    if (n->kind == DX_BINOP && (n->op == DOP_AND || n->op == DOP_OR)) {
        return dx_exists_pos_ok(n->lhs, allow_ex) && dx_exists_pos_ok(n->rhs, allow_ex);
    }
    return !dx_has_exists(n->cond) && !dx_has_exists(n->lhs) && !dx_has_exists(n->rhs);
}

int dx_exists_is_well_placed(const DxNode *n) {
    return dx_exists_pos_ok(n, 1);
}

static int dx_forall_pos_ok(const DxNode *n, int allow_forall) {
    if (!n) return 1;
    if (n->kind == DX_FORALL) {
        if (!allow_forall) return 0;
        return !dx_has_forall(n->cond) && !dx_has_forall(n->lhs) && dx_forall_pos_ok(n->rhs, 1);
    }
    if (n->kind == DX_BINOP && n->op == DOP_AND) {
        return dx_forall_pos_ok(n->lhs, allow_forall) && dx_forall_pos_ok(n->rhs, allow_forall);
    }
    if (n->kind == DX_BINOP && n->op == DOP_OR && allow_forall) {
        if (!dx_has_forall(n->lhs) && dx_forall_pos_ok(n->rhs, 1)) return 1;
        if (!dx_has_forall(n->rhs) && dx_forall_pos_ok(n->lhs, 1)) return 1;
        return 0;
    }
    return !dx_has_forall(n->cond) && !dx_has_forall(n->lhs) && !dx_has_forall(n->rhs);
}

int dx_forall_is_well_placed(const DxNode *n) {
    return dx_forall_pos_ok(n, 1);
}

int dx_mentions_any_output_ex(const DxNode *n, int ret_shadowed) {
    if (!n) return 0;
    if (n->is_post) return 1;
    if (n->kind == DX_VAR && n->name &&
        (!strcmp(n->name, "return") ||
         (!ret_shadowed && !strcmp(n->name, "ret")) ||
         !strcmp(n->name, "result") ||
         !strncmp(n->name, "post_", 5)))
        return 1;
    return dx_mentions_any_output_ex(n->cond, ret_shadowed) ||
           dx_mentions_any_output_ex(n->lhs, ret_shadowed) ||
           dx_mentions_any_output_ex(n->rhs, ret_shadowed);
}

int dx_mentions_any_output(const DxNode *n) {
    return dx_mentions_any_output_ex(n, 0);
}

const DxNode *find_subst(const char *name, const DxSubst *substs, uint32_t count) {
    for (uint32_t i = 0; i < count; ++i) {
        if (!strcmp(substs[i].name, name)) return substs[i].expr;
    }
    return NULL;
}

static void dx_fprint_u128_dec(FILE *f, const DxNode *n) {
    if (!n->has_uval_hi) {
        fprintf(f, "%llu", (unsigned long long)n->uval);
        return;
    }
    unsigned __int128 uv = (((unsigned __int128)n->uval_hi) << 64) |
                           (unsigned __int128)n->uval;
    char buf[48];
    char *p = buf + sizeof(buf) - 1;
    *p = '\0';
    if (uv == 0) *--p = '0';
    else while (uv > 0) { *--p = (char)('0' + (uv % 10u)); uv /= 10u; }
    fputs(p, f);
}

DxSort effective_sort(const DxNode *n) {
    if (n->sort.kind == DX_SORT_LIT_INT)
        return (DxSort){ .kind = DX_SORT_BV, .width = n->has_uval_hi ? 128u : 64u, .is_signed = 0 };
    return n->sort;
}

void dx_emit_smt_as_ex(FILE *f, const DxNode *n, DxSort target, const char *var_prefix,
                       const DxSubst *substs, uint32_t subst_count, int in_bv_wrap) {
    if (!n) { fputs("false", f); return; }
    DxSort src = effective_sort(n);
    if (n->sort.kind == DX_SORT_LIT_INT) {
        if (target.kind == DX_SORT_INT) {
            dx_fprint_u128_dec(f, n);
        } else if (target.kind == DX_SORT_BV) {
            if (n->kind == DX_INT) {
                fputs("(_ bv", f);
                dx_fprint_u128_dec(f, n);
                fprintf(f, " %u)", target.width);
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

