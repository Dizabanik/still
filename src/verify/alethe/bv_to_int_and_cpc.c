#include "alethe_internal.h"

static char *b2i_tr_expr(B2ICtx *ctx, const char *s, size_t len, int depth, B2ISort *sort_out);

static uint32_t b2i_intern_sort(B2ICtx *ctx, B2ISort s) {
    if (ctx->sort_cnt == ctx->sort_cap) {
        uint32_t nc = ctx->sort_cap ? ctx->sort_cap * 2u : 16u;
        B2ISort *ns = realloc(ctx->sorts, sizeof(*ns) * nc);
        if (!ns) { ctx->ok = 0; return 0; }
        ctx->sorts = ns;
        ctx->sort_cap = nc;
    }
    ctx->sorts[ctx->sort_cnt] = s;
    return ctx->sort_cnt++;
}

static int b2i_sort_eq(const B2ICtx *ctx, B2ISort a, B2ISort b) {
    if (a.kind != b.kind) return 0;
    if (a.kind == B2IS_BOOL) return 1;
    if (a.kind == B2IS_BV) return a.width == b.width;
    return b2i_sort_eq(ctx, ctx->sorts[a.idx_sort], ctx->sorts[b.idx_sort]) &&
           b2i_sort_eq(ctx, ctx->sorts[a.val_sort], ctx->sorts[b.val_sort]);
}

static void b2i_emit_sort(const B2ICtx *ctx, B2ISort s, FILE *f) {
    if (s.kind == B2IS_BOOL) fputs("Bool", f);
    else if (s.kind == B2IS_BV) fputs("Int", f);
    else {
        fputs("(Array ", f);
        b2i_emit_sort(ctx, ctx->sorts[s.idx_sort], f);
        fputc(' ', f);
        b2i_emit_sort(ctx, ctx->sorts[s.val_sort], f);
        fputc(')', f);
    }
}

static void fmt_pow2_256(uint32_t w, char buf[96]) {
    if (w <= 128u) { fmt_pow2(w, buf); return; }
    char d[96];
    d[0] = 1;
    uint32_t len = 1;
    for (uint32_t i = 0; i < w; ++i) {
        unsigned carry = 0;
        for (uint32_t j = 0; j < len; ++j) {
            unsigned v = (unsigned)d[j] * 2u + carry;
            d[j] = (char)(v % 10u);
            carry = v / 10u;
        }
        if (carry) d[len++] = (char)carry;
    }
    for (uint32_t j = 0; j < len; ++j) buf[j] = (char)('0' + d[len - 1u - j]);
    buf[len] = '\0';
}

static void fmt_pow2m1_256(uint32_t w, char buf[96]) {
    fmt_pow2_256(w, buf);
    size_t l = strlen(buf);
    for (size_t i = l; i > 0; --i) {
        if (buf[i - 1] > '0') { buf[i - 1]--; break; }
        buf[i - 1] = '9';
    }
}

static void b2i_add_range_assert(B2ICtx *ctx, const char *term, uint32_t width) {
    if (!term || width == 0 || width > 256u) return;
    for (uint32_t i = 0; i < ctx->rcnt; ++i) {
        if (ctx->rngs[i].width == width && !strcmp(ctx->rngs[i].term, term)) return;
    }
    if (ctx->rcnt == ctx->rcap) {
        uint32_t nc = ctx->rcap ? ctx->rcap * 2u : 16u;
        B2IRangeAssert *nr = realloc(ctx->rngs, sizeof(*nr) * nc);
        if (!nr) { ctx->ok = 0; return; }
        ctx->rngs = nr;
        ctx->rcap = nc;
    }
    ctx->rngs[ctx->rcnt].term = strdup(term);
    if (!ctx->rngs[ctx->rcnt].term) { ctx->ok = 0; return; }
    ctx->rngs[ctx->rcnt].width = width;
    ctx->rcnt++;
}

static const B2IFunc *b2i_find_func(const B2ICtx *ctx, const char *name) {
    for (uint32_t i = 0; i < ctx->fcnt; ++i)
        if (!strcmp(ctx->funcs[i].name, name)) return &ctx->funcs[i];
    return NULL;
}

static void b2i_ctx_free(B2ICtx *ctx) {
    free(ctx->syms);
    for (uint32_t i = 0; i < ctx->fcnt; ++i) free(ctx->funcs[i].arg_sorts);
    free(ctx->funcs);
    free(ctx->sorts);
    for (uint32_t i = 0; i < ctx->rcnt; ++i) free(ctx->rngs[i].term);
    free(ctx->rngs);
    memset(ctx, 0, sizeof(*ctx));
}

static void b2i_choose_prefix(B2ICtx *ctx, const char *src) {
    strcpy(ctx->prefix, "_wkyb2i_");
    while (strstr(src, ctx->prefix) != NULL) {
        size_t l = strlen(ctx->prefix);
        if (l + 2 >= sizeof(ctx->prefix)) { ctx->ok = 0; return; }
        ctx->prefix[l] = '_';
        ctx->prefix[l + 1] = '\0';
    }
}

static int b2i_parse_sort(B2ICtx *ctx, const char *s, size_t len, int depth, B2ISort *out) {
    memset(out, 0, sizeof(*out));
    if (depth > 8) return 0;
    while (len && isspace((unsigned char)*s)) { s++; len--; }
    while (len && isspace((unsigned char)s[len - 1])) len--;
    if (len == 4 && !memcmp(s, "Bool", 4)) {
        out->kind = B2IS_BOOL;
        return 1;
    }
    char *tmp = malloc(len + 1);
    if (!tmp) return 0;
    memcpy(tmp, s, len); tmp[len] = '\0';
    unsigned long w = 0;
    if (sscanf(tmp, "(_ BitVec %lu)", &w) == 1 && w >= 1ul && w <= 256ul) {
        free(tmp);
        out->kind = B2IS_BV;
        out->width = (uint32_t)w;
        out->max_val = bv_max_u128((uint32_t)w);
        return 1;
    }
    /* (Array S_idx S_val) */
    if (len >= 9 && s[0] == '(' && s[len - 1] == ')') {
        const char *q = tmp + 1;
        tmp[len - 1] = '\0';
        char kw[32];
        if (read_atom(NULL, &q, kw, sizeof(kw)) && !strcmp(kw, "Array")) {
            skip_ws_cmt(&q);
            const char *is_p = q;
            if (skip_sexpr(&q)) {
                size_t il = (size_t)(q - is_p);
                skip_ws_cmt(&q);
                const char *vs_p = q;
                if (skip_sexpr(&q)) {
                    size_t vl = (size_t)(q - vs_p);
                    skip_ws_cmt(&q);
                    if (*q == '\0') {
                        B2ISort is, vs;
                        if (b2i_parse_sort(ctx, is_p, il, depth + 1, &is) &&
                            b2i_parse_sort(ctx, vs_p, vl, depth + 1, &vs)) {
                            uint32_t idx_id = b2i_intern_sort(ctx, is);
                            uint32_t val_id = b2i_intern_sort(ctx, vs);
                            free(tmp);
                            if (!ctx->ok) return 0;
                            out->kind = B2IS_ARRAY;
                            out->idx_sort = idx_id;
                            out->val_sort = val_id;
                            ctx->has_array = 1;
                            return 1;
                        }
                    }
                }
            }
        }
    }
    free(tmp);
    return 0;
}

static int b2i_match_ext_call(const char *s, size_t len, int *is_signed_out,
                              unsigned long *k_out, const char **arg_out, size_t *alen_out) {
    while (len && isspace((unsigned char)*s)) { s++; len--; }
    while (len && isspace((unsigned char)s[len - 1])) len--;
    if (len < 6 || s[0] != '(' || s[len - 1] != ')') return 0;
    char *tmp = malloc(len + 1);
    if (!tmp) return 0;
    memcpy(tmp, s + 1, len - 2);
    tmp[len - 2] = '\0';
    const char *q = tmp;
    skip_ws_cmt(&q);
    if (*q != '(') { free(tmp); return 0; }
    const char *op_s = q;
    if (!skip_sexpr(&q)) { free(tmp); return 0; }
    size_t op_l = (size_t)(q - op_s);
    skip_ws_cmt(&q);
    const char *arg_s = q;
    if (!skip_sexpr(&q)) { free(tmp); return 0; }
    size_t arg_l = (size_t)(q - arg_s);
    skip_ws_cmt(&q);
    if (*q != '\0' || op_l >= 96) { free(tmp); return 0; }
    char optxt[96];
    memcpy(optxt, op_s, op_l); optxt[op_l] = '\0';
    unsigned long k = 0;
    int sgn = -1;
    if (sscanf(optxt, "(_ sign_extend %lu)", &k) == 1) sgn = 1;
    else if (sscanf(optxt, "(_ zero_extend %lu)", &k) == 1) sgn = 0;
    if (sgn < 0) { free(tmp); return 0; }
    *is_signed_out = sgn;
    *k_out = k;
    *arg_out = s + 1 + (arg_s - tmp);
    *alen_out = arg_l;
    free(tmp);
    return 1;
}

static int b2i_same_trimmed(const char *a, size_t al, const char *b, size_t bl) {
    while (al && isspace((unsigned char)*a)) { a++; al--; }
    while (al && isspace((unsigned char)a[al - 1])) al--;
    while (bl && isspace((unsigned char)*b)) { b++; bl--; }
    while (bl && isspace((unsigned char)b[bl - 1])) bl--;
    return al == bl && !memcmp(a, b, al);
}


/* Match exact canonical BV mul-no-overflow check:
 *   (= (bvmul ((_ {sign,zero}_extend W) A) ((_ {sign,zero}_extend W) B))
 *      ((_ {sign,zero}_extend W) (bvmul A B)))   [or alias / swapped]
 * and emit exact non-wrapping Int range predicate. */
static char *b2i_try_mul_no_ovf(B2ICtx *ctx, const char *lhs, size_t llen,
                                const char *rhs, size_t rlen, int depth, B2ISort *sort_out) {
    for (int side = 0; side < 2; ++side) {
        const char *m_expr = side ? rhs : lhs; size_t m_len = side ? rlen : llen;
        const char *e_expr = side ? lhs : rhs; size_t e_len = side ? llen : rlen;
        /* Pattern 1: (= ((_ extract (2W-1) W) (bvmul ((_ zero_extend W) A) ((_ zero_extend W) B))) (_ bv0 W)) */
        unsigned __int128 zv = 0; uint32_t zw = 0;
        if (parse_bv_const_u128(e_expr, e_len, &zv, &zw) && zv == 0 && zw >= 1u && zw <= 64u) {
            size_t ml = m_len; const char *ms = m_expr;
            while (ml && isspace((unsigned char)*ms)) { ms++; ml--; }
            while (ml && isspace((unsigned char)ms[ml - 1])) ml--;
            if (ml >= 10 && ms[0] == '(' && ms[ml - 1] == ')') {
                char *tmp = malloc(ml + 1);
                if (tmp) {
                    memcpy(tmp, ms + 1, ml - 2); tmp[ml - 2] = '\0';
                    const char *q = tmp;
                    skip_ws_cmt(&q);
                    if (*q == '(') {
                        const char *ops = q;
                        if (skip_sexpr(&q)) {
                            size_t opl = (size_t)(q - ops);
                            skip_ws_cmt(&q);
                            const char *args = q;
                            if (skip_sexpr(&q)) {
                                size_t argl = (size_t)(q - args);
                                skip_ws_cmt(&q);
                                unsigned long hi = 0, lo = 0;
                                if (*q == '\0' && opl < 64) {
                                    char opt[64]; memcpy(opt, ops, opl); opt[opl] = '\0';
                                    if (sscanf(opt, "(_ extract %lu %lu)", &hi, &lo) == 2 &&
                                        lo == zw && hi == 2ul * zw - 1ul) {
                                        const char *orig_arg = ms + 1 + (args - tmp);
                                        char mh[32];
                                        const char *ma0 = NULL, *ma1 = NULL; size_t ml0 = 0, ml1 = 0; int mna = 0;
                                        if (parse_sexpr_head_args(orig_arg, argl, mh, sizeof(mh), &ma0, &ml0, &ma1, &ml1, &mna) &&
                                            mna == 2 && !strcmp(mh, "bvmul")) {
                                            int s0 = 0, s1 = 0; unsigned long k0 = 0, k1 = 0;
                                            const char *a0 = NULL, *a1 = NULL; size_t al0 = 0, al1 = 0;
                                            if (b2i_match_ext_call(ma0, ml0, &s0, &k0, &a0, &al0) &&
                                                b2i_match_ext_call(ma1, ml1, &s1, &k1, &a1, &al1) &&
                                                s0 == 0 && s1 == 0 && k0 == zw && k1 == zw) {
                                                B2ISort sa, sb;
                                                char *ta = b2i_tr_expr(ctx, a0, al0, depth + 1, &sa);
                                                char *tb = b2i_tr_expr(ctx, a1, al1, depth + 1, &sb);
                                                free(tmp);
                                                if (!ta || !tb || !ctx->ok) { free(ta); free(tb); ctx->ok = 0; return NULL; }
                                                if (sa.kind == B2IS_BV && sb.kind == B2IS_BV && sa.width == zw && sb.width == zw) {
                                                    if (!sa.is_const && !sb.is_const) ctx->has_nonlinear = 1;
                                                    char mb[48]; fmt_pow2(zw, mb);
                                                    char *out = NULL; size_t osz = 0;
                                                    FILE *f = open_memstream(&out, &osz);
                                                    if (!f) { free(ta); free(tb); ctx->ok = 0; return NULL; }
                                                    fprintf(f, "(< (* %s %s) %s)", ta, tb, mb);
                                                    fclose(f);
                                                    free(ta); free(tb);
                                                    *sort_out = (B2ISort){ .kind = B2IS_BOOL };
                                                    return out;
                                                }
                                                free(ta); free(tb);
                                                tmp = NULL;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    free(tmp);
                }
            }
        }
        /* Pattern 2: (= (bvmul ((_ {sign,zero}_extend W) A) ((_ {sign,zero}_extend W) B)) ((_ {sign,zero}_extend W) (bvmul A B))) */
        char mh[32];
        const char *ma0 = NULL, *ma1 = NULL; size_t ml0 = 0, ml1 = 0; int mna = 0;
        if (!parse_sexpr_head_args(m_expr, m_len, mh, sizeof(mh), &ma0, &ml0, &ma1, &ml1, &mna) ||
            mna != 2 || strcmp(mh, "bvmul"))
            continue;
        int s0 = 0, s1 = 0, se = 0;
        unsigned long k0 = 0, k1 = 0, ke = 0;
        const char *a0 = NULL, *a1 = NULL, *ae = NULL; size_t al0 = 0, al1 = 0, ale = 0;
        if (!b2i_match_ext_call(ma0, ml0, &s0, &k0, &a0, &al0) ||
            !b2i_match_ext_call(ma1, ml1, &s1, &k1, &a1, &al1) ||
            !b2i_match_ext_call(e_expr, e_len, &se, &ke, &ae, &ale))
            continue;
        if (s0 != s1 || s0 != se || k0 != k1 || k0 != ke || k0 < 1ul || k0 > 64ul)
            continue;
        /* Follow 0-ary define-fun alias on `ae` (e.g. `_t0 = (bvmul A B)`). */
        const char *c_expr = ae; size_t c_len = ale;
        for (int ad = 0; ad < 4; ++ad) {
            while (c_len && isspace((unsigned char)*c_expr)) { c_expr++; c_len--; }
            while (c_len && isspace((unsigned char)c_expr[c_len - 1])) c_len--;
            if (c_len == 0 || c_len >= 128 || c_expr[0] == '(') break;
            char aname[128]; memcpy(aname, c_expr, c_len); aname[c_len] = '\0';
            const B2ISym *sym = b2i_find_sym(ctx, aname);
            if (!sym || !sym->raw_body) break;
            c_expr = sym->raw_body; c_len = sym->raw_body_len;
        }
        char ch[32];
        const char *ca0 = NULL, *ca1 = NULL; size_t cl0 = 0, cl1 = 0; int cna = 0;
        if (!parse_sexpr_head_args(c_expr, c_len, ch, sizeof(ch), &ca0, &cl0, &ca1, &cl1, &cna) ||
            cna != 2 || strcmp(ch, "bvmul"))
            continue;
        int match = (b2i_same_trimmed(a0, al0, ca0, cl0) && b2i_same_trimmed(a1, al1, ca1, cl1)) ||
                    (b2i_same_trimmed(a0, al0, ca1, cl1) && b2i_same_trimmed(a1, al1, ca0, cl0));
        if (!match) continue;
        B2ISort sa, sb;
        char *ta = b2i_tr_expr(ctx, a0, al0, depth + 1, &sa);
        char *tb = b2i_tr_expr(ctx, a1, al1, depth + 1, &sb);
        if (!ta || !tb || !ctx->ok) {
            free(ta); free(tb);
            ctx->ok = 0;
            return NULL;
        }
        if (sa.kind != B2IS_BV || sb.kind != B2IS_BV || sa.width != sb.width || sa.width != k0) {
            free(ta); free(tb);
            return NULL;
        }
        uint32_t w = sa.width;
        if (!sa.is_const && !sb.is_const) ctx->has_nonlinear = 1;
        char *out = NULL; size_t osz = 0;
        FILE *f = open_memstream(&out, &osz);
        if (!f) { free(ta); free(tb); ctx->ok = 0; return NULL; }
        if (se) {
            char hb[48]; fmt_pow2(w - 1u, hb);
            if (ctx->signed_mode) {
                fprintf(f, "(and (<= (- 0 %s) (* %s %s)) (< (* %s %s) %s))",
                        hb, ta, tb, ta, tb, hb);
            } else {
                ctx->signed_widths[w] = 1;
                fprintf(f, "(and (<= (- 0 %s) (* (%ss%u %s) (%ss%u %s))) (< (* (%ss%u %s) (%ss%u %s)) %s))",
                        hb, ctx->prefix, w, ta, ctx->prefix, w, tb,
                        ctx->prefix, w, ta, ctx->prefix, w, tb, hb);
            }
        } else {
            char mb[48]; fmt_pow2(w, mb);
            fprintf(f, "(< (* %s %s) %s)", ta, tb, mb);
        }
        fclose(f);
        free(ta); free(tb);
        *sort_out = (B2ISort){ .kind = B2IS_BOOL };
        return out;
    }
    return NULL;
}

static uint32_t b2i_signed_bits_of_const(unsigned __int128 v, uint32_t w) {
    int neg = 0;
    unsigned __int128 mag = v;
    if (w >= 1u && w <= 128u) {
        unsigned __int128 half = pow2_u128(w - 1u);
        if (v >= half) {
            neg = 1;
            mag = (w == 128u) ? ((~v) + 1u) : (pow2_u128(w) - v);
        }
    }
    /* Find smallest b >= 1 such that mag <= 2^(b-1) - (neg ? 0 : 1). */
    for (uint32_t b = 1u; b <= 128u; ++b) {
        unsigned __int128 lim = pow2_u128(b - 1u);
        if (neg ? (mag <= lim) : (mag < lim)) return b;
    }
    return 128u;
}

static uint32_t b2i_eff_sbits(B2ISort s) {
    if (s.sbits >= 1u && s.sbits <= s.width) return s.sbits;
    return s.width ? s.width : 256u;
}

static char *b2i_fmt_const(const B2ICtx *ctx, unsigned __int128 v, uint32_t w) {
    char nbuf[48];
    if (ctx->signed_mode && w >= 1u && w <= 128u) {
        unsigned __int128 half = pow2_u128(w - 1u);
        if (v >= half) {
            unsigned __int128 mag = (w == 128u) ? ((~v) + 1u) : (pow2_u128(w) - v);
            fmt_u128(mag, nbuf);
            char *out = malloc(strlen(nbuf) + 8);
            if (!out) return NULL;
            sprintf(out, "(- %s)", nbuf);
            return out;
        }
    }
    fmt_u128(v, nbuf);
    return strdup(nbuf);
}

static char *b2i_tr_expr(B2ICtx *ctx, const char *s, size_t len, int depth, B2ISort *sort_out) {
    if (!ctx->ok || depth > 64) { ctx->ok = 0; return NULL; }
    while (len && isspace((unsigned char)*s)) { s++; len--; }
    while (len && isspace((unsigned char)s[len - 1])) len--;
    if (len == 0) { ctx->ok = 0; return NULL; }

    if (s[0] != '(') {
        char atom[128];
        if (len >= sizeof(atom)) { ctx->ok = 0; return NULL; }
        memcpy(atom, s, len); atom[len] = '\0';
        if (!strcmp(atom, "true") || !strcmp(atom, "false")) {
            *sort_out = (B2ISort){ .kind = B2IS_BOOL, .is_const = 1, .cval = (!strcmp(atom, "true") ? 1u : 0u) };
            return strdup(atom);
        }
        unsigned __int128 cv = 0; uint32_t cw = 0;
        if (parse_bv_const_u128(atom, len, &cv, &cw)) {
            *sort_out = (B2ISort){ .kind = B2IS_BV, .width = cw, .is_const = 1, .cval = cv, .max_val = cv };
            return b2i_fmt_const(ctx, cv, cw);
        }
        const B2ISym *sym = b2i_find_sym(ctx, atom);
        if (!sym) { ctx->ok = 0; return NULL; }
        *sort_out = sym->sort;
        sort_out->is_const = 0;
        return strdup(atom);
    }

    char *buf = malloc(len + 1);
    if (!buf) { ctx->ok = 0; return NULL; }
    memcpy(buf, s + 1, len - 2);
    buf[len - 2] = '\0';
    const char *q = buf;
    skip_ws_cmt(&q);
    if (*q == '\0') { free(buf); ctx->ok = 0; return NULL; }

    /* Handle indexed operator `(_ bvN W)` / `((_ zero_extend K) e)` / `((_ sign_extend K) e)`. */
    if (*q == '(') {
        const char *op_s = q;
        if (!skip_sexpr(&q)) { free(buf); ctx->ok = 0; return NULL; }
        size_t op_l = (size_t)(q - op_s);
        skip_ws_cmt(&q);
        const char *arg_s = q;
        if (!skip_sexpr(&q)) { free(buf); ctx->ok = 0; return NULL; }
        size_t arg_l = (size_t)(q - arg_s);
        skip_ws_cmt(&q);
        if (*q != '\0') { free(buf); ctx->ok = 0; return NULL; }

        char optxt[96];
        if (op_l >= sizeof(optxt)) { free(buf); ctx->ok = 0; return NULL; }
        memcpy(optxt, op_s, op_l); optxt[op_l] = '\0';
        unsigned long k = 0, hi = 0, lo = 0;
        int is_zext = (sscanf(optxt, "(_ zero_extend %lu)", &k) == 1);
        int is_sext = (!is_zext && sscanf(optxt, "(_ sign_extend %lu)", &k) == 1);
        int is_ext = (!is_zext && !is_sext && sscanf(optxt, "(_ extract %lu %lu)", &hi, &lo) == 2);
        if (!is_zext && !is_sext && !is_ext) { free(buf); ctx->ok = 0; return NULL; }
        B2ISort as;
        char *ae = b2i_tr_expr(ctx, arg_s, arg_l, depth + 1, &as);
        free(buf);
        if (!ae || as.kind != B2IS_BV || as.width == 0) {
            free(ae); ctx->ok = 0; return NULL;
        }
        if (is_ext) {
            if (lo > hi || hi >= as.width) { free(ae); ctx->ok = 0; return NULL; }
            uint32_t nw = (uint32_t)(hi - lo + 1ul);
            *sort_out = (B2ISort){ .kind = B2IS_BV, .width = nw, .is_const = 0, .max_val = bv_max_u128(nw) };
            if (lo == 0 && hi == as.width - 1u) {
                sort_out->max_val = as.max_val;
                return ae;
            }
            char *out = NULL; size_t osz = 0;
            FILE *f = open_memstream(&out, &osz);
            if (!f) { free(ae); ctx->ok = 0; return NULL; }
            if (hi == as.width - 1u) {
                char lb[48]; fmt_pow2((uint32_t)lo, lb);
                fprintf(f, "(div %s %s)", ae, lb);
            } else if (lo == 0) {
                char mb[48]; fmt_pow2(nw, mb);
                fprintf(f, "(mod %s %s)", ae, mb);
            } else {
                char lb[48], mb[48];
                fmt_pow2((uint32_t)lo, lb);
                fmt_pow2(nw, mb);
                fprintf(f, "(mod (div %s %s) %s)", ae, lb, mb);
            }
            fclose(f);
            free(ae);
            return out;
        }
        if (as.width + k > 256u) {
            free(ae); ctx->ok = 0; return NULL;
        }
        uint32_t nw = as.width + (uint32_t)k;
        if (is_zext || k == 0 || (is_sext && ctx->signed_mode)) {
            uint32_t sb = is_sext ? b2i_eff_sbits(as) : (as.sbits && as.sbits < nw ? as.sbits + 1u : nw);
            if (is_zext && !ctx->signed_mode) sb = 0;
            *sort_out = (B2ISort){ .kind = B2IS_BV, .width = nw, .is_const = 0,
                                   .max_val = (is_sext ? bv_max_u128(nw) : as.max_val),
                                   .sbits = (k == 0 ? as.sbits : sb) };
            return ae;
        }
        if (as.width > 256u) { free(ae); ctx->ok = 0; return NULL; }
        ctx->signed_widths[as.width] = 1;
        char mbuf[96]; fmt_pow2_256(nw, mbuf);
        char *out = NULL; size_t osz = 0;
        FILE *f = open_memstream(&out, &osz);
        if (!f) { free(ae); ctx->ok = 0; return NULL; }
        fprintf(f, "(mod (%ss%u %s) %s)", ctx->prefix, as.width, ae, mbuf);
        fclose(f);
        free(ae);
        *sort_out = (B2ISort){ .kind = B2IS_BV, .width = nw, .is_const = 0, .max_val = bv_max_u128(nw) };
        return out;
    }

    char head[128];
    if (!read_atom(NULL, &q, head, sizeof(head))) { free(buf); ctx->ok = 0; return NULL; }
    if (!strcmp(head, "_")) {
        unsigned __int128 v = 0; uint32_t w = 0;
        free(buf);
        if (!parse_bv_const_u128(s, len, &v, &w)) { ctx->ok = 0; return NULL; }
        *sort_out = (B2ISort){ .kind = B2IS_BV, .width = w, .is_const = 1, .cval = v, .max_val = v,
                               .sbits = ctx->signed_mode ? b2i_signed_bits_of_const(v, w) : 0 };
        return b2i_fmt_const(ctx, v, w);
    }

    /* Collect arguments. */
    const char *asts[64];
    size_t alens[64];
    int na = 0;
    for (;;) {
        skip_ws_cmt(&q);
        if (!*q) break;
        if (na >= 64) { free(buf); ctx->ok = 0; return NULL; }
        asts[na] = q;
        if (!skip_sexpr(&q)) { free(buf); ctx->ok = 0; return NULL; }
        alens[na] = (size_t)(q - asts[na]);
        na++;
    }
    if (!strcmp(head, "=") && na == 2) {
        char *mopt = b2i_try_mul_no_ovf(ctx, asts[0], alens[0], asts[1], alens[1], depth, sort_out);
        if (mopt) {
            free(buf);
            return mopt;
        }
        if (!ctx->ok) { free(buf); return NULL; }
    }
    char *aes[64] = {0};
    B2ISort ass[64];
    for (int i = 0; i < na; ++i) {
        aes[i] = b2i_tr_expr(ctx, asts[i], alens[i], depth + 1, &ass[i]);
        if (!aes[i] || !ctx->ok) {
            for (int j = 0; j <= i; ++j) free(aes[j]);
            free(buf); ctx->ok = 0; return NULL;
        }
    }
    free(buf);

    char *out = NULL; size_t osz = 0;
    FILE *f = open_memstream(&out, &osz);
    if (!f) {
        for (int i = 0; i < na; ++i) free(aes[i]);
        ctx->ok = 0; return NULL;
    }

    int ok = 0;
    const B2IFunc *uf = b2i_find_func(ctx, head);
    if (uf && (uint32_t)na == uf->nargs) {
        ok = 1;
        for (int i = 0; i < na; ++i)
            if (!b2i_sort_eq(ctx, ass[i], uf->arg_sorts[i])) ok = 0;
        if (ok) {
            if (na == 0) fputs(head, f);
            else {
                fprintf(f, "(%s", head);
                for (int i = 0; i < na; ++i) fprintf(f, " %s", aes[i]);
                fputc(')', f);
            }
            *sort_out = uf->ret_sort;
            sort_out->is_const = 0;
            if (sort_out->kind == B2IS_BV) sort_out->max_val = bv_max_u128(sort_out->width);
            ctx->has_uf = 1;
        }
    } else if ((!strcmp(head, "not") && na == 1 && ass[0].kind == B2IS_BOOL) ||
               ((!strcmp(head, "and") || !strcmp(head, "or") || !strcmp(head, "=>") || !strcmp(head, "xor")) && na >= 1)) {
        ok = 1;
        for (int i = 0; i < na; ++i) if (ass[i].kind != B2IS_BOOL) ok = 0;
        if (ok) {
            fprintf(f, "(%s", head);
            for (int i = 0; i < na; ++i) fprintf(f, " %s", aes[i]);
            fputc(')', f);
            *sort_out = (B2ISort){ .kind = B2IS_BOOL };
        }
    } else if (!strcmp(head, "ite") && na == 3 && ass[0].kind == B2IS_BOOL &&
               b2i_sort_eq(ctx, ass[1], ass[2])) {
        fprintf(f, "(ite %s %s %s)", aes[0], aes[1], aes[2]);
        *sort_out = ass[1];
        sort_out->is_const = 0;
        if (ass[1].kind == B2IS_BV)
            sort_out->max_val = ass[1].max_val > ass[2].max_val ? ass[1].max_val : ass[2].max_val;
        ok = 1;
    } else if ((!strcmp(head, "=") || !strcmp(head, "distinct")) && na >= 2) {
        /* Reject Array equality/distinct so unconstrained out-of-range Int keys stay sound. */
        ok = (ass[0].kind != B2IS_ARRAY);
        for (int i = 1; i < na && ok; ++i)
            if (!b2i_sort_eq(ctx, ass[i], ass[0])) ok = 0;
        if (ok) {
            fprintf(f, "(%s", head);
            for (int i = 0; i < na; ++i) fprintf(f, " %s", aes[i]);
            fputc(')', f);
            *sort_out = (B2ISort){ .kind = B2IS_BOOL };
        }
    } else if (!strcmp(head, "select") && na == 2 && ass[0].kind == B2IS_ARRAY &&
               b2i_sort_eq(ctx, ctx->sorts[ass[0].idx_sort], ass[1])) {
        fprintf(f, "(select %s %s)", aes[0], aes[1]);
        *sort_out = ctx->sorts[ass[0].val_sort];
        sort_out->is_const = 0;
        if (sort_out->kind == B2IS_BV) sort_out->max_val = bv_max_u128(sort_out->width);
        ctx->has_array = 1;
        ok = 1;
    } else if (!strcmp(head, "store") && na == 3 && ass[0].kind == B2IS_ARRAY &&
               b2i_sort_eq(ctx, ctx->sorts[ass[0].idx_sort], ass[1]) &&
               b2i_sort_eq(ctx, ctx->sorts[ass[0].val_sort], ass[2])) {
        fprintf(f, "(store %s %s %s)", aes[0], aes[1], aes[2]);
        *sort_out = ass[0];
        sort_out->is_const = 0;
        ctx->has_array = 1;
        ok = 1;
    } else if (!strcmp(head, "concat") && na == 2 && !ctx->signed_mode &&
               ass[0].kind == B2IS_BV && ass[1].kind == B2IS_BV &&
               ass[0].width + ass[1].width <= 128u) {
        uint32_t nw = ass[0].width + ass[1].width;
        char pb[48]; fmt_pow2(ass[1].width, pb);
        fprintf(f, "(+ (* %s %s) %s)", aes[0], pb, aes[1]);
        unsigned __int128 mv = bv_max_u128(nw);
        if (nw < 128u) {
            unsigned __int128 hi_part = ass[0].max_val << ass[1].width;
            mv = hi_part + ass[1].max_val;
        }
        *sort_out = (B2ISort){ .kind = B2IS_BV, .width = nw, .max_val = mv };
        ok = 1;
    } else if (na == 2 && ass[0].kind == B2IS_BV && ass[1].kind == B2IS_BV && ass[0].width == ass[1].width) {
        uint32_t w = ass[0].width;
        const char *uop = !strcmp(head, "bvult") ? "<" : !strcmp(head, "bvule") ? "<=" :
                          !strcmp(head, "bvugt") ? ">" : !strcmp(head, "bvuge") ? ">=" : NULL;
        const char *sop = !strcmp(head, "bvslt") ? "<" : !strcmp(head, "bvsle") ? "<=" :
                          !strcmp(head, "bvsgt") ? ">" : !strcmp(head, "bvsge") ? ">=" : NULL;
        if (uop) {
            fprintf(f, "(%s %s %s)", uop, aes[0], aes[1]);
            *sort_out = (B2ISort){ .kind = B2IS_BOOL };
            ok = 1;
        } else if (sop && w <= 256u) {
            if (ctx->signed_mode) {
                fprintf(f, "(%s %s %s)", sop, aes[0], aes[1]);
            } else {
                ctx->signed_widths[w] = 1;
                fprintf(f, "(%s (%ss%u %s) (%ss%u %s))", sop, ctx->prefix, w, aes[0], ctx->prefix, w, aes[1]);
            }
            *sort_out = (B2ISort){ .kind = B2IS_BOOL };
            ok = 1;
        } else if (!strcmp(head, "bvadd") || !strcmp(head, "bvsub") || !strcmp(head, "bvmul")) {
            char mbuf[96]; fmt_pow2_256(w, mbuf);
            const char *iop = !strcmp(head, "bvadd") ? "+" : !strcmp(head, "bvsub") ? "-" : "*";
            if (ctx->signed_mode) {
                char hb[96]; fmt_pow2_256(w - 1u, hb);
                if (!strcmp(head, "bvmul") && !ass[0].is_const && !ass[1].is_const)
                    ctx->has_nonlinear = 1;
                uint32_t sa = b2i_eff_sbits(ass[0]), sb = b2i_eff_sbits(ass[1]);
                uint32_t need = !strcmp(head, "bvmul") ? (sa + sb) : ((sa >= sb ? sa : sb) + 1u);
                if (need <= w) {
                    fprintf(f, "(%s %s %s)", iop, aes[0], aes[1]);
                    *sort_out = (B2ISort){ .kind = B2IS_BV, .width = w, .max_val = bv_max_u128(w), .sbits = need };
                } else {
                    fprintf(f, "(- (mod (+ (%s %s %s) %s) %s) %s)", iop, aes[0], aes[1], hb, mbuf, hb);
                    *sort_out = (B2ISort){ .kind = B2IS_BV, .width = w, .max_val = bv_max_u128(w), .sbits = w };
                }
                ok = 1;
            } else {
                int no_wrap = 0;
                unsigned __int128 out_max = bv_max_u128(w);
                if (!strcmp(head, "bvmul") && !ass[0].is_const && !ass[1].is_const) ctx->has_nonlinear = 1;
                if (w < 128u) {
                    unsigned __int128 max_w = bv_max_u128(w);
                    if (!strcmp(head, "bvadd") && ass[0].max_val <= max_w - ass[1].max_val) {
                        no_wrap = 1;
                        out_max = ass[0].max_val + ass[1].max_val;
                    } else if (!strcmp(head, "bvmul")) {
                        if (ass[0].max_val == 0 || ass[1].max_val == 0) {
                            no_wrap = 1; out_max = 0;
                        } else if (ass[0].max_val <= max_w / ass[1].max_val) {
                            no_wrap = 1; out_max = ass[0].max_val * ass[1].max_val;
                        }
                    }
                }
                if (no_wrap) fprintf(f, "(%s %s %s)", iop, aes[0], aes[1]);
                else fprintf(f, "(mod (%s %s %s) %s)", iop, aes[0], aes[1], mbuf);
                *sort_out = (B2ISort){ .kind = B2IS_BV, .width = w, .max_val = out_max };
                ok = 1;
            }
        } else if (!strcmp(head, "bvudiv")) {
            if (!ass[1].is_const) ctx->has_nonlinear = 1;
            if (ass[1].is_const && ass[1].cval > 0) {
                fprintf(f, "(div %s %s)", aes[0], aes[1]);
                *sort_out = (B2ISort){ .kind = B2IS_BV, .width = w, .max_val = ass[0].max_val / ass[1].cval };
            } else {
                char maxb[96]; fmt_pow2m1_256(w, maxb);
                fprintf(f, "(ite (= %s 0) %s (div %s %s))", aes[1], maxb, aes[0], aes[1]);
                *sort_out = (B2ISort){ .kind = B2IS_BV, .width = w, .max_val = bv_max_u128(w) };
            }
            ok = 1;
        } else if (!strcmp(head, "bvurem")) {
            if (!ass[1].is_const) ctx->has_nonlinear = 1;
            if (ass[1].is_const && ass[1].cval > 0) {
                fprintf(f, "(mod %s %s)", aes[0], aes[1]);
                unsigned __int128 mv = ass[0].max_val < ass[1].cval - 1u ? ass[0].max_val : ass[1].cval - 1u;
                *sort_out = (B2ISort){ .kind = B2IS_BV, .width = w, .max_val = mv };
            } else {
                fprintf(f, "(ite (= %s 0) %s (mod %s %s))", aes[1], aes[0], aes[0], aes[1]);
                *sort_out = (B2ISort){ .kind = B2IS_BV, .width = w, .max_val = ass[0].max_val };
            }
            ok = 1;
        } else if ((!strcmp(head, "bvsdiv") || !strcmp(head, "bvsrem")) && w <= 256u &&
                   (ctx->signed_mode || (ass[1].is_const && ass[1].cval > 0 && w < 128u &&
                                         ass[1].cval < pow2_u128(w - 1u)))) {
            int is_div = !strcmp(head, "bvsdiv");
            int const_pos = (ass[1].is_const && ass[1].cval > 0 && w < 128u &&
                             ass[1].cval < pow2_u128(w - 1u));
            char sa_buf[128], mbuf[96];
            const char *sa_l = "", *sa_r = "";
            if (!ctx->signed_mode) {
                ctx->signed_widths[w] = 1;
                fmt_pow2_256(w, mbuf);
                snprintf(sa_buf, sizeof(sa_buf), "(%ss%u ", ctx->prefix, w);
                sa_l = sa_buf;
                sa_r = ")";
                fputs("(mod ", f);
            }
            if (const_pos) {
                char cb[48]; fmt_u128(ass[1].cval, cb);
                const char *iop = is_div ? "div" : "mod";
                fprintf(f, "(ite (< %s%s%s 0) (- 0 (%s (- 0 %s%s%s) %s)) (%s %s%s%s %s))",
                        sa_l, aes[0], sa_r, iop, sa_l, aes[0], sa_r, cb, iop, sa_l, aes[0], sa_r, cb);
            } else {
                ctx->has_nonlinear = 1; /* helper define-fun divides by formal parameter b */
                if (is_div) {
                    ctx->sdiv_widths[w] = 1;
                    fprintf(f, "(%ssdiv%u %s%s%s %s%s%s)", ctx->prefix, w, sa_l, aes[0], sa_r, sa_l, aes[1], sa_r);
                } else {
                    ctx->srem_widths[w] = 1;
                    fprintf(f, "(%ssrem%u %s%s%s %s%s%s)", ctx->prefix, w, sa_l, aes[0], sa_r, sa_l, aes[1], sa_r);
                }
            }
            if (!ctx->signed_mode) fprintf(f, " %s)", mbuf);
            *sort_out = (B2ISort){ .kind = B2IS_BV, .width = w, .max_val = bv_max_u128(w),
                                   .sbits = ctx->signed_mode ? w : 0 };
            ok = 1;
        } else if (!strcmp(head, "bvshl") && ass[1].is_const && w < 128u) {
            unsigned __int128 sh = ass[1].cval;
            if (sh >= w) {
                fputs("0", f);
                *sort_out = (B2ISort){ .kind = B2IS_BV, .width = w, .is_const = 1, .cval = 0, .max_val = 0 };
            } else if (sh == 0) {
                fputs(aes[0], f);
                *sort_out = ass[0];
            } else {
                char pb[48]; fmt_pow2((uint32_t)sh, pb);
                if (ctx->signed_mode) {
                    char hb[48], mb[48]; fmt_pow2(w - 1u, hb); fmt_pow2(w, mb);
                    fprintf(f, "(- (mod (+ (* %s %s) %s) %s) %s)", aes[0], pb, hb, mb, hb);
                    *sort_out = (B2ISort){ .kind = B2IS_BV, .width = w, .max_val = bv_max_u128(w) };
                } else {
                    unsigned __int128 max_w = bv_max_u128(w);
                    if (ass[0].max_val <= (max_w >> (uint32_t)sh)) {
                        fprintf(f, "(* %s %s)", aes[0], pb);
                        *sort_out = (B2ISort){ .kind = B2IS_BV, .width = w, .max_val = ass[0].max_val << (uint32_t)sh };
                    } else {
                        char mb[48]; fmt_pow2(w, mb);
                        fprintf(f, "(mod (* %s %s) %s)", aes[0], pb, mb);
                        *sort_out = (B2ISort){ .kind = B2IS_BV, .width = w, .max_val = max_w };
                    }
                }
            }
            ok = 1;
        } else if (!strcmp(head, "bvlshr") && !ctx->signed_mode && ass[1].is_const && w < 128u) {
            unsigned __int128 sh = ass[1].cval;
            if (sh >= w) {
                fputs("0", f);
                *sort_out = (B2ISort){ .kind = B2IS_BV, .width = w, .is_const = 1, .cval = 0, .max_val = 0 };
            } else if (sh == 0) {
                fputs(aes[0], f);
                *sort_out = ass[0];
            } else {
                char pb[48]; fmt_pow2((uint32_t)sh, pb);
                fprintf(f, "(div %s %s)", aes[0], pb);
                *sort_out = (B2ISort){ .kind = B2IS_BV, .width = w, .max_val = ass[0].max_val >> (uint32_t)sh };
            }
            ok = 1;
        } else if (!strcmp(head, "bvashr") && ctx->signed_mode && ass[1].is_const && w < 128u) {
            unsigned __int128 sh = ass[1].cval;
            if (sh >= w) {
                fprintf(f, "(ite (< %s 0) (- 1) 0)", aes[0]);
            } else if (sh == 0) {
                fputs(aes[0], f);
            } else {
                char pb[48]; fmt_pow2((uint32_t)sh, pb);
                fprintf(f, "(div %s %s)", aes[0], pb);
            }
            *sort_out = (B2ISort){ .kind = B2IS_BV, .width = w, .max_val = bv_max_u128(w) };
            ok = 1;
        } else if (!strcmp(head, "bvand") && w < 128u && (ass[0].is_const || ass[1].is_const)) {
            int matched = 0;
            unsigned __int128 max_w = bv_max_u128(w);
            for (int try_ci = 1; try_ci >= 0 && !matched; --try_ci) {
                if (!ass[try_ci].is_const) continue;
                int vi = 1 - try_ci;
                unsigned __int128 c = ass[try_ci].cval;
                if (c == 0) {
                    fputs("0", f);
                    *sort_out = (B2ISort){ .kind = B2IS_BV, .width = w, .is_const = 1, .cval = 0, .max_val = 0 };
                    matched = 1;
                } else if (c == max_w) {
                    fputs(aes[vi], f);
                    *sort_out = ass[vi];
                    matched = 1;
                } else if ((c & (c + 1u)) == 0u) {
                    char mb[48]; fmt_u128(c + 1u, mb);
                    fprintf(f, "(mod %s %s)", aes[vi], mb);
                    unsigned __int128 mv = ass[vi].max_val < c ? ass[vi].max_val : c;
                    *sort_out = (B2ISort){ .kind = B2IS_BV, .width = w, .max_val = mv };
                    matched = 1;
                }
            }
            if (matched) ok = 1;
        }
    } else if (na == 1 && ass[0].kind == B2IS_BV && ass[0].width <= 256u && !strcmp(head, "bvneg")) {
        char mbuf[96]; fmt_pow2_256(ass[0].width, mbuf);
        if (ctx->signed_mode) {
            char hb[96]; fmt_pow2_256(ass[0].width - 1u, hb);
            uint32_t need = b2i_eff_sbits(ass[0]) + 1u;
            if (need <= ass[0].width) {
                fprintf(f, "(- 0 %s)", aes[0]);
                *sort_out = (B2ISort){ .kind = B2IS_BV, .width = ass[0].width, .max_val = bv_max_u128(ass[0].width), .sbits = need };
            } else {
                fprintf(f, "(- (mod (+ (- 0 %s) %s) %s) %s)", aes[0], hb, mbuf, hb);
                *sort_out = (B2ISort){ .kind = B2IS_BV, .width = ass[0].width, .max_val = bv_max_u128(ass[0].width), .sbits = ass[0].width };
            }
        } else {
            fprintf(f, "(mod (- 0 %s) %s)", aes[0], mbuf);
            *sort_out = (B2ISort){ .kind = B2IS_BV, .width = ass[0].width, .max_val = bv_max_u128(ass[0].width) };
        }
        ok = 1;
    } else if (na == 1 && ass[0].kind == B2IS_BV && ass[0].width <= 256u && !strcmp(head, "bvnot")) {
        if (ctx->signed_mode) {
            fprintf(f, "(- (- 0 %s) 1)", aes[0]);
            *sort_out = (B2ISort){ .kind = B2IS_BV, .width = ass[0].width, .max_val = bv_max_u128(ass[0].width) };
        } else {
            char mb[96]; fmt_pow2m1_256(ass[0].width, mb);
            fprintf(f, "(- %s %s)", mb, aes[0]);
            unsigned __int128 mv = (ass[0].width < 128u && ass[0].is_const) ? (bv_max_u128(ass[0].width) - ass[0].cval) : bv_max_u128(ass[0].width);
            *sort_out = (B2ISort){ .kind = B2IS_BV, .width = ass[0].width, .max_val = mv };
        }
        ok = 1;
    }

    for (int i = 0; i < na; ++i) free(aes[i]);
    fclose(f);
    if (!ok) { free(out); ctx->ok = 0; return NULL; }
    if (((!strcmp(head, "select")) || uf) && sort_out->kind == B2IS_BV) {
        b2i_add_range_assert(ctx, out, sort_out->width);
        if (!ctx->ok) { free(out); return NULL; }
    }
    return out;
}

static char *smt_bv_to_int_exact(const char *src) {
    SmtCmdVec cmds;
    if (!parse_smt_top_commands(src, &cmds) || cmds.count == 0) {
        free(cmds.items);
        return NULL;
    }
    B2ICtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.ok = 1;
    b2i_choose_prefix(&ctx, src);
    if (!ctx.ok) { free(cmds.items); return NULL; }
    int has_sgn = smt_contains_tok(src, "bvslt") || smt_contains_tok(src, "bvsle") ||
                  smt_contains_tok(src, "bvsgt") || smt_contains_tok(src, "bvsge") ||
                  smt_contains_tok(src, "bvsdiv") || smt_contains_tok(src, "bvsrem") ||
                  smt_contains_tok(src, "sign_extend") || smt_contains_tok(src, "bvashr");
    int has_uns = smt_contains_tok(src, "bvult") || smt_contains_tok(src, "bvule") ||
                  smt_contains_tok(src, "bvugt") || smt_contains_tok(src, "bvuge") ||
                  smt_contains_tok(src, "bvudiv") || smt_contains_tok(src, "bvurem") ||
                  smt_contains_tok(src, "zero_extend") || smt_contains_tok(src, "extract") ||
                  smt_contains_tok(src, "bvlshr") || smt_contains_tok(src, "concat");
    ctx.signed_mode = (has_sgn && !has_uns) ? 1 : 0;
    int is_qfbv = 0;
    int saw_check_sat = 0;

    char *body = NULL; size_t bsz = 0;
    FILE *bf = open_memstream(&body, &bsz);
    if (!bf) { free(cmds.items); return NULL; }

    for (uint32_t i = 0; i < cmds.count && ctx.ok; ++i) {
        SmtCmd *c = &cmds.items[i];
        if (c->kind == SCMD_SET_LOGIC) {
            if (!strcmp(c->name, "QF_BV") || !strcmp(c->name, "QF_ABV") ||
                !strcmp(c->name, "QF_UFBV") || !strcmp(c->name, "QF_AUFBV")) is_qfbv = 1;
            else { ctx.ok = 0; break; }
        } else if (c->kind == SCMD_DECL_CONST) {
            B2ISort s;
            if (!b2i_parse_sort(&ctx, c->sort_start, c->sort_len, 0, &s)) { ctx.ok = 0; break; }
            b2i_add_sym(&ctx, c->name, s);
            if (!ctx.ok) break;
            fprintf(bf, "(declare-const %s ", c->name);
            b2i_emit_sort(&ctx, s, bf);
            fputs(")\n", bf);
            if (s.kind == B2IS_BV) {
                if (ctx.signed_mode) {
                    char hb[96]; fmt_pow2_256(s.width - 1u, hb);
                    fprintf(bf, "(assert (and (<= (- 0 %s) %s) (< %s %s)))\n", hb, c->name, c->name, hb);
                } else {
                    char mbuf[96]; fmt_pow2_256(s.width, mbuf);
                    fprintf(bf, "(assert (and (<= 0 %s) (< %s %s)))\n", c->name, c->name, mbuf);
                }
            }
        } else if (c->kind == SCMD_DECL_FUN) {
            if (!c->args_start || c->args_len < 2) { ctx.ok = 0; break; }
            char *abuf = malloc(c->args_len + 1);
            if (!abuf) { ctx.ok = 0; break; }
            memcpy(abuf, c->args_start + 1, c->args_len - 2);
            abuf[c->args_len - 2] = '\0';
            B2ISort arg_s[32]; uint32_t na = 0;
            const char *q = abuf;
            for (;;) {
                skip_ws_cmt(&q);
                if (!*q) break;
                if (na >= 32u) { ctx.ok = 0; break; }
                const char *as = q;
                if (!skip_sexpr(&q)) { ctx.ok = 0; break; }
                if (!b2i_parse_sort(&ctx, as, (size_t)(q - as), 0, &arg_s[na])) { ctx.ok = 0; break; }
                na++;
            }
            free(abuf);
            B2ISort rs;
            if (!ctx.ok || !b2i_parse_sort(&ctx, c->sort_start, c->sort_len, 0, &rs)) { ctx.ok = 0; break; }
            if (na == 0) {
                b2i_add_sym(&ctx, c->name, rs);
                if (!ctx.ok) break;
                fprintf(bf, "(declare-const %s ", c->name);
                b2i_emit_sort(&ctx, rs, bf);
                fputs(")\n", bf);
                if (rs.kind == B2IS_BV) {
                    if (ctx.signed_mode) {
                        char hb[48]; fmt_pow2(rs.width - 1u, hb);
                        fprintf(bf, "(assert (and (<= (- 0 %s) %s) (< %s %s)))\n", hb, c->name, c->name, hb);
                    } else {
                        char mbuf[48]; fmt_pow2(rs.width, mbuf);
                        fprintf(bf, "(assert (and (<= 0 %s) (< %s %s)))\n", c->name, c->name, mbuf);
                    }
                }
            } else {
                if (b2i_find_sym(&ctx, c->name) || b2i_find_func(&ctx, c->name)) { ctx.ok = 0; break; }
                if (ctx.fcnt == ctx.fcap) {
                    uint32_t nc = ctx.fcap ? ctx.fcap * 2u : 16u;
                    B2IFunc *nf = realloc(ctx.funcs, sizeof(*nf) * nc);
                    if (!nf) { ctx.ok = 0; break; }
                    ctx.funcs = nf; ctx.fcap = nc;
                }
                B2IFunc *fn = &ctx.funcs[ctx.fcnt++];
                snprintf(fn->name, sizeof(fn->name), "%s", c->name);
                fn->nargs = na;
                fn->ret_sort = rs;
                fn->arg_sorts = malloc(sizeof(B2ISort) * na);
                if (!fn->arg_sorts) { ctx.ok = 0; break; }
                memcpy(fn->arg_sorts, arg_s, sizeof(B2ISort) * na);
                ctx.has_uf = 1;
                fprintf(bf, "(declare-fun %s (", c->name);
                for (uint32_t a = 0; a < na; ++a) {
                    if (a) fputc(' ', bf);
                    b2i_emit_sort(&ctx, arg_s[a], bf);
                }
                fputs(") ", bf);
                b2i_emit_sort(&ctx, rs, bf);
                fputs(")\n", bf);
            }
        } else if (c->kind == SCMD_DEF_FUN0) {
            B2ISort s, bs;
            if (!b2i_parse_sort(&ctx, c->sort_start, c->sort_len, 0, &s)) { ctx.ok = 0; break; }
            char *tr = b2i_tr_expr(&ctx, c->body_start, c->body_len, 0, &bs);
            if (!tr || !ctx.ok || !b2i_sort_eq(&ctx, bs, s)) {
                free(tr); ctx.ok = 0; break;
            }
            fprintf(bf, "(define-fun %s () ", c->name);
            b2i_emit_sort(&ctx, s, bf);
            fprintf(bf, " %s)\n", tr);
            free(tr);
            if (s.kind == B2IS_BV) { s.max_val = bs.max_val; s.sbits = bs.sbits; }
            b2i_add_sym_ex(&ctx, c->name, s, c->body_start, c->body_len);
        } else if (c->kind == SCMD_ASSERT) {
            B2ISort bs;
            char *tr = b2i_tr_expr(&ctx, c->body_start, c->body_len, 0, &bs);
            if (!tr || !ctx.ok || bs.kind != B2IS_BOOL) { free(tr); ctx.ok = 0; break; }
            fprintf(bf, "(assert %s)\n", tr);
            free(tr);
        } else if (c->kind == SCMD_CHECK_SAT) {
            for (uint32_t r = 0; r < ctx.rcnt; ++r) {
                uint32_t w = ctx.rngs[r].width;
                if (ctx.signed_mode) {
                    char hb[48]; fmt_pow2(w - 1u, hb);
                    fprintf(bf, "(assert (and (<= (- 0 %s) %s) (< %s %s)))\n",
                            hb, ctx.rngs[r].term, ctx.rngs[r].term, hb);
                } else {
                    char mb[48]; fmt_pow2(w, mb);
                    fprintf(bf, "(assert (and (<= 0 %s) (< %s %s)))\n",
                            ctx.rngs[r].term, ctx.rngs[r].term, mb);
                }
            }
            fputs("(check-sat)\n", bf);
            saw_check_sat = 1;
        } else {
            ctx.ok = 0; break;
        }
    }
    fclose(bf);
    free(cmds.items);
    if (!ctx.ok || !is_qfbv || !saw_check_sat || bsz > 262144u) {
        b2i_ctx_free(&ctx);
        free(body);
        return NULL;
    }

    char *out = NULL; size_t osz = 0;
    FILE *of = open_memstream(&out, &osz);
    if (!of) { b2i_ctx_free(&ctx); free(body); return NULL; }
    fprintf(of, "(set-logic QF_%s%s%s)\n",
            ctx.has_array ? "A" : "",
            ctx.has_uf ? "UF" : "",
            ctx.has_nonlinear ? "NIA" : "LIA");
    for (uint32_t w = 1; w <= 256; ++w) {
        if (!ctx.signed_widths[w]) continue;
        char hb[96], mb[96];
        fmt_pow2_256(w - 1u, hb);
        fmt_pow2_256(w, mb);
        fprintf(of, "(define-fun %ss%u ((x Int)) Int (ite (< x %s) x (- x %s)))\n",
                ctx.prefix, w, hb, mb);
    }
    for (uint32_t w = 1; w <= 256; ++w) {
        if (ctx.sdiv_widths[w]) {
            char hb[96]; fmt_pow2_256(w - 1u, hb);
            fprintf(of,
                    "(define-fun %ssdiv%u ((a Int) (b Int)) Int "
                    "(ite (= b 0) (ite (< a 0) 1 (- 1)) "
                    "(ite (and (= a (- %s)) (= b (- 1))) (- %s) "
                    "(ite (= (< a 0) (< b 0)) "
                    "(div (ite (< a 0) (- 0 a) a) (ite (< b 0) (- 0 b) b)) "
                    "(- 0 (div (ite (< a 0) (- 0 a) a) (ite (< b 0) (- 0 b) b)))))))\n",
                    ctx.prefix, w, hb, hb);
        }
        if (ctx.srem_widths[w]) {
            fprintf(of,
                    "(define-fun %ssrem%u ((a Int) (b Int)) Int "
                    "(ite (= b 0) a "
                    "(ite (< a 0) (- 0 (mod (ite (< a 0) (- 0 a) a) (ite (< b 0) (- 0 b) b))) "
                    "(mod (ite (< a 0) (- 0 a) a) (ite (< b 0) (- 0 b) b)))))\n",
                    ctx.prefix, w);
        }
    }
    fputs(body, of);
    fclose(of);
    b2i_ctx_free(&ctx);
    free(body);
    return out;
}

WkyAletheStatus wky_cvc5_cpc_prove_and_check_raw(const char *smt_source,
                                                        const char *cpc_sig_path,
                                                        int require_external,
                                                        unsigned tlimit_ms,
                                                        WkyAletheReport *report_out,
                                                        char *err_buf, size_t err_cap) {
    char prob_path[] = "/tmp/wky_cpc_prob_XXXXXX";
    char proof_base[] = "/tmp/wky_cpc_prf_XXXXXX";
    int fd1 = mkstemp(prob_path);
    int fd2 = mkstemp(proof_base);
    if (fd1 < 0 || fd2 < 0) {
        if (fd1 >= 0) { close(fd1); unlink(prob_path); }
        if (fd2 >= 0) { close(fd2); unlink(proof_base); }
        snprintf(err_buf, err_cap, "failed creating temp files for cvc5 CPC");
        return WKY_ALETHE_MALFORMED;
    }
    close(fd2);
    unlink(proof_base);
    /* Ethos forbids `.eo` extension on proofs; use `.cpc`. */
    char proof_path[128];
    snprintf(proof_path, sizeof(proof_path), "%s.cpc", proof_base);

    FILE *pf = fdopen(fd1, "w");
    if (!pf) {
        close(fd1); unlink(prob_path);
        return WKY_ALETHE_MALFORMED;
    }
    fputs(smt_source, pf);
    fclose(pf);

    char tlimit_arg[32];
    snprintf(tlimit_arg, sizeof(tlimit_arg), "--tlimit=%u", tlimit_ms);

    int has_quant = (strstr(smt_source, "(forall ") != NULL || strstr(smt_source, "(exists ") != NULL);
    char *out = NULL;
    int rc = -1;
    int timed_out = 0;
    char *argv_qf[] = {
        "cvc5", tlimit_arg, "--produce-proofs", "--dump-proofs",
        "--proof-format-mode=cpc", "--proof-granularity=dsl-rewrite",
        "--proof-print-reference", prob_path, NULL
    };
    char *argv_q[] = {
        "cvc5", tlimit_arg, "--full-saturate-quant", "--produce-proofs", "--dump-proofs",
        "--proof-format-mode=cpc", "--proof-granularity=dsl-rewrite",
        "--proof-print-reference", prob_path, NULL
    };
    char **argv = has_quant ? argv_q : argv_qf;
    unsigned hard_ms = (tlimit_ms <= UINT_MAX - 2000u) ? (tlimit_ms + 2000u) : tlimit_ms;
    int ran = run_cmd_capture_dyn_timeout(argv, hard_ms, &out, &rc, &timed_out);
    if (!ran || !out) {
        unlink(prob_path);
        snprintf(err_buf, err_cap, "failed executing cvc5 (CPC mode)");
        return WKY_ALETHE_CARCARA_REJECTED;
    }
    if (timed_out) {
        snprintf(err_buf, err_cap,
                 "cvc5 CPC timed out (--tlimit=%u ms, hard-killed at %u ms) under --strict-cert (fail-closed; simplify wide BV div/mul or route via @proof_shard(lean))",
                 tlimit_ms, hard_ms);
        free(out);
        unlink(prob_path);
        return WKY_ALETHE_CARCARA_REJECTED;
    }
    if (rc == 0 && !strncmp(out, "sat", 3) && (out[3] == '\0' || isspace((unsigned char)out[3]))) {
        free(out);
        unlink(prob_path);
        return WKY_ALETHE_SAT;
    }
    if (rc != 0 || strncmp(out, "unsat", 5) != 0) {
        if (strstr(out, "timeout") || strstr(out, "unknown") || rc < 0) {
            snprintf(err_buf, err_cap,
                     "cvc5 CPC timed out (--tlimit=%u ms) under --strict-cert (fail-closed; simplify wide BV div/mul or route via @proof_shard(lean)): %.180s",
                     tlimit_ms, out);
        } else {
            snprintf(err_buf, err_cap, "cvc5 CPC did not prove unsat (rc=%d): %.240s", rc, out);
        }
        free(out);
        unlink(prob_path);
        return WKY_ALETHE_CARCARA_REJECTED;
    }
    /* Strip leading `unsat\n` and cvc5's outer `(` ... `)` wrapper around CPC commands. */
    const char *body = strchr(out, '\n');
    body = body ? (body + 1) : (out + 5);
    while (*body && isspace((unsigned char)*body)) body++;
    size_t blen = strlen(body);
    while (blen > 0 && isspace((unsigned char)body[blen - 1])) blen--;
    if (blen >= 2 && body[0] == '(' && body[blen - 1] == ')') {
        body++;
        blen -= 2;
    }
    FILE *wf = fopen(proof_path, "w");
    if (!wf) {
        free(out);
        unlink(prob_path);
        return WKY_ALETHE_MALFORMED;
    }
    if (blen) fwrite(body, 1, blen, wf);
    fputc('\n', wf);
    fclose(wf);
    free(out);

    WkyAletheStatus st = wky_ethos_verify_cpc_tlimit(prob_path, proof_path, cpc_sig_path,
                                                     require_external, tlimit_ms,
                                                     report_out, err_buf, err_cap);
    unlink(prob_path);
    unlink(proof_path);
    return st;
}

WkyAletheStatus wky_cvc5_cpc_prove_and_check(Arena *arena,
                                             const char *smt_source,
                                             const char *cpc_sig_path,
                                             int require_external,
                                             WkyAletheReport *report_out,
                                             char *err_buf, size_t err_cap) {
    (void)arena;
    if (!tool_on_path("cvc5")) {
        snprintf(err_buf, err_cap,
                 "cvc5 binary not found on PATH (required for certified CPC proof generation; fail-closed)");
        return WKY_ALETHE_TOOL_MISSING;
    }
    if (require_external && !tool_on_path("ethos")) {
        snprintf(err_buf, err_cap,
                 "ethos binary not found on PATH (required for certified CPC proof checking; fail-closed)");
        return WKY_ALETHE_TOOL_MISSING;
    }
    unsigned tlimit_ms = 15000u;
    const char *tl_env = getenv("WKY_CVC5_TLIMIT_MS");
    if (tl_env && *tl_env) {
        unsigned long v = strtoul(tl_env, NULL, 10);
        if (v >= 10 && v <= 120000) tlimit_ms = (unsigned)v;
    }
    uint64_t deadline_ms = monotonic_ms_now() + tlimit_ms;

    /* 1. Prune unreferenced declare-const / 0-ary define-fun commands (equisatisfiable). */
    char *pruned = smt_prune_dead_defs(smt_source);
    const char *work = pruned ? pruned : smt_source;

    /* 2. Exact total-bijection QF_BV -> QF_LIA/QF_NIA accelerator (unless disabled). */
    const char *no_b2i = getenv("WKY_NO_BV_TO_INT");
    int allow_b2i = !(no_b2i && no_b2i[0] == '1');
    int has_exp = smt_has_expensive_op(work);
    int use_b2i = (allow_b2i && tlimit_ms >= 500u &&
                   (has_exp || (strlen(work) >= 1200u &&
                                (smt_contains_tok(work, "bvadd") ||
                                 smt_contains_tok(work, "bvsub") ||
                                 smt_contains_tok(work, "bvneg")))));
    if (use_b2i) {
        char *int_smt = smt_bv_to_int_exact(work);
        if (int_smt) {
            char *int_cut = NULL;
            if (smt_contains_tok(int_smt, "QF_NIA")) {
                int_cut = smt_add_certified_antisym_cuts(int_smt, cpc_sig_path,
                                                         require_external, deadline_ms);
            }
            const char *iq = int_cut ? int_cut : int_smt;
            uint64_t now = monotonic_ms_now();
            if (now < deadline_ms) {
                unsigned rem = (unsigned)(deadline_ms - now);
                if (rem < 10u) rem = 10u;
                char ierr[512] = "";
                WkyAletheStatus ist = wky_cvc5_cpc_prove_and_check_raw(iq, cpc_sig_path,
                                                                       require_external, rem,
                                                                       report_out, ierr, sizeof(ierr));
                free(int_cut);
                free(int_smt);
                if (ist == WKY_ALETHE_OK || ist == WKY_ALETHE_TOOL_MISSING) {
                    if (ist != WKY_ALETHE_OK) snprintf(err_buf, err_cap, "%s", ierr);
                    free(pruned);
                    return ist;
                }
                /* On SAT or error, fall through to raw QF_BV for exact verification. */
            } else {
                free(int_cut);
                free(int_smt);
            }
        }
    }

    /* 3. Zero-TCB certified antisymmetry & QF_BV bit-width/sign-bit cuts on raw query. */
    char *cut_smt = NULL;
    char *bv_cut_smt = NULL;
    if (tlimit_ms >= 500u && has_exp) {
        cut_smt = smt_add_certified_antisym_cuts(work, cpc_sig_path,
                                                 require_external, deadline_ms);
        // An equality from opposing bounds can make the expensive terms identical.
        // Try that proof before spending time certifying bit-width cuts.
        if (cut_smt && monotonic_ms_now() + 3000u < deadline_ms) {
            WkyAletheReport equality_report = {0};
            char equality_err[256];
            WkyAletheStatus status = wky_cvc5_cpc_prove_and_check_raw(
                cut_smt, cpc_sig_path, require_external, 500u,
                &equality_report, equality_err, sizeof(equality_err));
            if (status == WKY_ALETHE_OK) {
                if (report_out) *report_out = equality_report;
                free(cut_smt);
                free(pruned);
                return status;
            }
        }
        bv_cut_smt = smt_add_certified_bv_cuts(cut_smt ? cut_smt : work, cpc_sig_path,
                                               require_external, deadline_ms);
    }
    const char *final_q = bv_cut_smt ? bv_cut_smt : (cut_smt ? cut_smt : work);
    uint64_t now = monotonic_ms_now();
    if (now >= deadline_ms) {
        free(bv_cut_smt);
        free(cut_smt);
        free(pruned);
        snprintf(err_buf, err_cap,
                 "cvc5 CPC timed out (--tlimit=%u ms) under --strict-cert (fail-closed)", tlimit_ms);
        return WKY_ALETHE_CARCARA_REJECTED;
    }
    unsigned rem = (unsigned)(deadline_ms - now);
    if (rem < 10u) rem = 10u;
    WkyAletheStatus st = wky_cvc5_cpc_prove_and_check_raw(final_q, cpc_sig_path,
                                                          require_external, rem,
                                                          report_out, err_buf, err_cap);
    free(bv_cut_smt);
    free(cut_smt);
    free(pruned);
    return st;
}

typedef struct {
    WkyCpcBatchItem *items;
    uint32_t count;
    const char *cpc_sig_path;
    int require_external;
    atomic_uint next_idx;
    atomic_uint stop_at;
} CpcBatchCtx;

static void *cpc_batch_worker(void *arg) {
    CpcBatchCtx *ctx = (CpcBatchCtx *)arg;
    for (;;) {
        uint32_t i = atomic_fetch_add_explicit(&ctx->next_idx, 1u, memory_order_relaxed);
        uint32_t lim = atomic_load_explicit(&ctx->stop_at, memory_order_acquire);
        if (i >= ctx->count || i >= lim) break;
        WkyCpcBatchItem *it = &ctx->items[i];
        memset(&it->report, 0, sizeof(it->report));
        it->err[0] = '\0';
        it->status = wky_cvc5_cpc_prove_and_check(NULL, it->smt_source, ctx->cpc_sig_path,
                                                  ctx->require_external, &it->report,
                                                  it->err, sizeof(it->err));
        if (it->status != WKY_ALETHE_OK) {
            uint32_t cur = atomic_load_explicit(&ctx->stop_at, memory_order_acquire);
            while (i < cur && !atomic_compare_exchange_weak_explicit(
                                  &ctx->stop_at, &cur, i,
                                  memory_order_release, memory_order_acquire)) {}
        }
    }
    return NULL;
}

void wky_cvc5_cpc_prove_batch(WkyCpcBatchItem *items,
                              uint32_t count,
                              const char *cpc_sig_path,
                              int require_external) {
    if (!items || count == 0) return;
    uint32_t jobs = 0;
    const char *je = getenv("WKY_CPC_JOBS");
    if (je && *je) {
        unsigned long v = strtoul(je, NULL, 10);
        if (v >= 1ul && v <= 16ul) jobs = (uint32_t)v;
    }
    if (jobs == 0) {
        long ncpu = 4;
#ifdef _SC_NPROCESSORS_ONLN
        ncpu = sysconf(_SC_NPROCESSORS_ONLN);
#elif defined(__APPLE__)
        extern int sysctlbyname(const char *, void *, size_t *, void *, size_t);
        int mcpu = 0;
        size_t msz = sizeof(mcpu);
        if (sysctlbyname("hw.logicalcpu", &mcpu, &msz, NULL, 0) == 0 && mcpu > 0)
            ncpu = (long)mcpu;
#endif
        if (ncpu < 1) ncpu = 1;
        if (ncpu > 8) ncpu = 8;
        jobs = (uint32_t)ncpu;
    }
    if (jobs > count) jobs = count;
    if (count < 3u || jobs <= 1u) {
        for (uint32_t i = 0; i < count; ++i) {
            memset(&items[i].report, 0, sizeof(items[i].report));
            items[i].err[0] = '\0';
            items[i].status = wky_cvc5_cpc_prove_and_check(NULL, items[i].smt_source,
                                                            cpc_sig_path, require_external,
                                                            &items[i].report,
                                                            items[i].err, sizeof(items[i].err));
            if (items[i].status != WKY_ALETHE_OK) break;
        }
        return;
    }
    CpcBatchCtx ctx;
    ctx.items = items;
    ctx.count = count;
    ctx.cpc_sig_path = cpc_sig_path;
    ctx.require_external = require_external;
    atomic_init(&ctx.next_idx, 0u);
    atomic_init(&ctx.stop_at, count);
    pthread_t *threads = malloc(sizeof(*threads) * jobs);
    if (!threads) {
        for (uint32_t i = 0; i < count; ++i) {
            memset(&items[i].report, 0, sizeof(items[i].report));
            items[i].err[0] = '\0';
            items[i].status = wky_cvc5_cpc_prove_and_check(NULL, items[i].smt_source,
                                                            cpc_sig_path, require_external,
                                                            &items[i].report,
                                                            items[i].err, sizeof(items[i].err));
            if (items[i].status != WKY_ALETHE_OK) break;
        }
        return;
    }
    uint32_t started = 0;
    for (uint32_t t = 0; t < jobs; ++t) {
        if (pthread_create(&threads[t], NULL, cpc_batch_worker, &ctx) == 0) started++;
        else break;
    }
    if (started == 0) {
        free(threads);
        cpc_batch_worker(&ctx);
        return;
    }
    for (uint32_t t = 0; t < started; ++t) pthread_join(threads[t], NULL);
    free(threads);
}
