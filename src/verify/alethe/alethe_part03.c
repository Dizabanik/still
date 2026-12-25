#include "alethe_internal.h"

static char *b2i_tr_expr(B2ICtx *ctx, const char *s, size_t len, int depth, B2ISort *sort_out);
static int b2i_parse_sort(const char *s, size_t len, B2ISort *out) {
    memset(out, 0, sizeof(*out));
    while (len && isspace((unsigned char)*s)) { s++; len--; }
    while (len && isspace((unsigned char)s[len - 1])) len--;
    if (len == 4 && !memcmp(s, "Bool", 4)) {
        out->is_bool = 1;
        return 1;
    }
    char *tmp = malloc(len + 1);
    if (!tmp) return 0;
    memcpy(tmp, s, len); tmp[len] = '\0';
    unsigned long w = 0;
    int ok = (sscanf(tmp, "(_ BitVec %lu)", &w) == 1 && w >= 1ul && w <= 128ul);
    free(tmp);
    if (!ok) return 0;
    out->is_bool = 0;
    out->width = (uint32_t)w;
    out->max_val = bv_max_u128((uint32_t)w);
    return 1;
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
        if (sa.is_bool || sb.is_bool || sa.width != sb.width || sa.width != k0) {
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
                fprintf(f, "(and (<= (- 0 %s) (* (_wky_s%u %s) (_wky_s%u %s))) (< (* (_wky_s%u %s) (_wky_s%u %s)) %s))",
                        hb, w, ta, w, tb, w, ta, w, tb, hb);
            }
        } else {
            char mb[48]; fmt_pow2(w, mb);
            fprintf(f, "(< (* %s %s) %s)", ta, tb, mb);
        }
        fclose(f);
        free(ta); free(tb);
        *sort_out = (B2ISort){ .is_bool = 1 };
        return out;
    }
    return NULL;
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
            *sort_out = (B2ISort){ .is_bool = 1, .is_const = 1, .cval = (!strcmp(atom, "true") ? 1u : 0u) };
            return strdup(atom);
        }
        if (!strncmp(atom, "#x", 2) && len > 2 && (len - 2) * 4u <= 127u) {
            unsigned __int128 v = 0;
            for (size_t i = 2; i < len; ++i) {
                char ch = atom[i];
                unsigned d = (ch >= '0' && ch <= '9') ? (unsigned)(ch - '0') :
                             (ch >= 'a' && ch <= 'f') ? (unsigned)(ch - 'a' + 10) :
                             (ch >= 'A' && ch <= 'F') ? (unsigned)(ch - 'A' + 10) : 99u;
                if (d == 99u) { ctx->ok = 0; return NULL; }
                v = (v << 4) | d;
            }
            uint32_t cw = (uint32_t)((len - 2) * 4u);
            *sort_out = (B2ISort){ .is_bool = 0, .width = cw, .is_const = 1, .cval = v, .max_val = v };
            return b2i_fmt_const(ctx, v, cw);
        }
        if (!strncmp(atom, "#b", 2) && len > 2 && (len - 2) <= 127u) {
            unsigned __int128 v = 0;
            for (size_t i = 2; i < len; ++i) {
                if (atom[i] != '0' && atom[i] != '1') { ctx->ok = 0; return NULL; }
                v = (v << 1) | (unsigned)(atom[i] - '0');
            }
            uint32_t cw = (uint32_t)(len - 2);
            *sort_out = (B2ISort){ .is_bool = 0, .width = cw, .is_const = 1, .cval = v, .max_val = v };
            return b2i_fmt_const(ctx, v, cw);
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
        if (!ae || as.is_bool || as.width == 0) {
            free(ae); ctx->ok = 0; return NULL;
        }
        if (is_ext) {
            if (lo > hi || hi >= as.width) { free(ae); ctx->ok = 0; return NULL; }
            uint32_t nw = (uint32_t)(hi - lo + 1ul);
            *sort_out = (B2ISort){ .is_bool = 0, .width = nw, .is_const = 0, .max_val = bv_max_u128(nw) };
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
        if (as.width + k > 128u) {
            free(ae); ctx->ok = 0; return NULL;
        }
        uint32_t nw = as.width + (uint32_t)k;
        if (is_zext || k == 0 || (is_sext && ctx->signed_mode)) {
            *sort_out = (B2ISort){ .is_bool = 0, .width = nw, .is_const = 0, .max_val = (is_sext ? bv_max_u128(nw) : as.max_val) };
            return ae;
        }
        if (as.width >= 128u) { free(ae); ctx->ok = 0; return NULL; }
        ctx->signed_widths[as.width] = 1;
        char mbuf[48]; fmt_pow2(nw, mbuf);
        char *out = NULL; size_t osz = 0;
        FILE *f = open_memstream(&out, &osz);
        if (!f) { free(ae); ctx->ok = 0; return NULL; }
        fprintf(f, "(mod (_wky_s%u %s) %s)", as.width, ae, mbuf);
        fclose(f);
        free(ae);
        *sort_out = (B2ISort){ .is_bool = 0, .width = nw, .is_const = 0, .max_val = bv_max_u128(nw) };
        return out;
    }

    char head[64];
    if (!read_atom(NULL, &q, head, sizeof(head))) { free(buf); ctx->ok = 0; return NULL; }
    if (!strcmp(head, "_")) {
        char op[64], n1[64];
        if (!read_atom(NULL, &q, op, sizeof(op)) ||
            !read_atom(NULL, &q, n1, sizeof(n1))) {
            free(buf); ctx->ok = 0; return NULL;
        }
        skip_ws_cmt(&q);
        if (*q != '\0' || strncmp(op, "bv", 2) != 0 || op[2] == '\0') { free(buf); ctx->ok = 0; return NULL; }
        char *endp = NULL;
        unsigned long w = strtoul(n1, &endp, 10);
        if (!endp || *endp != '\0' || w < 1ul || w > 127ul) { free(buf); ctx->ok = 0; return NULL; }
        unsigned __int128 v = 0;
        unsigned __int128 max_u128 = ~(unsigned __int128)0;
        for (const char *d = op + 2; *d; ++d) {
            if (!isdigit((unsigned char)*d)) { free(buf); ctx->ok = 0; return NULL; }
            unsigned dig = (unsigned)(*d - '0');
            if (v > (max_u128 - dig) / 10u) { free(buf); ctx->ok = 0; return NULL; }
            v = v * 10u + dig;
        }
        if (w < 128u && v >= pow2_u128((uint32_t)w)) { free(buf); ctx->ok = 0; return NULL; }
        free(buf);
        *sort_out = (B2ISort){ .is_bool = 0, .width = (uint32_t)w, .is_const = 1, .cval = v, .max_val = v };
        return b2i_fmt_const(ctx, v, (uint32_t)w);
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
    if ((!strcmp(head, "not") && na == 1 && ass[0].is_bool) ||
        ((!strcmp(head, "and") || !strcmp(head, "or") || !strcmp(head, "=>") || !strcmp(head, "xor")) && na >= 1)) {
        ok = 1;
        for (int i = 0; i < na; ++i) if (!ass[i].is_bool) ok = 0;
        if (ok) {
            fprintf(f, "(%s", head);
            for (int i = 0; i < na; ++i) fprintf(f, " %s", aes[i]);
            fputc(')', f);
            *sort_out = (B2ISort){ .is_bool = 1 };
        }
    } else if (!strcmp(head, "ite") && na == 3 && ass[0].is_bool &&
               ass[1].is_bool == ass[2].is_bool && ass[1].width == ass[2].width) {
        fprintf(f, "(ite %s %s %s)", aes[0], aes[1], aes[2]);
        unsigned __int128 mv = ass[1].max_val > ass[2].max_val ? ass[1].max_val : ass[2].max_val;
        *sort_out = (B2ISort){ .is_bool = ass[1].is_bool, .width = ass[1].width, .max_val = mv };
        ok = 1;
    } else if ((!strcmp(head, "=") || !strcmp(head, "distinct")) && na >= 2) {
        ok = 1;
        for (int i = 1; i < na; ++i)
            if (ass[i].is_bool != ass[0].is_bool || ass[i].width != ass[0].width) ok = 0;
        if (ok) {
            fprintf(f, "(%s", head);
            for (int i = 0; i < na; ++i) fprintf(f, " %s", aes[i]);
            fputc(')', f);
            *sort_out = (B2ISort){ .is_bool = 1 };
        }
    } else if (na == 2 && !ass[0].is_bool && !ass[1].is_bool && ass[0].width == ass[1].width) {
        uint32_t w = ass[0].width;
        const char *uop = !strcmp(head, "bvult") ? "<" : !strcmp(head, "bvule") ? "<=" :
                          !strcmp(head, "bvugt") ? ">" : !strcmp(head, "bvuge") ? ">=" : NULL;
        const char *sop = !strcmp(head, "bvslt") ? "<" : !strcmp(head, "bvsle") ? "<=" :
                          !strcmp(head, "bvsgt") ? ">" : !strcmp(head, "bvsge") ? ">=" : NULL;
        if (uop) {
            fprintf(f, "(%s %s %s)", uop, aes[0], aes[1]);
            *sort_out = (B2ISort){ .is_bool = 1 };
            ok = 1;
        } else if (sop && w < 128u) {
            if (ctx->signed_mode) {
                fprintf(f, "(%s %s %s)", sop, aes[0], aes[1]);
            } else {
                ctx->signed_widths[w] = 1;
                fprintf(f, "(%s (_wky_s%u %s) (_wky_s%u %s))", sop, w, aes[0], w, aes[1]);
            }
            *sort_out = (B2ISort){ .is_bool = 1 };
            ok = 1;
        } else if (!strcmp(head, "bvadd") || !strcmp(head, "bvsub") || !strcmp(head, "bvmul")) {
            char mbuf[48]; fmt_pow2(w, mbuf);
            const char *iop = !strcmp(head, "bvadd") ? "+" : !strcmp(head, "bvsub") ? "-" : "*";
            if (ctx->signed_mode) {
                char hb[48]; fmt_pow2(w - 1u, hb);
                if (!strcmp(head, "bvmul") && !ass[0].is_const && !ass[1].is_const)
                    ctx->has_nonlinear = 1;
                fprintf(f, "(- (mod (+ (%s %s %s) %s) %s) %s)", iop, aes[0], aes[1], hb, mbuf, hb);
                *sort_out = (B2ISort){ .is_bool = 0, .width = w, .max_val = bv_max_u128(w) };
                ok = 1;
            } else {
                unsigned __int128 max_w = bv_max_u128(w);
                int no_wrap = 0;
                unsigned __int128 out_max = max_w;
                if (!strcmp(head, "bvadd") && ass[0].max_val <= max_w - ass[1].max_val) {
                    no_wrap = 1;
                    out_max = ass[0].max_val + ass[1].max_val;
                } else if (!strcmp(head, "bvmul")) {
                    if (!ass[0].is_const && !ass[1].is_const) ctx->has_nonlinear = 1;
                    if (ass[0].max_val == 0 || ass[1].max_val == 0) {
                        no_wrap = 1; out_max = 0;
                    } else if (ass[0].max_val <= max_w / ass[1].max_val) {
                        no_wrap = 1; out_max = ass[0].max_val * ass[1].max_val;
                    }
                }
                if (no_wrap) fprintf(f, "(%s %s %s)", iop, aes[0], aes[1]);
                else fprintf(f, "(mod (%s %s %s) %s)", iop, aes[0], aes[1], mbuf);
                *sort_out = (B2ISort){ .is_bool = 0, .width = w, .max_val = out_max };
                ok = 1;
            }
        } else if (!strcmp(head, "bvudiv")) {
            if (!ass[1].is_const) ctx->has_nonlinear = 1;
            if (ass[1].is_const && ass[1].cval > 0) {
                fprintf(f, "(div %s %s)", aes[0], aes[1]);
                *sort_out = (B2ISort){ .is_bool = 0, .width = w, .max_val = ass[0].max_val / ass[1].cval };
            } else {
                char maxb[48]; fmt_u128(bv_max_u128(w), maxb);
                fprintf(f, "(ite (= %s 0) %s (div %s %s))", aes[1], maxb, aes[0], aes[1]);
                *sort_out = (B2ISort){ .is_bool = 0, .width = w, .max_val = bv_max_u128(w) };
            }
            ok = 1;
        } else if (!strcmp(head, "bvurem")) {
            if (!ass[1].is_const) ctx->has_nonlinear = 1;
            if (ass[1].is_const && ass[1].cval > 0) {
                fprintf(f, "(mod %s %s)", aes[0], aes[1]);
                unsigned __int128 mv = ass[0].max_val < ass[1].cval - 1u ? ass[0].max_val : ass[1].cval - 1u;
                *sort_out = (B2ISort){ .is_bool = 0, .width = w, .max_val = mv };
            } else {
                fprintf(f, "(ite (= %s 0) %s (mod %s %s))", aes[1], aes[0], aes[0], aes[1]);
                *sort_out = (B2ISort){ .is_bool = 0, .width = w, .max_val = ass[0].max_val };
            }
            ok = 1;
        }
    } else if (na == 1 && !ass[0].is_bool && !strcmp(head, "bvneg")) {
        char mbuf[48]; fmt_pow2(ass[0].width, mbuf);
        if (ctx->signed_mode) {
            char hb[48]; fmt_pow2(ass[0].width - 1u, hb);
            fprintf(f, "(- (mod (+ (- 0 %s) %s) %s) %s)", aes[0], hb, mbuf, hb);
        } else {
            fprintf(f, "(mod (- 0 %s) %s)", aes[0], mbuf);
        }
        *sort_out = (B2ISort){ .is_bool = 0, .width = ass[0].width, .max_val = bv_max_u128(ass[0].width) };
        ok = 1;
    }

    for (int i = 0; i < na; ++i) free(aes[i]);
    fclose(f);
    if (!ok) { free(out); ctx->ok = 0; return NULL; }
    return out;
}

static char *smt_bv_to_int_exact(const char *src) {
    if (strstr(src, "_wky_")) return NULL;
    SmtCmdVec cmds;
    if (!parse_smt_top_commands(src, &cmds) || cmds.count == 0) {
        free(cmds.items);
        return NULL;
    }
    B2ICtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.ok = 1;
    int has_sgn = smt_contains_tok(src, "bvslt") || smt_contains_tok(src, "bvsle") ||
                  smt_contains_tok(src, "bvsgt") || smt_contains_tok(src, "bvsge") ||
                  smt_contains_tok(src, "sign_extend");
    int has_uns = smt_contains_tok(src, "bvult") || smt_contains_tok(src, "bvule") ||
                  smt_contains_tok(src, "bvugt") || smt_contains_tok(src, "bvuge") ||
                  smt_contains_tok(src, "bvudiv") || smt_contains_tok(src, "bvurem") ||
                  smt_contains_tok(src, "zero_extend") || smt_contains_tok(src, "extract");
    ctx.signed_mode = (has_sgn && !has_uns) ? 1 : 0;
    int is_qfbv = 0;

    char *body = NULL; size_t bsz = 0;
    FILE *bf = open_memstream(&body, &bsz);
    if (!bf) { free(cmds.items); return NULL; }

    for (uint32_t i = 0; i < cmds.count && ctx.ok; ++i) {
        SmtCmd *c = &cmds.items[i];
        if (c->kind == SCMD_SET_LOGIC) {
            if (!strcmp(c->name, "QF_BV")) is_qfbv = 1;
            else { ctx.ok = 0; break; }
        } else if (c->kind == SCMD_DECL_CONST) {
            B2ISort s;
            if (!b2i_parse_sort(c->sort_start, c->sort_len, &s)) { ctx.ok = 0; break; }
            b2i_add_sym(&ctx, c->name, s);
            if (!ctx.ok) break;
            if (s.is_bool) {
                fprintf(bf, "(declare-const %s Bool)\n", c->name);
            } else {
                fprintf(bf, "(declare-const %s Int)\n", c->name);
                if (ctx.signed_mode) {
                    char hb[48]; fmt_pow2(s.width - 1u, hb);
                    fprintf(bf, "(assert (and (<= (- 0 %s) %s) (< %s %s)))\n", hb, c->name, c->name, hb);
                } else {
                    char mbuf[48]; fmt_pow2(s.width, mbuf);
                    fprintf(bf, "(assert (and (<= 0 %s) (< %s %s)))\n", c->name, c->name, mbuf);
                }
            }
        } else if (c->kind == SCMD_DEF_FUN0) {
            B2ISort s, bs;
            if (!b2i_parse_sort(c->sort_start, c->sort_len, &s)) { ctx.ok = 0; break; }
            char *tr = b2i_tr_expr(&ctx, c->body_start, c->body_len, 0, &bs);
            if (!tr || !ctx.ok || bs.is_bool != s.is_bool || bs.width != s.width) {
                free(tr); ctx.ok = 0; break;
            }
            fprintf(bf, "(define-fun %s () %s %s)\n", c->name, s.is_bool ? "Bool" : "Int", tr);
            free(tr);
            if (!s.is_bool) s.max_val = bs.max_val;
            b2i_add_sym_ex(&ctx, c->name, s, c->body_start, c->body_len);
        } else if (c->kind == SCMD_ASSERT) {
            B2ISort bs;
            char *tr = b2i_tr_expr(&ctx, c->body_start, c->body_len, 0, &bs);
            if (!tr || !ctx.ok || !bs.is_bool) { free(tr); ctx.ok = 0; break; }
            fprintf(bf, "(assert %s)\n", tr);
            free(tr);
        } else if (c->kind == SCMD_CHECK_SAT) {
            fputs("(check-sat)\n", bf);
        } else {
            ctx.ok = 0; break;
        }
    }
    fclose(bf);
    free(cmds.items);
    free(ctx.syms);
    if (!ctx.ok || !is_qfbv || bsz > 262144u) {
        free(body);
        return NULL;
    }

    char *out = NULL; size_t osz = 0;
    FILE *of = open_memstream(&out, &osz);
    if (!of) { free(body); return NULL; }
    fprintf(of, "(set-logic %s)\n", ctx.has_nonlinear ? "QF_NIA" : "QF_LIA");
    for (uint32_t w = 1; w <= 127; ++w) {
        if (!ctx.signed_widths[w]) continue;
        char hb[48], mb[48];
        fmt_u128(pow2_u128(w - 1u), hb);
        fmt_u128(pow2_u128(w), mb);
        fprintf(of, "(define-fun _wky_s%u ((x Int)) Int (ite (< x %s) x (- x %s)))\n", w, hb, mb);
    }
    fputs(body, of);
    fclose(of);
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

    char *out = NULL;
    int rc = -1;
    char *argv[] = {
        "cvc5", tlimit_arg, "--produce-proofs", "--dump-proofs",
        "--proof-format-mode=cpc", "--proof-granularity=dsl-rewrite",
        "--proof-print-reference", prob_path, NULL
    };
    int ran = run_cmd_capture_dyn(argv, &out, &rc);
    if (!ran || !out) {
        unlink(prob_path);
        snprintf(err_buf, err_cap, "failed executing cvc5 (CPC mode)");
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

    /* 3. Zero-TCB certified antisymmetry equality cuts on raw query (e.g. QF_BV / QF_NIA). */
    char *cut_smt = NULL;
    if (tlimit_ms >= 500u && has_exp) {
        cut_smt = smt_add_certified_antisym_cuts(work, cpc_sig_path,
                                                 require_external, deadline_ms);
    }
    const char *final_q = cut_smt ? cut_smt : work;
    uint64_t now = monotonic_ms_now();
    if (now >= deadline_ms) {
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
    free(cut_smt);
    free(pruned);
    return st;
}
