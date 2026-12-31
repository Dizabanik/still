#include "delta_expr_internal.h"

uint32_t dx_lit_min_bits(uint64_t v) {
    uint32_t w = 1;
    while (w < 64u && (v >> w) != 0ULL) w++;
    return w;
}

uint32_t dx_lit_min_bits_node(const DxNode *n) {
    if (!n->has_uval_hi) return dx_lit_min_bits(n->uval);
    return 64u + dx_lit_min_bits(n->uval_hi);
}

int dx_lit_fits_sort(const DxNode *n, DxSort target) {
    if (!n) return 0;
    if (target.kind == DX_SORT_INT || target.kind == DX_SORT_LIT_INT) return 1;
    if (target.kind != DX_SORT_BV || target.width == 0) return 0;
    if (n->kind == DX_INT) {
        uint32_t mb = dx_lit_min_bits_node(n);
        return target.is_signed ? (mb < target.width) : (mb <= target.width);
    }
    if (n->kind == DX_UNOP && n->op == DOP_NEG && n->lhs && n->lhs->kind == DX_INT) {
        const DxNode *mag = n->lhs;
        if (!target.is_signed) return (mag->uval == 0 && !mag->has_uval_hi);
        uint32_t mb = dx_lit_min_bits_node(mag);
        if (mb < target.width) return 1;
        /* Exact minimum signed value -(2^(width-1)), e.g. -128 (i8), -2147483648 (i32). */
        if (mb == target.width) {
            if (target.width <= 64u)
                return (!mag->has_uval_hi && mag->uval == (1ULL << (target.width - 1u)));
            if (target.width <= 128u)
                return (mag->has_uval_hi && mag->uval == 0ULL &&
                        mag->uval_hi == (1ULL << (target.width - 65u)));
        }
        return 0;
    }
    return 0;
}

static void dx_fprint_node_u128(FILE *f, const DxNode *n) {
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

uint32_t dx_clamp_math_w(uint32_t w) {
    return w > 512u ? 512u : (w == 0 ? 1u : w);
}

/* Exact non-overflowing BV sort implementing D2 mathematical integer semantics
 * inside pure QF_BV (no wraparound on +, -, *, unary -, /, %, comparisons).
 * Explicit wrap_add/wrap_sub/wrap_mul and bitwise ops remain exact machine BV. */
DxSort dx_math_bv_sort(const DxNode *n) {
    if (!n) return (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
    if (n->kind == DX_INT) {
        if (n->sort.kind == DX_SORT_BV && n->sort.width) return n->sort;
        return (DxSort){ .kind = DX_SORT_BV, .width = dx_lit_min_bits_node(n), .is_signed = 0 };
    }
    if (n->kind == DX_VAR || n->kind == DX_FIELD || n->kind == DX_INDEX)
        return effective_sort(n);
    if (n->kind == DX_ITE) {
        DxSort ls = dx_math_bv_sort(n->lhs);
        DxSort rs = dx_math_bv_sort(n->rhs);
        if (ls.kind != DX_SORT_BV || rs.kind != DX_SORT_BV) return effective_sort(n);
        if (ls.is_signed == rs.is_signed)
            return (DxSort){ .kind = DX_SORT_BV, .width = ls.width >= rs.width ? ls.width : rs.width, .is_signed = ls.is_signed };
        uint32_t sl = ls.is_signed ? ls.width : ls.width + 1u;
        uint32_t sr = rs.is_signed ? rs.width : rs.width + 1u;
        return (DxSort){ .kind = DX_SORT_BV, .width = dx_clamp_math_w(sl >= sr ? sl : sr), .is_signed = 1 };
    }
    if (n->kind == DX_CAST)
        return n->sort;
    if (n->kind == DX_UNOP) {
        if (n->op == DOP_NEG && !n->is_wrap) {
            DxSort ls = dx_math_bv_sort(n->lhs);
            if (ls.kind != DX_SORT_BV) return effective_sort(n);
            uint32_t sl = ls.is_signed ? ls.width : ls.width + 1u;
            return (DxSort){ .kind = DX_SORT_BV, .width = dx_clamp_math_w(sl + 1u), .is_signed = 1 };
        }
        return effective_sort(n);
    }
    if (n->kind == DX_BINOP) {
        if (n->is_wrap || n->op == DOP_BAND || n->op == DOP_BOR ||
            n->op == DOP_BXOR || n->op == DOP_SHL || n->op == DOP_SHR)
            return effective_sort(n);
        if (n->op == DOP_ADD || n->op == DOP_SUB || n->op == DOP_MUL ||
            n->op == DOP_DIV || n->op == DOP_MOD) {
            DxSort ls = dx_math_bv_sort(n->lhs);
            DxSort rs = dx_math_bv_sort(n->rhs);
            if (ls.kind != DX_SORT_BV || rs.kind != DX_SORT_BV) return effective_sort(n);
            uint32_t lw = ls.width ? ls.width : 64u;
            uint32_t rw = rs.width ? rs.width : 64u;
            if (n->op == DOP_ADD) {
                if (!ls.is_signed && !rs.is_signed) {
                    /* Exact algebraic identity: for unsigned a-bit * b-bit product plus c-bit term
                     * with c <= max(a, b), (2^a-1)(2^b-1) + (2^c-1) <= 2^(a+b) - 2 < 2^(a+b).
                     * Avoiding the extra +1 bit keeps `i*m+j` and `(i+1)*m` at the same width. */
                    const DxNode *mul_n = NULL;
                    uint32_t other_w = 0;
                    if (n->lhs->kind == DX_BINOP && !n->lhs->is_wrap && n->lhs->op == DOP_MUL) {
                        mul_n = n->lhs; other_w = rw;
                    } else if (n->rhs->kind == DX_BINOP && !n->rhs->is_wrap && n->rhs->op == DOP_MUL) {
                        mul_n = n->rhs; other_w = lw;
                    }
                    if (mul_n) {
                        DxSort ma = dx_math_bv_sort(mul_n->lhs);
                        DxSort mb = dx_math_bv_sort(mul_n->rhs);
                        if (ma.kind == DX_SORT_BV && mb.kind == DX_SORT_BV &&
                            !ma.is_signed && !mb.is_signed && ma.width >= 1u && mb.width >= 1u) {
                            uint32_t m_max = ma.width >= mb.width ? ma.width : mb.width;
                            uint32_t m_sum = ma.width + mb.width;
                            if (other_w <= m_max && m_sum <= 512u)
                                return (DxSort){ .kind = DX_SORT_BV, .width = m_sum, .is_signed = 0 };
                        }
                    }
                    return (DxSort){ .kind = DX_SORT_BV, .width = dx_clamp_math_w((lw >= rw ? lw : rw) + 1u), .is_signed = 0 };
                }
                uint32_t sl = ls.is_signed ? lw : lw + 1u;
                uint32_t sr = rs.is_signed ? rw : rw + 1u;
                return (DxSort){ .kind = DX_SORT_BV, .width = dx_clamp_math_w((sl >= sr ? sl : sr) + 1u), .is_signed = 1 };
            }
            if (n->op == DOP_SUB) {
                uint32_t sl = ls.is_signed ? lw : lw + 1u;
                uint32_t sr = rs.is_signed ? rw : rw + 1u;
                return (DxSort){ .kind = DX_SORT_BV, .width = dx_clamp_math_w((sl >= sr ? sl : sr) + 1u), .is_signed = 1 };
            }
            if (n->op == DOP_MUL) {
                if (!ls.is_signed && !rs.is_signed)
                    return (DxSort){ .kind = DX_SORT_BV, .width = dx_clamp_math_w(lw + rw), .is_signed = 0 };
                uint32_t sl = ls.is_signed ? lw : lw + 1u;
                uint32_t sr = rs.is_signed ? rw : rw + 1u;
                return (DxSort){ .kind = DX_SORT_BV, .width = dx_clamp_math_w(sl + sr), .is_signed = 1 };
            }
            /* DOP_DIV / DOP_MOD: unsigned stays exact in lw; signed needs +1 bit for INT_MIN / -1. */
            if (!ls.is_signed && !rs.is_signed)
                return (DxSort){ .kind = DX_SORT_BV, .width = dx_clamp_math_w(lw >= rw ? lw : rw), .is_signed = 0 };
            uint32_t sl = ls.is_signed ? lw : lw + 1u;
            uint32_t sr = rs.is_signed ? rw : rw + 1u;
            return (DxSort){ .kind = DX_SORT_BV, .width = dx_clamp_math_w((sl >= sr ? sl : sr) + 1u), .is_signed = 1 };
        }
    }
    return effective_sort(n);
}

static void dx_emit_smt_math_as(FILE *f, const DxNode *n, DxSort target,
                                const char *var_prefix, const DxSubst *substs,
                                uint32_t subst_count) {
    if (!n) { fputs("false", f); return; }
    if (n->kind == DX_INT && target.kind == DX_SORT_BV) {
        if (n->sort.kind == DX_SORT_BV && n->sort.is_signed &&
            n->sort.width > 0 && n->sort.width < target.width) {
            int is_neg = 0;
            if (n->sort.width <= 64u)
                is_neg = (!n->has_uval_hi && ((n->uval >> (n->sort.width - 1u)) & 1ULL) != 0ULL);
            else if (n->sort.width <= 128u)
                is_neg = (n->has_uval_hi && ((n->uval_hi >> (n->sort.width - 65u)) & 1ULL) != 0ULL);
            if (is_neg) {
                fprintf(f, "((_ sign_extend %u) (_ bv", target.width - n->sort.width);
                dx_fprint_node_u128(f, n);
                fprintf(f, " %u))", n->sort.width);
                return;
            }
        }
        fputs("(_ bv", f);
        dx_fprint_node_u128(f, n);
        fprintf(f, " %u)", target.width);
        return;
    }
    DxSort src = dx_math_bv_sort(n);
    if (target.kind == DX_SORT_BV && src.kind == DX_SORT_BV && target.width > src.width) {
        uint32_t diff = target.width - src.width;
        fprintf(f, "((_ %s %u) ", src.is_signed ? "sign_extend" : "zero_extend", diff);
        dx_emit_smt_ex(f, n, var_prefix, substs, subst_count, 0);
        fputc(')', f);
        return;
    }
    dx_emit_smt_ex(f, n, var_prefix, substs, subst_count, 0);
}

DxSort dx_math_cmp_sort(const DxNode *l, const DxNode *r) {
    DxSort ls = dx_math_bv_sort(l);
    DxSort rs = dx_math_bv_sort(r);
    if (ls.kind != DX_SORT_BV) return rs;
    if (rs.kind != DX_SORT_BV) return ls;
    if (l && l->kind == DX_INT && l->sort.kind == DX_SORT_LIT_INT) {
        uint32_t lb = dx_lit_min_bits_node(l);
        if (!rs.is_signed)
            return (DxSort){ .kind = DX_SORT_BV, .width = dx_clamp_math_w(rs.width >= lb ? rs.width : lb), .is_signed = 0 };
        uint32_t need = lb + 1u;
        return (DxSort){ .kind = DX_SORT_BV, .width = dx_clamp_math_w(rs.width >= need ? rs.width : need), .is_signed = 1 };
    }
    if (r && r->kind == DX_INT && r->sort.kind == DX_SORT_LIT_INT) {
        uint32_t rb = dx_lit_min_bits_node(r);
        if (!ls.is_signed)
            return (DxSort){ .kind = DX_SORT_BV, .width = dx_clamp_math_w(ls.width >= rb ? ls.width : rb), .is_signed = 0 };
        uint32_t need = rb + 1u;
        return (DxSort){ .kind = DX_SORT_BV, .width = dx_clamp_math_w(ls.width >= need ? ls.width : need), .is_signed = 1 };
    }
    if (ls.is_signed == rs.is_signed)
        return (DxSort){ .kind = DX_SORT_BV, .width = dx_clamp_math_w(ls.width >= rs.width ? ls.width : rs.width), .is_signed = ls.is_signed };
    uint32_t sl = ls.is_signed ? ls.width : ls.width + 1u;
    uint32_t sr = rs.is_signed ? rs.width : rs.width + 1u;
    return (DxSort){ .kind = DX_SORT_BV, .width = dx_clamp_math_w(sl >= sr ? sl : sr), .is_signed = 1 };
}

static int dx_is_bv_atom(const DxNode *n) {
    return n && (n->kind == DX_VAR || n->kind == DX_FIELD ||
                 n->kind == DX_INDEX || n->kind == DX_INT);
}

static void dx_emit_smt_math_mul_as(FILE *f, const DxNode *a, const DxNode *b,
                                    DxSort target, const char *var_prefix,
                                    const DxSubst *substs, uint32_t subst_count) {
    if (a->kind == DX_INT && a->uval == 1ULL) {
        dx_emit_smt_math_as(f, b, target, var_prefix, substs, subst_count);
        return;
    }
    if (b->kind == DX_INT && b->uval == 1ULL) {
        dx_emit_smt_math_as(f, a, target, var_prefix, substs, subst_count);
        return;
    }
    if ((a->kind == DX_INT && a->uval == 0ULL) || (b->kind == DX_INT && b->uval == 0ULL)) {
        fprintf(f, "(_ bv0 %u)", target.width);
        return;
    }
    DxSort la = dx_math_bv_sort(a), lb = dx_math_bv_sort(b);
    DxSort ms;
    if (!la.is_signed && !lb.is_signed) {
        ms = (DxSort){ .kind = DX_SORT_BV, .width = dx_clamp_math_w(la.width + lb.width), .is_signed = 0 };
    } else {
        uint32_t sl = la.is_signed ? la.width : la.width + 1u;
        uint32_t sr = lb.is_signed ? lb.width : lb.width + 1u;
        ms = (DxSort){ .kind = DX_SORT_BV, .width = dx_clamp_math_w(sl + sr), .is_signed = 1 };
    }
    int need_ext = (target.width > ms.width);
    if (need_ext)
        fprintf(f, "((_ %s %u) ", ms.is_signed ? "sign_extend" : "zero_extend", target.width - ms.width);
    fputs("(bvmul ", f);
    dx_emit_smt_math_as(f, a, ms, var_prefix, substs, subst_count);
    fputc(' ', f);
    dx_emit_smt_math_as(f, b, ms, var_prefix, substs, subst_count);
    fputc(')', f);
    if (need_ext) fputc(')', f);
}

void dx_emit_smt(FILE *f, const DxNode *n, const char *var_prefix,
                 const DxSubst *substs, uint32_t subst_count) {
    dx_emit_smt_ex(f, n, var_prefix, substs, subst_count, 0);
}

void dx_emit_smt_ex(FILE *f, const DxNode *n, const char *var_prefix,
                    const DxSubst *substs, uint32_t subst_count, int in_bv_wrap) {
    if (!n) { fputs("false", f); return; }
    const char *pfx = var_prefix ? var_prefix : "v_";
    switch (n->kind) {
    case DX_BOOL:
        fputs(n->uval ? "true" : "false", f);
        break;
    case DX_INT: {
        DxSort s = effective_sort(n);
        if (s.kind == DX_SORT_INT)
            dx_fprint_node_u128(f, n);
        else {
            fputs("(_ bv", f);
            dx_fprint_node_u128(f, n);
            fprintf(f, " %u)", s.width);
        }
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
        if (n->lhs && n->lhs->sort.kind == DX_SORT_SEQ) {
            char *ibuf = NULL; size_t isz = 0;
            FILE *imf = open_memstream(&ibuf, &isz);
            if (imf) {
                dx_emit_smt_as(imf, n->rhs, idx_s, var_prefix, substs, subst_count);
                fclose(imf);
            }
            if (n->sort.kind == DX_SORT_INT) {
                dx_emit_seq_elem_int(f, n->lhs, ibuf ? ibuf : "0", var_prefix, substs, subst_count);
            } else {
                dx_emit_seq_elem(f, n->lhs, ibuf ? ibuf : "(_ bv0 64)", var_prefix, substs, subst_count);
            }
            free(ibuf);
            break;
        }
        const DxNode *arr_sub = NULL;
        if (n->lhs && n->lhs->kind == DX_VAR && !n->lhs->is_raw_smt)
            arr_sub = find_subst(n->lhs->name, substs, subst_count);
        else if (n->lhs && n->lhs->kind == DX_FIELD && n->lhs->flat_sym)
            arr_sub = find_subst(n->lhs->flat_sym, substs, subst_count);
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
        dx_emit_smt_ex(f, n->lhs, var_prefix, substs, subst_count, 1);
        fputc(' ', f);
        if (arr_sub && arr_sub->arr_base_off && idx_s.kind == DX_SORT_BV && idx_s.width == 64) {
            fprintf(f, "(bvadd %s ", arr_sub->arr_base_off);
            dx_emit_smt_as(f, n->rhs, idx_s, var_prefix, substs, subst_count);
            fputc(')', f);
        } else {
            dx_emit_smt_as(f, n->rhs, idx_s, var_prefix, substs, subst_count);
        }
        fputc(')', f);
        break;
    }
    case DX_FIELD: {
        if (n->flat_sym) {
            const DxNode *sub = find_subst(n->flat_sym, substs, subst_count);
            if (sub) {
                if (n->mir_type && (n->mir_type->kind == MIR_TY_ARRAY ||
                                    n->mir_type->kind == MIR_TY_VEC ||
                                    n->mir_type->kind == MIR_TY_VIEW_SLICE))
                    fputs(sub->name, f);
                else
                    dx_emit_smt_as(f, sub, effective_sort(n), var_prefix, NULL, 0);
                break;
            }
        }
        fprintf(f, "%s%s", pfx, n->flat_sym ? n->flat_sym : "field");
        break;
    }
    case DX_ITE: {
        DxSort s = (!in_bv_wrap && effective_sort(n).kind == DX_SORT_BV) ? dx_math_bv_sort(n) : effective_sort(n);
        fputs("(ite ", f);
        dx_emit_smt_ex(f, n->cond, var_prefix, substs, subst_count, in_bv_wrap);
        fputc(' ', f);
        if (s.kind == DX_SORT_BOOL) dx_emit_smt_ex(f, n->lhs, var_prefix, substs, subst_count, in_bv_wrap);
        else if (!in_bv_wrap && s.kind == DX_SORT_BV) dx_emit_smt_math_as(f, n->lhs, s, var_prefix, substs, subst_count);
        else dx_emit_smt_as(f, n->lhs, s, var_prefix, substs, subst_count);
        fputc(' ', f);
        if (s.kind == DX_SORT_BOOL) dx_emit_smt_ex(f, n->rhs, var_prefix, substs, subst_count, in_bv_wrap);
        else if (!in_bv_wrap && s.kind == DX_SORT_BV) dx_emit_smt_math_as(f, n->rhs, s, var_prefix, substs, subst_count);
        else dx_emit_smt_as(f, n->rhs, s, var_prefix, substs, subst_count);
        fputc(')', f);
        break;
    }
    case DX_CAST: {
        DxSort dst = n->sort;
        DxSort src = effective_sort(n->lhs);
        if (dst.kind == DX_SORT_BOOL) {
            if (src.kind == DX_SORT_BOOL) dx_emit_smt_ex(f, n->lhs, var_prefix, substs, subst_count, in_bv_wrap);
            else if (src.kind == DX_SORT_INT) {
                fputs("(distinct ", f);
                dx_emit_smt_ex(f, n->lhs, var_prefix, substs, subst_count, in_bv_wrap);
                fputs(" 0)", f);
            } else {
                fputs("(distinct ", f);
                dx_emit_smt_ex(f, n->lhs, var_prefix, substs, subst_count, in_bv_wrap);
                fprintf(f, " (_ bv0 %u))", src.width ? src.width : 64u);
            }
            break;
        }
        if (dst.kind == DX_SORT_INT) {
            if (src.kind == DX_SORT_INT) dx_emit_smt_ex(f, n->lhs, var_prefix, substs, subst_count, in_bv_wrap);
            else if (src.kind == DX_SORT_BOOL) {
                fputs("(ite ", f);
                dx_emit_smt_ex(f, n->lhs, var_prefix, substs, subst_count, in_bv_wrap);
                fputs(" 1 0)", f);
            } else {
                fprintf(f, "(%s ", src.is_signed ? "sbv_to_int" : "ubv_to_int");
                dx_emit_smt_ex(f, n->lhs, var_prefix, substs, subst_count, in_bv_wrap);
                fputc(')', f);
            }
            break;
        }
        if (dst.kind == DX_SORT_BV) {
            if (n->lhs->kind == DX_INT) {
                fputs("(_ bv", f);
                dx_fprint_node_u128(f, n->lhs);
                fprintf(f, " %u)", dst.width);
            } else if (src.kind == DX_SORT_BOOL) {
                fprintf(f, "(ite ");
                dx_emit_smt_ex(f, n->lhs, var_prefix, substs, subst_count, in_bv_wrap);
                fprintf(f, " (_ bv1 %u) (_ bv0 %u))", dst.width, dst.width);
            } else if (src.kind == DX_SORT_INT) {
                fprintf(f, "((_ int2bv %u) ", dst.width);
                dx_emit_smt_ex(f, n->lhs, var_prefix, substs, subst_count, in_bv_wrap);
                fputc(')', f);
            } else if (src.kind == DX_SORT_BV) {
                if (dst.width == src.width) {
                    dx_emit_smt_ex(f, n->lhs, var_prefix, substs, subst_count, in_bv_wrap);
                } else if (dst.width > src.width) {
                    fprintf(f, "((_ %s %u) ", src.is_signed ? "sign_extend" : "zero_extend", dst.width - src.width);
                    dx_emit_smt_ex(f, n->lhs, var_prefix, substs, subst_count, in_bv_wrap);
                    fputc(')', f);
                } else {
                    fprintf(f, "((_ extract %u 0) ", dst.width - 1u);
                    dx_emit_smt_ex(f, n->lhs, var_prefix, substs, subst_count, in_bv_wrap);
                    fputc(')', f);
                }
            } else {
                dx_emit_smt_ex(f, n->lhs, var_prefix, substs, subst_count, in_bv_wrap);
            }
            break;
        }
        dx_emit_smt_ex(f, n->lhs, var_prefix, substs, subst_count, in_bv_wrap);
        break;
    }
    case DX_UNOP: {
        DxSort s = (!in_bv_wrap && !n->is_wrap && n->op == DOP_NEG && effective_sort(n).kind == DX_SORT_BV)
                       ? dx_math_bv_sort(n) : effective_sort(n);
        if (n->op == DOP_NOT) {
            fputs("(not ", f);
            dx_emit_smt_ex(f, n->lhs, var_prefix, substs, subst_count, in_bv_wrap);
            fputc(')', f);
        } else if (n->op == DOP_BNOT) {
            fputs("(bvnot ", f);
            dx_emit_smt_as(f, n->lhs, s, var_prefix, substs, subst_count);
            fputc(')', f);
        } else if (s.kind == DX_SORT_FLOAT) {
            const DxFloatTheoryOps *ft = dx_get_float_theory();
            if (ft && ft->emit_unop && ft->emit_unop(f, n->op, n->lhs, var_prefix, substs, subst_count))
                break;
            fputs("(bvneg ", f);
            dx_emit_smt_as(f, n->lhs, s, var_prefix, substs, subst_count);
            fputc(')', f);
        } else if (!in_bv_wrap && !n->is_wrap && s.kind == DX_SORT_BV) {
            fputs("(bvneg ", f);
            dx_emit_smt_math_as(f, n->lhs, s, var_prefix, substs, subst_count);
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
            dx_emit_smt_ex(f, n->lhs, var_prefix, substs, subst_count, in_bv_wrap);
            fputc(' ', f);
            dx_emit_smt_ex(f, n->rhs, var_prefix, substs, subst_count, in_bv_wrap);
            fputc(')', f);
            break;
        }
        if ((n->op == DOP_EQ || n->op == DOP_NE) &&
            n->lhs->sort.kind == DX_SORT_BOOL && n->rhs->sort.kind == DX_SORT_BOOL) {
            fprintf(f, "(%s ", n->op == DOP_EQ ? "=" : "distinct");
            dx_emit_smt_ex(f, n->lhs, var_prefix, substs, subst_count, in_bv_wrap);
            fputc(' ', f);
            dx_emit_smt_ex(f, n->rhs, var_prefix, substs, subst_count, in_bv_wrap);
            fputc(')', f);
            break;
        }
        int is_bitwise = (n->op == DOP_BOR || n->op == DOP_BXOR || n->op == DOP_BAND ||
                          n->op == DOP_SHL || n->op == DOP_SHR);
        int wrap_ctx = in_bv_wrap || n->is_wrap || is_bitwise;
        DxSort ls = effective_sort(n->lhs), rs = effective_sort(n->rhs);
        DxSort cs = effective_sort(n);
        if (ls.kind == DX_SORT_FLOAT || rs.kind == DX_SORT_FLOAT) {
            const DxFloatTheoryOps *ft = dx_get_float_theory();
            if (ft && ft->emit_binop && ft->emit_binop(f, n->op, n->lhs, n->rhs, var_prefix, substs, subst_count))
                break;
        }
        if (!wrap_ctx && (ls.kind == DX_SORT_BV || rs.kind == DX_SORT_BV ||
                          (ls.kind == DX_SORT_LIT_INT && rs.kind == DX_SORT_BV))) {
            if (n->op >= DOP_EQ && n->op <= DOP_GE) {
                cs = dx_math_cmp_sort(n->lhs, n->rhs);
            } else if (n->op == DOP_ADD || n->op == DOP_SUB || n->op == DOP_MUL ||
                       n->op == DOP_DIV || n->op == DOP_MOD) {
                cs = dx_math_bv_sort(n);
            }
        } else if (n->op >= DOP_EQ && n->op <= DOP_GE) {
            if (n->lhs->sort.kind == DX_SORT_LIT_INT) cs = rs;
            else if (n->rhs->sort.kind == DX_SORT_LIT_INT) cs = ls;
            else if (ls.kind == DX_SORT_BV && rs.kind == DX_SORT_BV) {
                if (ls.is_signed == rs.is_signed) {
                    cs = ls.width >= rs.width ? ls : rs;
                } else {
                    uint32_t lw = ls.width + !ls.is_signed, rw = rs.width + !rs.is_signed;
                    cs = (DxSort){ .kind = DX_SORT_BV, .width = lw >= rw ? lw : rw, .is_signed = 1 };
                }
            }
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
        /* Fast exact bridge for signed atom div/rem: reuses W-bit bvsdiv/bvsrem so
         * Z3/cvc5 solve `ret == a / d` by congruence instead of bit-blasting two widths. */
        if (!wrap_ctx && (n->op == DOP_DIV || n->op == DOP_MOD) &&
            dx_is_bv_atom(n->lhs) && dx_is_bv_atom(n->rhs) &&
            ls.kind == DX_SORT_BV && rs.kind == DX_SORT_BV &&
            ls.is_signed && rs.is_signed && ls.width == rs.width &&
            ls.width >= 2u && ls.width <= 64u && cs.width == ls.width + 1u) {
            uint32_t w = ls.width;
            uint64_t imin = (w >= 64u) ? (1ULL << 63) : (1ULL << (w - 1u));
            uint64_t neg1 = (w >= 64u) ? ~0ULL : ((1ULL << w) - 1ULL);
            fputs("(ite (and (= ", f);
            dx_emit_smt_as_ex(f, n->lhs, ls, var_prefix, substs, subst_count, 1);
            fprintf(f, " (_ bv%llu %u)) (= ", (unsigned long long)imin, w);
            dx_emit_smt_as_ex(f, n->rhs, rs, var_prefix, substs, subst_count, 1);
            fprintf(f, " (_ bv%llu %u))) ", (unsigned long long)neg1, w);
            if (n->op == DOP_DIV)
                fprintf(f, "(_ bv%llu %u)", (unsigned long long)imin, cs.width);
            else
                fprintf(f, "(_ bv0 %u)", cs.width);
            fprintf(f, " ((_ sign_extend 1) (%s ", n->op == DOP_DIV ? "bvsdiv" : "bvsrem");
            dx_emit_smt_as_ex(f, n->lhs, ls, var_prefix, substs, subst_count, 1);
            fputc(' ', f);
            dx_emit_smt_as_ex(f, n->rhs, rs, var_prefix, substs, subst_count, 1);
            fputs(")))", f);
            break;
        }
        /* Exact math-int distributivity for (x +/- y) * z and z * (x +/- y) when z is
         * an atom, allowing solvers to share inner `x * z` terms across widths. */
        if (!wrap_ctx && n->op == DOP_MUL && cs.kind == DX_SORT_BV && cs.width <= 256u) {
            const DxNode *sum_n = NULL, *atom_n = NULL;
            if (n->lhs->kind == DX_BINOP && !n->lhs->is_wrap &&
                (n->lhs->op == DOP_ADD || n->lhs->op == DOP_SUB) && dx_is_bv_atom(n->rhs)) {
                sum_n = n->lhs; atom_n = n->rhs;
            } else if (n->rhs->kind == DX_BINOP && !n->rhs->is_wrap &&
                       (n->rhs->op == DOP_ADD || n->rhs->op == DOP_SUB) && dx_is_bv_atom(n->lhs)) {
                sum_n = n->rhs; atom_n = n->lhs;
            }
            if (sum_n && atom_n &&
                dx_math_bv_sort(sum_n->lhs).kind == DX_SORT_BV &&
                dx_math_bv_sort(sum_n->rhs).kind == DX_SORT_BV) {
                fprintf(f, "(%s ", sum_n->op == DOP_ADD ? "bvadd" : "bvsub");
                dx_emit_smt_math_mul_as(f, sum_n->lhs, atom_n, cs, var_prefix, substs, subst_count);
                fputc(' ', f);
                dx_emit_smt_math_mul_as(f, sum_n->rhs, atom_n, cs, var_prefix, substs, subst_count);
                fputc(')', f);
                break;
            }
        }
        fprintf(f, "(%s ", op);
        if (!wrap_ctx && cs.kind == DX_SORT_BV) {
            dx_emit_smt_math_as(f, n->lhs, cs, var_prefix, substs, subst_count);
            fputc(' ', f);
            dx_emit_smt_math_as(f, n->rhs, cs, var_prefix, substs, subst_count);
        } else {
            dx_emit_smt_as_ex(f, n->lhs, cs, var_prefix, substs, subst_count, 1);
            fputc(' ', f);
            dx_emit_smt_as_ex(f, n->rhs, cs, var_prefix, substs, subst_count, 1);
        }
        fputc(')', f);
        break;
    }
    case DX_FORALL:
    case DX_EXISTS:
    case DX_SEQ_EMPTY:
    case DX_SEQ_CONTENTS:
    case DX_SEQ_SLICE:
    case DX_SEQ_CONCAT:
    case DX_SEQ_PUSH:
        fputs("false", f);
        break;
    case DX_SEQ_LEN:
        if (n->sort.kind == DX_SORT_INT) {
            if (n->lhs && n->lhs->kind == DX_SEQ_EMPTY) fputs("0", f);
            else {
                fputs("(bv2nat ", f);
                dx_emit_seq_len(f, n->lhs, var_prefix, substs, subst_count);
                fputc(')', f);
            }
        } else {
            dx_emit_seq_len(f, n->lhs, var_prefix, substs, subst_count);
        }
        break;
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
    /* A wall-clock budget per query. Never pass Z3 a zero (unlimited) timeout. */
    unsigned seconds = 10;
    const char *limit = getenv("WKY_Z3_TIMEOUT_SECONDS");
    if (limit && isdigit((unsigned char)*limit)) {
        char *end;
        unsigned long parsed = strtoul(limit, &end, 10);
        if (!*end && parsed >= 1 && parsed <= 120) seconds = (unsigned)parsed;
    }
    char timeout[16];
    snprintf(timeout, sizeof(timeout), "-T:%u", seconds);
    char *argv[] = { "z3", timeout, "-smt2", smt_path, NULL };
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
    if (n->kind == DX_FORALL || n->kind == DX_EXISTS) {
        /* Definedness of quantifier bodies is collected under the real range guard. */
        return;
    }
    if (n->kind == DX_ITE) {
        dx_walk_definedness(arena, n->cond, var_prefix, substs, subst_count, guard, arr, cnt, cap);
        char *cs = dx_smt_to_arena(arena, n->cond, var_prefix, substs, subst_count, NULL);
        char *tg = (!strcmp(guard, "true")) ? cs : dx_fmt_arena(arena, "(and %s %s)", guard, cs);
        if (n->is_domain_guard) {
            dx_push_def(arena, arr, cnt, cap, cs, "domain",
                        "math fn domain precondition may not hold at call site", guard);
            dx_walk_definedness(arena, n->lhs, var_prefix, substs, subst_count, tg, arr, cnt, cap);
            return;
        }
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
                if (w == 128u) {
                    dx_push_def(arena, arr, cnt, cap,
                                dx_fmt_arena(arena,
                                             "(not (and (= %s (_ bv170141183460469231731687303715884105728 128)) (= %s (_ bv340282366920938463463374607431768211455 128))))",
                                             ls, rs),
                                "div0", "signed INT_MIN / -1 or INT_MIN % -1 in specification may overflow", guard);
                } else {
                    uint64_t imin = (w >= 64u) ? (1ULL << 63) : (1ULL << (w - 1u));
                    uint64_t neg1 = (w >= 64u) ? ~0ULL : ((1ULL << w) - 1ULL);
                    dx_push_def(arena, arr, cnt, cap,
                                dx_fmt_arena(arena, "(not (and (= %s (_ bv%llu %u)) (= %s (_ bv%llu %u))))",
                                             ls, (unsigned long long)imin, w,
                                             rs, (unsigned long long)neg1, w),
                                "div0", "signed INT_MIN / -1 or INT_MIN % -1 in specification may overflow", guard);
                }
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
    } else if (n->kind == DX_SEQ_SLICE) {
        DxSort u64s = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
        char *lo_s = (n->lhs && n->lhs->kind == DX_INT) ? dx_fmt_arena(arena, "(_ bv%llu 64)", (unsigned long long)n->lhs->uval)
                                                        : dx_smt_to_arena(arena, n->lhs, var_prefix, substs, subst_count, &u64s);
        char *hi_s = (n->rhs && n->rhs->kind == DX_INT) ? dx_fmt_arena(arena, "(_ bv%llu 64)", (unsigned long long)n->rhs->uval)
                                                        : dx_smt_to_arena(arena, n->rhs, var_prefix, substs, subst_count, &u64s);
        char *lbuf = NULL; size_t lsz = 0;
        FILE *lf = open_memstream(&lbuf, &lsz);
        if (lf) { dx_emit_seq_len(lf, n->cond, var_prefix, substs, subst_count); fclose(lf); }
        char *len_s = arena_strdup(arena, lbuf ? lbuf : "(_ bv0 64)");
        free(lbuf);
        dx_push_def(arena, arr, cnt, cap,
                    dx_fmt_arena(arena, "(and (bvule %s %s) (bvule %s %s))", lo_s, hi_s, hi_s, len_s),
                    "bounds", "seq slice bounds may exceed sequence length", guard);
        return;
    } else if (n->kind == DX_INDEX && n->lhs && n->lhs->sort.kind == DX_SORT_SEQ) {
        DxSort u64s = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
        char *is_s = (n->rhs && n->rhs->kind == DX_INT) ? dx_fmt_arena(arena, "(_ bv%llu 64)", (unsigned long long)n->rhs->uval)
                                                        : dx_smt_to_arena(arena, n->rhs, var_prefix, substs, subst_count, &u64s);
        char *lbuf = NULL; size_t lsz = 0;
        FILE *lf = open_memstream(&lbuf, &lsz);
        if (lf) { dx_emit_seq_len(lf, n->lhs, var_prefix, substs, subst_count); fclose(lf); }
        char *len_s = arena_strdup(arena, lbuf ? lbuf : "(_ bv0 64)");
        free(lbuf);
        dx_push_def(arena, arr, cnt, cap,
                    dx_fmt_arena(arena, "(bvult %s %s)", is_s, len_s),
                    "bounds", "seq index in specification may be out of bounds", guard);
        return;
    } else if (n->kind == DX_INDEX) {
        if (n->lhs && n->lhs->kind == DX_VAR && n->lhs->mir_type &&
            n->lhs->mir_type->kind == MIR_TY_VIEW_SLICE) {
            DxSort idx = effective_sort(n->rhs);
            DxSort len_sort = idx.kind == DX_SORT_INT ? idx : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 1 };
            DxSort boolean = { .kind = DX_SORT_BOOL };
            DxNode len = { .kind = DX_FIELD, .lhs = n->lhs, .field = "len", .sort = len_sort,
                           .flat_sym = dx_fmt_arena(arena, "%s__len", n->lhs->name) };
            DxNode zero = { .kind = DX_INT, .sort = len_sort };
            DxNode nonnegative = { .kind = DX_BINOP, .op = DOP_LE, .lhs = &zero, .rhs = n->rhs, .sort = boolean };
            DxNode below_len = { .kind = DX_BINOP, .op = DOP_LT, .lhs = n->rhs, .rhs = &len, .sort = boolean };
            DxNode in_bounds = { .kind = DX_BINOP, .op = DOP_AND,
                                 .lhs = &nonnegative, .rhs = &below_len, .sort = boolean };
            char *pred = dx_smt_to_arena(arena, &in_bounds, var_prefix, substs, subst_count, &boolean);
            dx_push_def(arena, arr, cnt, cap, pred,
                        "bounds", "slice index in specification may be out of bounds", guard);
        }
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
                DxSort ms = n->rhs->is_wrap ? effective_sort(n->rhs) : dx_math_bv_sort(n->rhs);
                if (ms.kind == DX_SORT_BV) {
                    uint32_t lb = dx_lit_min_bits(len);
                    uint32_t tw = ms.width >= lb + (ms.is_signed ? 1u : 0u)
                                      ? ms.width : (lb + (ms.is_signed ? 1u : 0u));
                    if (tw < 64u) tw = 64u;
                    DxSort tgt = { .kind = DX_SORT_BV, .width = dx_clamp_math_w(tw), .is_signed = ms.is_signed };
                    char *mbuf = NULL; size_t msz = 0;
                    FILE *mf = open_memstream(&mbuf, &msz);
                    if (mf) {
                        if (n->rhs->is_wrap) dx_emit_smt_as_ex(mf, n->rhs, tgt, var_prefix, substs, subst_count, 1);
                        else dx_emit_smt_math_as(mf, n->rhs, tgt, var_prefix, substs, subst_count);
                        fclose(mf);
                    }
                    char *is_s = arena_strdup(arena, mbuf ? mbuf : "(_ bv0 64)");
                    free(mbuf);
                    if (tgt.is_signed) {
                        dx_push_def(arena, arr, cnt, cap,
                                    dx_fmt_arena(arena, "(and (bvsge %s (_ bv0 %u)) (bvslt %s (_ bv%llu %u)))",
                                                 is_s, tgt.width, is_s, (unsigned long long)len, tgt.width),
                                    "bounds", "array index in specification may be out of bounds", guard);
                    } else {
                        dx_push_def(arena, arr, cnt, cap,
                                    dx_fmt_arena(arena, "(bvult %s (_ bv%llu %u))",
                                                 is_s, (unsigned long long)len, tgt.width),
                                    "bounds", "array index in specification may be out of bounds", guard);
                    }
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
}

static void dx_emit_undef_rec(FILE *f, const DxNode *n, const char **seen, uint32_t *cnt) {
    if (!n) return;
    if (n->kind == DX_ITE && n->is_domain_guard && n->rhs &&
        n->rhs->kind == DX_VAR && n->rhs->is_raw_smt && n->rhs->name) {
        int dup = 0;
        for (uint32_t i = 0; i < *cnt; ++i)
            if (!strcmp(seen[i], n->rhs->name)) { dup = 1; break; }
        if (!dup && *cnt < 128u) {
            seen[(*cnt)++] = n->rhs->name;
            fprintf(f, "(declare-const %s ", n->rhs->name);
            dx_emit_sort(f, effective_sort(n->rhs));
            fputs(")\n", f);
        }
        dx_emit_undef_rec(f, n->cond, seen, cnt);
        dx_emit_undef_rec(f, n->lhs, seen, cnt);
        return;
    }
    dx_emit_undef_rec(f, n->cond, seen, cnt);
    dx_emit_undef_rec(f, n->lhs, seen, cnt);
    dx_emit_undef_rec(f, n->rhs, seen, cnt);
}

void dx_emit_undef_decls(FILE *f, const DxNode *n) {
    if (!f || !n) return;
    const char *seen[128];
    uint32_t cnt = 0;
    dx_emit_undef_rec(f, n, seen, &cnt);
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
    DxVar *qvars = arena_alloc(arena, sizeof(*qvars) * (dx_pc + 2u));
    if (dx_pc) memcpy(qvars, pvars, sizeof(*qvars) * dx_pc);
    qvars[dx_pc] = (DxVar){ .name = "ret", .sort = ret_sort, .mir_type = fn->ret_type };
    qvars[dx_pc + 1u] = (DxVar){ .name = "return", .sort = ret_sort, .mir_type = fn->ret_type };

    DxVar *ok_qvars = qvars;
    uint32_t ok_qc = dx_pc + 2u;
    DxVar *err_qvars = qvars;
    uint32_t err_qc = dx_pc + 2u;
    if (fn->ret_type && fn->ret_type->kind == MIR_TY_RESULT) {
        MirType *ok_ty = fn->ret_type->inner;
        if (ok_ty && ok_ty->kind != MIR_TY_VOID) {
            DxSort ok_sort = force_math_int
                                 ? (DxSort){ .kind = DX_SORT_INT }
                                 : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
            (void)dx_sort_from_mir_type(ok_ty, force_math_int, &ok_sort);
            ok_qvars = arena_alloc(arena, sizeof(*ok_qvars) * (dx_pc + 2u));
            if (dx_pc) memcpy(ok_qvars, pvars, sizeof(*ok_qvars) * dx_pc);
            ok_qvars[dx_pc] = (DxVar){ .name = "ret", .sort = ok_sort, .mir_type = ok_ty };
            ok_qvars[dx_pc + 1u] = (DxVar){ .name = "return", .sort = ok_sort, .mir_type = ok_ty };
        } else {
            ok_qvars = pvars;
            ok_qc = dx_pc;
        }
        MirType *err_ty = fn->ret_type->error;
        if (err_ty && err_ty->kind != MIR_TY_VOID) {
            DxSort err_sort = force_math_int
                                  ? (DxSort){ .kind = DX_SORT_INT }
                                  : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
            (void)dx_sort_from_mir_type(err_ty, force_math_int, &err_sort);
            err_qvars = arena_alloc(arena, sizeof(*err_qvars) * (dx_pc + 2u));
            if (dx_pc) memcpy(err_qvars, pvars, sizeof(*err_qvars) * dx_pc);
            err_qvars[dx_pc] = (DxVar){ .name = "ret", .sort = err_sort, .mir_type = err_ty };
            err_qvars[dx_pc + 1u] = (DxVar){ .name = "return", .sort = err_sort, .mir_type = err_ty };
        } else {
            err_qvars = pvars;
            err_qc = dx_pc;
        }
    }

    DxNode *req_n = NULL, *ens_n = NULL, *ok_n = NULL, *err_n = NULL;
    int esc = 0;
    int v2 = fn->assurance.is_contract_v2;
    if (fn->requires_expr && fn->requires_expr[0] &&
        !dx_parse_and_check_v2(arena, mod, fn->requires_expr, pvars, dx_pc,
                               force_math_int, 0, 1, 0, &req_n, NULL, &esc, err_buf, err_cap))
        return 0;
    if (fn->ensures_expr && fn->ensures_expr[0] &&
        !dx_parse_and_check_v2(arena, mod, fn->ensures_expr, qvars, dx_pc + 2u,
                               force_math_int, 0, 1, v2, &ens_n, NULL, &esc, err_buf, err_cap))
        return 0;
    if (fn->ensures_ok_expr && fn->ensures_ok_expr[0] &&
        !dx_parse_and_check_v2(arena, mod, fn->ensures_ok_expr, ok_qvars, ok_qc,
                               force_math_int, 0, 1, v2, &ok_n, NULL, &esc, err_buf, err_cap))
        return 0;
    if (fn->ensures_err_expr && fn->ensures_err_expr[0] &&
        !dx_parse_and_check_v2(arena, mod, fn->ensures_err_expr, err_qvars, err_qc,
                               force_math_int, 0, 1, v2, &err_n, NULL, &esc, err_buf, err_cap))
        return 0;
    fn->req_ast = req_n;
    fn->ens_ast = ens_n;
    fn->ens_ok_ast = ok_n;
    fn->ens_err_ast = err_n;
    fn->contracts_ast_mode = mode;
    return 1;
}

static const char *dx_emit_range_pred(Arena *arena, const DxNode *lo, const DxNode *hi,
                                      int incl, const char *idx_smt, DxSort idx_sort,
                                      const char *var_prefix, const DxSubst *substs, uint32_t subst_count) {
    char *buf = NULL; size_t sz = 0;
    FILE *mf = open_memstream(&buf, &sz);
    if (!mf) return "true";
    DxNode idx_node = {
        .kind = DX_VAR, .name = idx_smt, .is_raw_smt = 1, .sort = idx_sort
    };
    DxSort clo = dx_math_cmp_sort(lo, &idx_node);
    DxSort chi = dx_math_cmp_sort(&idx_node, hi);
    if (idx_sort.kind == DX_SORT_INT) {
        fputs("(and (<= ", mf);
        dx_emit_smt_ex(mf, lo, var_prefix, substs, subst_count, 0);
        fprintf(mf, " %s) (%s %s ", idx_smt, incl ? "<=" : "<", idx_smt);
        dx_emit_smt_ex(mf, hi, var_prefix, substs, subst_count, 0);
        fputs("))", mf);
    } else {
        fprintf(mf, "(and (%s ", clo.is_signed ? "bvsle" : "bvule");
        dx_emit_smt_math_as(mf, lo, clo, var_prefix, substs, subst_count);
        fputc(' ', mf);
        dx_emit_smt_math_as(mf, &idx_node, clo, var_prefix, substs, subst_count);
        fprintf(mf, ") (%s ", chi.is_signed ? (incl ? "bvsle" : "bvslt") : (incl ? "bvule" : "bvult"));
        dx_emit_smt_math_as(mf, &idx_node, chi, var_prefix, substs, subst_count);
        fputc(' ', mf);
        dx_emit_smt_math_as(mf, hi, chi, var_prefix, substs, subst_count);
        fputs("))", mf);
    }
    fclose(mf);
    char *out = arena_strdup(arena, buf);
    free(buf);
    return out;
}

int dx_skolemize_forall_dyn(Arena *arena, const DxNode *n,
                            const char *var_prefix,
                            const DxSubst *substs, uint32_t subst_count,
                            FILE *decl_f, uint32_t *seq_p,
                            const char *guard_smt,
                            DxQuantOblig **out_obs, uint32_t *out_cnt, uint32_t *out_cap,
                            DxDefinedOb **def_arr, uint32_t *def_cnt, uint32_t *def_cap,
                            const char ***sk_terms, uint32_t *sk_cnt, uint32_t *sk_cap,
                            char *err_buf, size_t err_cap) {
    if (!n) return 1;
    const char *eff_g = (guard_smt && guard_smt[0]) ? guard_smt : "true";
    if (!dx_forall_is_well_placed(n)) {
        snprintf(err_buf, err_cap,
                 "bounded forall(...) must appear at top level, inside '&&', or on one side of '||' / implication (use Lean for negated/disjunctive quantifiers)");
        return 0;
    }
    if (n->kind == DX_BINOP && n->op == DOP_AND && (dx_has_forall(n->lhs) || dx_has_forall(n->rhs))) {
        return dx_skolemize_forall_dyn(arena, n->lhs, var_prefix, substs, subst_count,
                                       decl_f, seq_p, eff_g, out_obs, out_cnt, out_cap,
                                       def_arr, def_cnt, def_cap, sk_terms, sk_cnt, sk_cap, err_buf, err_cap) &&
               dx_skolemize_forall_dyn(arena, n->rhs, var_prefix, substs, subst_count,
                                       decl_f, seq_p, eff_g, out_obs, out_cnt, out_cap,
                                       def_arr, def_cnt, def_cap, sk_terms, sk_cnt, sk_cap, err_buf, err_cap);
    }
    if (n->kind == DX_BINOP && n->op == DOP_OR && (dx_has_forall(n->lhs) || dx_has_forall(n->rhs))) {
        const DxNode *pure_side = !dx_has_forall(n->lhs) ? n->lhs : (!dx_has_forall(n->rhs) ? n->rhs : NULL);
        const DxNode *q_side = !dx_has_forall(n->lhs) ? n->rhs : n->lhs;
        if (!pure_side) {
            snprintf(err_buf, err_cap, "disjunction with forall(...) on both sides requires Lean");
            return 0;
        }
        if (def_arr && def_cnt && def_cap)
            dx_walk_definedness(arena, pure_side, var_prefix, substs, subst_count, eff_g, def_arr, def_cnt, def_cap);
        char *ps = dx_smt_to_arena(arena, pure_side, var_prefix, substs, subst_count, NULL);
        const char *neg_p = dx_fmt_arena(arena, "(not %s)", ps);
        const char *ng = (!strcmp(eff_g, "true")) ? neg_p : dx_fmt_arena(arena, "(and %s %s)", eff_g, neg_p);
        return dx_skolemize_forall_dyn(arena, q_side, var_prefix, substs, subst_count,
                                       decl_f, seq_p, ng, out_obs, out_cnt, out_cap,
                                       def_arr, def_cnt, def_cap, sk_terms, sk_cnt, sk_cap, err_buf, err_cap);
    }
    if (n->kind == DX_FORALL) {
        DxSort is = (n->cond && n->cond->sort.kind == DX_SORT_INT)
                        ? (DxSort){ .kind = DX_SORT_INT }
                        : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
        char *sk = dx_fmt_arena(arena, "_sk%u", (*seq_p)++);
        fprintf(decl_f, "(declare-const %s ", sk);
        dx_emit_sort(decl_f, is);
        fputs(")\n", decl_f);
        if (sk_terms && sk_cnt && sk_cap) {
            if (*sk_cnt == *sk_cap) {
                uint32_t nc = *sk_cap ? (*sk_cap * 2u) : 32u;
                const char **nt = realloc(*sk_terms, sizeof(*nt) * nc);
                if (!nt) abort();
                *sk_terms = nt;
                *sk_cap = nc;
            }
            (*sk_terms)[(*sk_cnt)++] = sk;
        }
        if (def_arr && def_cnt && def_cap) {
            dx_walk_definedness(arena, n->cond, var_prefix, substs, subst_count, eff_g, def_arr, def_cnt, def_cap);
            dx_walk_definedness(arena, n->lhs, var_prefix, substs, subst_count, eff_g, def_arr, def_cnt, def_cap);
        }
        const char *rng = dx_emit_range_pred(arena, n->cond, n->lhs, n->uval != 0, sk, is,
                                             var_prefix, substs, subst_count);
        const char *ng = (!strcmp(eff_g, "true")) ? rng : dx_fmt_arena(arena, "(and %s %s)", eff_g, rng);
        DxNode *sk_node = arena_alloc(arena, sizeof(*sk_node));
        memset(sk_node, 0, sizeof(*sk_node));
        sk_node->kind = DX_VAR;
        sk_node->name = sk;
        sk_node->is_raw_smt = 1;
        sk_node->sort = is;
        DxSubst *ns = arena_alloc(arena, sizeof(*ns) * (subst_count + 1u));
        ns[0] = (DxSubst){ .name = n->name, .expr = sk_node };
        if (subst_count) memcpy(ns + 1, substs, sizeof(*ns) * subst_count);
        return dx_skolemize_forall_dyn(arena, n->rhs, var_prefix, ns, subst_count + 1u,
                                       decl_f, seq_p, ng, out_obs, out_cnt, out_cap,
                                       def_arr, def_cnt, def_cap, sk_terms, sk_cnt, sk_cap, err_buf, err_cap);
    }
    if (def_arr && def_cnt && def_cap)
        dx_walk_definedness(arena, n, var_prefix, substs, subst_count, eff_g, def_arr, def_cnt, def_cap);
    if (*out_cnt == *out_cap) {
        uint32_t nc = *out_cap ? (*out_cap * 2u) : 32u;
        DxQuantOblig *no = realloc(*out_obs, sizeof(*no) * nc);
        if (!no) abort();
        *out_obs = no;
        *out_cap = nc;
    }
    char *cond_s = dx_smt_to_arena(arena, n, var_prefix, substs, subst_count, NULL);
    (*out_obs)[(*out_cnt)++] = (DxQuantOblig){
        .guard_smt = eff_g,
        .cond_smt = cond_s,
        .sk_vars = NULL,
        .sk_count = 0
    };
    return 1;
}

int dx_skolemize_forall(Arena *arena, const DxNode *n,
                        const char *var_prefix,
                        const DxSubst *substs, uint32_t subst_count,
                        FILE *decl_f, uint32_t *seq_p,
                        const char *guard_smt,
                        DxQuantOblig *out_obs, uint32_t *out_cnt, uint32_t out_cap,
                        DxDefinedOb **def_arr, uint32_t *def_cnt, uint32_t *def_cap,
                        const char **sk_terms, uint32_t *sk_cnt, uint32_t sk_cap,
                        char *err_buf, size_t err_cap) {
    DxQuantOblig *dyn_o = NULL; uint32_t dyn_oc = 0, dyn_os = 0;
    const char **dyn_sk = NULL; uint32_t dyn_sc = 0, dyn_ss = 0;
    int ok = dx_skolemize_forall_dyn(arena, n, var_prefix, substs, subst_count,
                                     decl_f, seq_p, guard_smt,
                                     &dyn_o, &dyn_oc, &dyn_os,
                                     def_arr, def_cnt, def_cap,
                                     sk_terms ? &dyn_sk : NULL, sk_terms ? &dyn_sc : NULL, sk_terms ? &dyn_ss : NULL,
                                     err_buf, err_cap);
    if (ok) {
        if (dyn_oc > out_cap) {
            snprintf(err_buf, err_cap, "too many Skolemized forall obligations (cap %u)", out_cap);
            ok = 0;
        } else {
            if (dyn_oc) memcpy(out_obs, dyn_o, sizeof(*out_obs) * dyn_oc);
            *out_cnt = dyn_oc;
            if (sk_terms && sk_cnt) {
                uint32_t copy_s = dyn_sc < sk_cap ? dyn_sc : sk_cap;
                if (copy_s) memcpy(sk_terms, dyn_sk, sizeof(*sk_terms) * copy_s);
                *sk_cnt = copy_s;
            }
        }
    }
    free(dyn_o);
    free(dyn_sk);
    return ok;
}

static int dx_emit_forall_inst_rec(Arena *arena, const DxNode *n,
                                   const char *var_prefix,
                                   const DxSubst *substs, uint32_t subst_count,
                                   const char *pc_sym, const char *guard_smt,
                                   const char *const *terms, uint32_t term_count,
                                   FILE *decl_f, char *err_buf, size_t err_cap) {
    if (!n) return 1;
    const char *eff_g = (guard_smt && guard_smt[0]) ? guard_smt : "true";
    if (n->kind == DX_BINOP && n->op == DOP_AND && (dx_has_forall(n->lhs) || dx_has_forall(n->rhs))) {
        return dx_emit_forall_inst_rec(arena, n->lhs, var_prefix, substs, subst_count, pc_sym, eff_g,
                                       terms, term_count, decl_f, err_buf, err_cap) &&
               dx_emit_forall_inst_rec(arena, n->rhs, var_prefix, substs, subst_count, pc_sym, eff_g,
                                       terms, term_count, decl_f, err_buf, err_cap);
    }
    if (n->kind == DX_BINOP && n->op == DOP_OR && (dx_has_forall(n->lhs) || dx_has_forall(n->rhs))) {
        const DxNode *pure_side = !dx_has_forall(n->lhs) ? n->lhs : (!dx_has_forall(n->rhs) ? n->rhs : NULL);
        const DxNode *q_side = !dx_has_forall(n->lhs) ? n->rhs : n->lhs;
        if (!pure_side) return 1;
        char *ps = dx_smt_to_arena(arena, pure_side, var_prefix, substs, subst_count, NULL);
        const char *neg_p = dx_fmt_arena(arena, "(not %s)", ps);
        const char *ng = (!strcmp(eff_g, "true")) ? neg_p : dx_fmt_arena(arena, "(and %s %s)", eff_g, neg_p);
        return dx_emit_forall_inst_rec(arena, q_side, var_prefix, substs, subst_count, pc_sym, ng,
                                       terms, term_count, decl_f, err_buf, err_cap);
    }
    if (n->kind == DX_FORALL) {
        DxSort is = (n->cond && n->cond->sort.kind == DX_SORT_INT)
                        ? (DxSort){ .kind = DX_SORT_INT }
                        : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
        uint32_t lim = term_count;
        if (dx_has_forall(n->rhs) && lim > 12u) lim = 12u;
        for (uint32_t ti = 0; ti < lim; ++ti) {
            if (!terms[ti] || !terms[ti][0]) continue;
            const char *rng = dx_emit_range_pred(arena, n->cond, n->lhs, n->uval != 0, terms[ti], is,
                                                 var_prefix, substs, subst_count);
            const char *ng = (!strcmp(eff_g, "true")) ? rng : dx_fmt_arena(arena, "(and %s %s)", eff_g, rng);
            DxNode *tn = arena_alloc(arena, sizeof(*tn));
            memset(tn, 0, sizeof(*tn));
            tn->kind = DX_VAR;
            tn->name = terms[ti];
            tn->is_raw_smt = 1;
            tn->sort = is;
            DxSubst *ns = arena_alloc(arena, sizeof(*ns) * (subst_count + 1u));
            ns[0] = (DxSubst){ .name = n->name, .expr = tn };
            if (subst_count) memcpy(ns + 1, substs, sizeof(*ns) * subst_count);
            if (!dx_emit_forall_inst_rec(arena, n->rhs, var_prefix, ns, subst_count + 1u, pc_sym, ng,
                                         terms, term_count, decl_f, err_buf, err_cap))
                return 0;
        }
        return 1;
    }
    char *body_s = dx_smt_to_arena(arena, n, var_prefix, substs, subst_count, NULL);
    if (!strcmp(eff_g, "true"))
        fprintf(decl_f, "(assert (=> %s %s))\n", pc_sym, body_s);
    else
        fprintf(decl_f, "(assert (=> (and %s %s) %s))\n", pc_sym, eff_g, body_s);
    return 1;
}

int dx_instantiate_forall_assume(Arena *arena, const DxNode *n,
                                 const char *var_prefix,
                                 const DxSubst *substs, uint32_t subst_count,
                                 const char *pc_sym,
                                 const char *const *terms, uint32_t term_count,
                                 FILE *decl_f,
                                 char *err_buf, size_t err_cap) {
    if (!dx_forall_is_well_placed(n)) {
        snprintf(err_buf, err_cap,
                 "bounded forall(...) must appear at top level or inside '&&'");
        return 0;
    }
    return dx_emit_forall_inst_rec(arena, n, var_prefix, substs, subst_count,
                                   pc_sym && pc_sym[0] ? pc_sym : "true", "true",
                                   terms, term_count, decl_f, err_buf, err_cap);
}

void dx_emit_seq_len(FILE *f, const DxNode *n, const char *var_prefix,
                     const DxSubst *substs, uint32_t subst_count) {
    if (!n) { fputs("(_ bv0 64)", f); return; }
    DxSort u64s = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
    switch (n->kind) {
    case DX_SEQ_EMPTY:
        fputs("(_ bv0 64)", f);
        break;
    case DX_SEQ_CONTENTS:
        if (n->lhs && n->lhs->mir_type && n->lhs->mir_type->kind == MIR_TY_ARRAY)
            fprintf(f, "(_ bv%llu 64)", (unsigned long long)n->lhs->mir_type->array_len);
        else
            fputs("(_ bv0 64)", f);
        break;
    case DX_SEQ_SLICE:
        fputs("(bvsub ", f);
        dx_emit_smt_as(f, n->rhs, u64s, var_prefix, substs, subst_count);
        fputc(' ', f);
        dx_emit_smt_as(f, n->lhs, u64s, var_prefix, substs, subst_count);
        fputc(')', f);
        break;
    case DX_SEQ_CONCAT:
        fputs("(bvadd ", f);
        dx_emit_seq_len(f, n->lhs, var_prefix, substs, subst_count);
        fputc(' ', f);
        dx_emit_seq_len(f, n->rhs, var_prefix, substs, subst_count);
        fputc(')', f);
        break;
    case DX_SEQ_PUSH:
        fputs("(bvadd ", f);
        dx_emit_seq_len(f, n->lhs, var_prefix, substs, subst_count);
        fputs(" (_ bv1 64))", f);
        break;
    default:
        fputs("(_ bv0 64)", f);
        break;
    }
}

void dx_emit_seq_elem_int(FILE *f, const DxNode *n, const char *idx_smt,
                          const char *var_prefix,
                          const DxSubst *substs, uint32_t subst_count) {
    if (!n) { fputs("0", f); return; }
    DxSort ints = { .kind = DX_SORT_INT };
    switch (n->kind) {
    case DX_SEQ_EMPTY:
        fputs("0", f);
        break;
    case DX_SEQ_SLICE: {
        char *lbuf = NULL; size_t lsz = 0;
        FILE *lf = open_memstream(&lbuf, &lsz);
        if (lf) {
            fputs("(+ ", lf);
            dx_emit_smt_as(lf, n->lhs, ints, var_prefix, substs, subst_count);
            fprintf(lf, " %s)", idx_smt);
            fclose(lf);
        }
        dx_emit_seq_elem_int(f, n->cond, lbuf ? lbuf : idx_smt, var_prefix, substs, subst_count);
        free(lbuf);
        break;
    }
    case DX_SEQ_PUSH: {
        uint64_t pl = 0;
        const DxNode *cur = n->lhs;
        int is_lit_chain = 1;
        while (cur) {
            if (cur->kind == DX_SEQ_EMPTY) break;
            if (cur->kind == DX_SEQ_PUSH) { pl++; cur = cur->lhs; continue; }
            is_lit_chain = 0; break;
        }
        char *lbuf = NULL; size_t lsz = 0;
        FILE *lf = open_memstream(&lbuf, &lsz);
        if (lf) {
            if (is_lit_chain) fprintf(lf, "%llu", (unsigned long long)pl);
            else {
                fputs("(bv2nat ", lf);
                dx_emit_seq_len(lf, n->lhs, var_prefix, substs, subst_count);
                fputc(')', lf);
            }
            fclose(lf);
        }
        fprintf(f, "(ite (= %s %s) ", idx_smt, lbuf ? lbuf : "0");
        if (n->rhs && n->rhs->kind == DX_INT) fprintf(f, "%llu", (unsigned long long)n->rhs->uval);
        else dx_emit_smt_as(f, n->rhs, ints, var_prefix, substs, subst_count);
        fputc(' ', f);
        dx_emit_seq_elem_int(f, n->lhs, idx_smt, var_prefix, substs, subst_count);
        fputc(')', f);
        free(lbuf);
        break;
    }
    default:
        dx_emit_seq_elem(f, n, idx_smt, var_prefix, substs, subst_count);
        break;
    }
}

void dx_emit_seq_elem(FILE *f, const DxNode *n, const char *idx_smt,
                      const char *var_prefix,
                      const DxSubst *substs, uint32_t subst_count) {
    if (!n) { fputs("(_ bv0 64)", f); return; }
    DxSort u64s = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
    uint32_t ew = n->sort.width ? n->sort.width : 64u;
    switch (n->kind) {
    case DX_SEQ_EMPTY:
        fprintf(f, "(_ bv0 %u)", ew);
        break;
    case DX_SEQ_CONTENTS: {
        DxNode idx_n = { .kind = DX_VAR, .name = idx_smt, .is_raw_smt = 1, .sort = u64s };
        DxNode ix = { .kind = DX_INDEX, .lhs = n->lhs, .rhs = &idx_n,
                      .sort = { .kind = DX_SORT_BV, .width = ew, .is_signed = n->sort.is_signed } };
        dx_emit_smt_ex(f, &ix, var_prefix, substs, subst_count, 1);
        break;
    }
    case DX_SEQ_SLICE: {
        char *lbuf = NULL; size_t lsz = 0;
        FILE *lf = open_memstream(&lbuf, &lsz);
        if (lf) {
            fputs("(bvadd ", lf);
            dx_emit_smt_as(lf, n->lhs, u64s, var_prefix, substs, subst_count);
            fprintf(lf, " %s)", idx_smt);
            fclose(lf);
        }
        dx_emit_seq_elem(f, n->cond, lbuf ? lbuf : idx_smt, var_prefix, substs, subst_count);
        free(lbuf);
        break;
    }
    case DX_SEQ_CONCAT: {
        char *lbuf = NULL; size_t lsz = 0;
        FILE *lf = open_memstream(&lbuf, &lsz);
        if (lf) { dx_emit_seq_len(lf, n->lhs, var_prefix, substs, subst_count); fclose(lf); }
        char *rbuf = NULL; size_t rsz = 0;
        FILE *rf = open_memstream(&rbuf, &rsz);
        if (rf) { fprintf(rf, "(bvsub %s %s)", idx_smt, lbuf ? lbuf : "(_ bv0 64)"); fclose(rf); }
        fprintf(f, "(ite (bvult %s %s) ", idx_smt, lbuf ? lbuf : "(_ bv0 64)");
        if (n->lhs && n->lhs->kind == DX_SEQ_EMPTY)
            fprintf(f, "(_ bv0 %u)", ew);
        else
            dx_emit_seq_elem(f, n->lhs, idx_smt, var_prefix, substs, subst_count);
        fputc(' ', f);
        if (n->rhs && n->rhs->kind == DX_SEQ_EMPTY)
            fprintf(f, "(_ bv0 %u)", ew);
        else
            dx_emit_seq_elem(f, n->rhs, rbuf ? rbuf : idx_smt, var_prefix, substs, subst_count);
        fputc(')', f);
        free(lbuf);
        free(rbuf);
        break;
    }
    case DX_SEQ_PUSH: {
        char *lbuf = NULL; size_t lsz = 0;
        FILE *lf = open_memstream(&lbuf, &lsz);
        if (lf) { dx_emit_seq_len(lf, n->lhs, var_prefix, substs, subst_count); fclose(lf); }
        DxSort es = { .kind = DX_SORT_BV, .width = ew, .is_signed = n->sort.is_signed };
        fprintf(f, "(ite (= %s %s) ", idx_smt, lbuf ? lbuf : "(_ bv0 64)");
        if (n->rhs && n->rhs->kind == DX_INT)
            fprintf(f, "(_ bv%llu %u)", (unsigned long long)n->rhs->uval, ew);
        else
            dx_emit_smt_as(f, n->rhs, es, var_prefix, substs, subst_count);
        fputc(' ', f);
        if (n->lhs && n->lhs->kind == DX_SEQ_EMPTY)
            fprintf(f, "(_ bv0 %u)", ew);
        else
            dx_emit_seq_elem(f, n->lhs, idx_smt, var_prefix, substs, subst_count);
        fputc(')', f);
        free(lbuf);
        break;
    }
    default:
        fprintf(f, "(_ bv0 %u)", ew);
        break;
    }
}

static int dx_emit_exists_assume_prop(Arena *arena, const DxNode *n,
                                      const char *var_prefix,
                                      const DxSubst *substs, uint32_t subst_count,
                                      FILE *decl_f, uint32_t *seq_p,
                                      const char **ex_terms, uint32_t *ex_cnt, uint32_t ex_cap,
                                      char **out_prop, char *err_buf, size_t err_cap) {
    if (!n) { *out_prop = "true"; return 1; }
    if (n->kind == DX_BINOP && (n->op == DOP_AND || n->op == DOP_OR)) {
        char *l = NULL, *r = NULL;
        if (!dx_emit_exists_assume_prop(arena, n->lhs, var_prefix, substs, subst_count,
                                        decl_f, seq_p, ex_terms, ex_cnt, ex_cap, &l, err_buf, err_cap) ||
            !dx_emit_exists_assume_prop(arena, n->rhs, var_prefix, substs, subst_count,
                                        decl_f, seq_p, ex_terms, ex_cnt, ex_cap, &r, err_buf, err_cap))
            return 0;
        *out_prop = dx_fmt_arena(arena, "(%s %s %s)", n->op == DOP_AND ? "and" : "or", l, r);
        return 1;
    }
    if (n->kind == DX_EXISTS) {
        DxSort is = (n->cond && n->cond->sort.kind == DX_SORT_INT)
                        ? (DxSort){ .kind = DX_SORT_INT }
                        : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
        char *ex = dx_fmt_arena(arena, "_ex%u", (*seq_p)++);
        fprintf(decl_f, "(declare-const %s ", ex);
        dx_emit_sort(decl_f, is);
        fputs(")\n", decl_f);
        if (ex_terms && ex_cnt && *ex_cnt < ex_cap) ex_terms[(*ex_cnt)++] = ex;
        const char *rng = dx_emit_range_pred(arena, n->cond, n->lhs, n->uval != 0, ex, is,
                                             var_prefix, substs, subst_count);
        DxNode *ex_nd = arena_alloc(arena, sizeof(*ex_nd)); memset(ex_nd, 0, sizeof(*ex_nd));
        ex_nd->kind = DX_VAR; ex_nd->name = ex; ex_nd->is_raw_smt = 1; ex_nd->sort = is;
        DxSubst *ns = arena_alloc(arena, sizeof(*ns) * (subst_count + 1u));
        ns[0] = (DxSubst){ .name = n->name, .expr = ex_nd };
        if (subst_count) memcpy(ns + 1, substs, sizeof(*ns) * subst_count);
        char *bp = NULL;
        if (!dx_emit_exists_assume_prop(arena, n->rhs, var_prefix, ns, subst_count + 1u,
                                        decl_f, seq_p, ex_terms, ex_cnt, ex_cap, &bp, err_buf, err_cap))
            return 0;
        *out_prop = dx_fmt_arena(arena, "(and %s %s)", rng, bp);
        return 1;
    }
    if (dx_has_exists(n) || dx_has_forall(n)) {
        snprintf(err_buf, err_cap, "exists(...) in assumption must appear at top level or inside '&&'/'||'");
        return 0;
    }
    *out_prop = dx_smt_to_arena(arena, n, var_prefix, substs, subst_count, NULL);
    return 1;
}

int dx_skolemize_exists_assume(Arena *arena, const DxNode *n,
                               const char *var_prefix,
                               const DxSubst *substs, uint32_t subst_count,
                               const char *pc_sym,
                               FILE *decl_f, uint32_t *seq_p,
                               const char **ex_terms, uint32_t *ex_cnt, uint32_t ex_cap,
                               char *err_buf, size_t err_cap) {
    if (!n) return 1;
    const char *eff_pc = (pc_sym && pc_sym[0]) ? pc_sym : "true";
    char *prop = NULL;
    if (!dx_emit_exists_assume_prop(arena, n, var_prefix, substs, subst_count,
                                    decl_f, seq_p, ex_terms, ex_cnt, ex_cap,
                                    &prop, err_buf, err_cap))
        return 0;
    fprintf(decl_f, "(assert (=> %s %s))\n", eff_pc, prop);
    return 1;
}

static int dx_emit_exists_goal_rec(Arena *arena, const DxNode *n,
                                   const char *var_prefix,
                                   const DxSubst *substs, uint32_t subst_count,
                                   const char *const *terms, uint32_t term_count,
                                   char **out_cond_smt,
                                   char *err_buf, size_t err_cap) {
    if (!n) { *out_cond_smt = "true"; return 1; }
    if (!dx_exists_is_well_placed(n)) {
        snprintf(err_buf, err_cap,
                 "bounded exists(...) goal must appear at top level or inside '&&'/'||' (use Lean otherwise)");
        return 0;
    }
    if (n->kind == DX_BINOP && (n->op == DOP_AND || n->op == DOP_OR) &&
        (dx_has_exists(n->lhs) || dx_has_exists(n->rhs))) {
        char *l = NULL, *r = NULL;
        if (!dx_emit_exists_goal_rec(arena, n->lhs, var_prefix, substs, subst_count, terms, term_count, &l, err_buf, err_cap) ||
            !dx_emit_exists_goal_rec(arena, n->rhs, var_prefix, substs, subst_count, terms, term_count, &r, err_buf, err_cap))
            return 0;
        *out_cond_smt = dx_fmt_arena(arena, "(%s %s %s)", n->op == DOP_AND ? "and" : "or", l, r);
        return 1;
    }
    if (n->kind == DX_EXISTS) {
        DxSort is = (n->cond && n->cond->sort.kind == DX_SORT_INT)
                        ? (DxSort){ .kind = DX_SORT_INT }
                        : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
        /* Seed candidate witnesses with range endpoints plus caller-supplied terms. */
        const char *cands[72]; uint32_t ccnt = 0;
        char *lo_s = dx_smt_to_arena(arena, n->cond, var_prefix, substs, subst_count, &is);
        char *hi_s = dx_smt_to_arena(arena, n->lhs, var_prefix, substs, subst_count, &is);
        cands[ccnt++] = lo_s;
        if (is.kind == DX_SORT_BV) {
            cands[ccnt++] = dx_fmt_arena(arena, n->uval ? "%s" : "(bvsub %s (_ bv1 64))", hi_s);
            cands[ccnt++] = dx_fmt_arena(arena, "(bvadd %s (_ bv1 64))", lo_s);
            cands[ccnt++] = "(_ bv0 64)";
            cands[ccnt++] = "(_ bv1 64)";
        } else {
            cands[ccnt++] = "0";
            cands[ccnt++] = "1";
        }
        for (uint32_t ti = 0; ti < term_count && ccnt < 64u; ++ti) {
            if (!terms[ti] || !terms[ti][0]) continue;
            int dup = 0;
            for (uint32_t k = 0; k < ccnt; ++k) if (!strcmp(cands[k], terms[ti])) { dup = 1; break; }
            if (!dup) cands[ccnt++] = terms[ti];
        }
        char *disj = NULL;
        for (uint32_t ci = 0; ci < ccnt; ++ci) {
            const char *rng = dx_emit_range_pred(arena, n->cond, n->lhs, n->uval != 0, cands[ci], is,
                                                 var_prefix, substs, subst_count);
            DxNode *tn = arena_alloc(arena, sizeof(*tn)); memset(tn, 0, sizeof(*tn));
            tn->kind = DX_VAR; tn->name = cands[ci]; tn->is_raw_smt = 1; tn->sort = is;
            DxSubst *ns = arena_alloc(arena, sizeof(*ns) * (subst_count + 1u));
            ns[0] = (DxSubst){ .name = n->name, .expr = tn };
            if (subst_count) memcpy(ns + 1, substs, sizeof(*ns) * subst_count);
            char *b = NULL;
            if (!dx_emit_exists_goal_rec(arena, n->rhs, var_prefix, ns, subst_count + 1u, terms, term_count, &b, err_buf, err_cap))
                return 0;
            char *term_ok = dx_fmt_arena(arena, "(and %s %s)", rng, b);
            disj = disj ? dx_fmt_arena(arena, "(or %s %s)", disj, term_ok) : term_ok;
        }
        *out_cond_smt = disj ? disj : "false";
        return 1;
    }
    *out_cond_smt = dx_smt_to_arena(arena, n, var_prefix, substs, subst_count, NULL);
    return 1;
}

int dx_emit_exists_witness_or(Arena *arena, const DxNode *n,
                              const char *var_prefix,
                              const DxSubst *substs, uint32_t subst_count,
                              const char *const *terms, uint32_t term_count,
                              char **out_cond_smt,
                              char *err_buf, size_t err_cap) {
    return dx_emit_exists_goal_rec(arena, n, var_prefix, substs, subst_count,
                                   terms, term_count, out_cond_smt, err_buf, err_cap);
}
