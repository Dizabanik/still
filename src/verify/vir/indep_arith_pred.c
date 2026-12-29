#include "vir_internal.h"

/* =========================================================================
 * Independent Expected-Obligation Extractor (intentionally separate from
 * vir_lower_func so dropped/altered rules inside lowering are caught).
 * ========================================================================= */
const char *indep_arith_pred(Arena *arena, VirArithMode mode,
                                    MirSubOp sub, uint32_t w, int sgn,
                                    const char *ls, const char *rs,
                                    uint32_t src_w, int src_sgn,
                                    VirObKind kind) {
    if (mode == VIR_ARITH_MATH_INT) {
        const char *slo = vir_smt_signed_min(arena, w);
        const char *shi = vir_smt_signed_max(arena, w);
        const char *uhi = vir_smt_unsigned_max(arena, w);
        if (kind == VIR_OB_DIV0) return vir_fmt(arena, "(distinct %s 0)", rs);
        if (kind == VIR_OB_UNDERFLOW) return vir_fmt(arena, "(>= (- %s %s) 0)", ls, rs);
        if (kind == VIR_OB_OVERFLOW) {
            const char *aop = (sub == MIR_BIN_ADD) ? "+" : (sub == MIR_BIN_SUB) ? "-" : "*";
            const char *ex = vir_fmt(arena, "(%s %s %s)", aop, ls, rs);
            return sgn
                ? vir_fmt(arena, "(and (<= %s %s) (<= %s %s))", slo, ex, ex, shi)
                : vir_fmt(arena, "(<= %s %s)", ex, uhi);
        }
        if (kind == VIR_OB_CAST_RANGE) {
            (void)src_w; (void)src_sgn;
            return sgn
                ? vir_fmt(arena, "(and (<= %s %s) (<= %s %s))", slo, ls, ls, shi)
                : vir_fmt(arena, "(and (<= 0 %s) (<= %s %s))", ls, ls, uhi);
        }
        return NULL;
    }
    if (kind == VIR_OB_DIV0) return vir_fmt(arena, "(distinct %s (_ bv0 %u))", rs, w);
    if (kind == VIR_OB_INT_MIN_DIV) {
        return vir_fmt(arena, "(not (and (= %s %s) (= %s %s)))",
                       ls, vir_bv_min_signed_str(arena, w),
                       rs, vir_bv_all_ones_str(arena, w));
    }
    if (kind == VIR_OB_SHIFT_OOB) return vir_fmt(arena, "(bvult %s (_ bv%u %u))", rs, w, w);
    if (kind == VIR_OB_UNDERFLOW) return vir_fmt(arena, "(bvuge %s %s)", ls, rs);
    if (kind == VIR_OB_OVERFLOW) {
        if (sub == MIR_BIN_ADD)
            return sgn
                ? vir_fmt(arena, "(and (=> (and (bvslt %s (_ bv0 %u)) (bvslt %s (_ bv0 %u))) (bvslt (bvadd %s %s) (_ bv0 %u))) (=> (and (bvsge %s (_ bv0 %u)) (bvsge %s (_ bv0 %u))) (bvsge (bvadd %s %s) (_ bv0 %u))))",
                          ls, w, rs, w, ls, rs, w, ls, w, rs, w, ls, rs, w)
                : vir_fmt(arena, "(bvuge (bvadd %s %s) %s)", ls, rs, ls);
        if (sub == MIR_BIN_SUB && sgn)
            return vir_fmt(arena, "(and (=> (and (bvslt %s (_ bv0 %u)) (bvsge %s (_ bv0 %u))) (bvslt (bvsub %s %s) (_ bv0 %u))) (=> (and (bvsge %s (_ bv0 %u)) (bvslt %s (_ bv0 %u))) (bvsge (bvsub %s %s) (_ bv0 %u))))",
                           ls, w, rs, w, ls, rs, w, ls, w, rs, w, ls, rs, w);
        if (sub == MIR_BIN_MUL) {
            if (sgn)
                return vir_fmt(arena, "(= (bvmul ((_ sign_extend %u) %s) ((_ sign_extend %u) %s)) ((_ sign_extend %u) (bvmul %s %s)))",
                               w, ls, w, rs, w, ls, rs);
            return vir_fmt(arena, "(= ((_ extract %u %u) (bvmul ((_ zero_extend %u) %s) ((_ zero_extend %u) %s))) (_ bv0 %u))",
                           2u * w - 1u, w, w, ls, w, rs, w);
        }
    }
    if (kind == VIR_OB_CAST_RANGE) {
        const char *ce = (w == src_w) ? ls
                       : (w > src_w) ? vir_fmt(arena, "((_ %s_extend %u) %s)", src_sgn ? "sign" : "zero", w - src_w, ls)
                                     : vir_fmt(arena, "((_ extract %u 0) %s)", w - 1, ls);
        uint32_t ww = (w > src_w ? w : src_w) + 1;
        const char *lw = vir_fmt(arena, "((_ %s_extend %u) %s)", src_sgn ? "sign" : "zero", ww - src_w, ls);
        const char *rw = vir_fmt(arena, "((_ %s_extend %u) %s)", sgn ? "sign" : "zero", ww - w, ce);
        return vir_fmt(arena, "(= %s %s)", lw, rw);
    }
    return NULL;
}

