#include "mir_verify_internal.h"
#include <ctype.h>

typedef struct {
    int known;
    int is_unsigned;
    unsigned __int128 lo; /* raw signed bit-pattern cast to __int128 when !is_unsigned */
    unsigned __int128 hi;
} SimdRange;

static inline __int128 sr_min_i128(void) { return -(((__int128)1) << 126) - (((__int128)1) << 126); }
static inline __int128 sr_max_i128(void) { return (((__int128)1) << 126) - 1 + (((__int128)1) << 126); }
static inline unsigned __int128 sr_max_u128(void) { return ~(unsigned __int128)0; }

static inline SimdRange sr_from_s(__int128 lo, __int128 hi) {
    return (SimdRange){ 1, 0, (unsigned __int128)lo, (unsigned __int128)hi };
}
static inline SimdRange sr_from_u(unsigned __int128 lo, unsigned __int128 hi) {
    return (SimdRange){ 1, 1, lo, hi };
}
static inline int sr_ge_zero(SimdRange r) {
    return r.is_unsigned || (__int128)r.lo >= 0;
}
static inline int sr_gt_zero(SimdRange r) {
    return r.is_unsigned ? (r.lo > 0) : ((__int128)r.lo > 0);
}
static inline int sr_is_zero(SimdRange r) {
    return r.known && r.lo == 0 && r.hi == 0;
}
static inline int sr_is_const(SimdRange r) {
    return r.known && r.lo == r.hi;
}
static inline int sr_hi_le_u128(SimdRange r, unsigned __int128 lim) {
    if (r.is_unsigned) return r.hi <= lim;
    return (__int128)r.hi < 0 || (unsigned __int128)(__int128)r.hi <= lim;
}
static inline int sr_hi_lt_u128(SimdRange r, unsigned __int128 lim) {
    if (r.is_unsigned) return r.hi < lim;
    return (__int128)r.hi < 0 || (unsigned __int128)(__int128)r.hi < lim;
}
static inline int sr_lo_ge_s128(SimdRange r, __int128 lim) {
    if (!r.is_unsigned) return (__int128)r.lo >= lim;
    return lim <= 0 || r.lo >= (unsigned __int128)lim;
}
static inline int sr_hi_le_s128(SimdRange r, __int128 lim) {
    if (!r.is_unsigned) return (__int128)r.hi <= lim;
    return lim >= 0 && r.hi <= (unsigned __int128)lim;
}

typedef struct {
    const char *slice_a;
    const char *slice_b;
    __int128 mul_a; /* a.len == mul_a * b.len */
    uint64_t mod_b; /* b.len % mod_b == 0 */
    uint64_t min_len_a;
} SliceReqFact;

typedef struct {
    uint32_t local_id;
    int is_len_of;          /* local holds slice_local.len */
    uint32_t slice_local;
    uint32_t scale;         /* local == scale * base_local */
    uint32_t base_local;
    uint64_t step_mod;      /* loop induction var: local % step_mod == 0 */
    uint32_t lt_len_local;  /* local < slice_len_local holds in current block */
    int has_lt_bound;
} AffineInfo;

static int int_type_bounds(const MirType *t, SimdRange *out, int *bits, int *is_signed) {
    if (!t) return 0;
    switch (t->kind) {
    case MIR_TY_U8:   *out = sr_from_u(0, 255); *bits = 8; *is_signed = 0; return 1;
    case MIR_TY_I8:   *out = sr_from_s(-128, 127); *bits = 8; *is_signed = 1; return 1;
    case MIR_TY_U16:  *out = sr_from_u(0, 65535); *bits = 16; *is_signed = 0; return 1;
    case MIR_TY_I16:  *out = sr_from_s(-32768, 32767); *bits = 16; *is_signed = 1; return 1;
    case MIR_TY_U32:  *out = sr_from_u(0, 4294967295ULL); *bits = 32; *is_signed = 0; return 1;
    case MIR_TY_I32:  *out = sr_from_s(-2147483648LL, 2147483647LL); *bits = 32; *is_signed = 1; return 1;
    case MIR_TY_U64:  *out = sr_from_u(0, 0xFFFFFFFFFFFFFFFFULL); *bits = 64; *is_signed = 0; return 1;
    case MIR_TY_I64:  *out = sr_from_s((__int128)INT64_MIN, (__int128)INT64_MAX); *bits = 64; *is_signed = 1; return 1;
    case MIR_TY_U128: *out = sr_from_u(0, sr_max_u128()); *bits = 128; *is_signed = 0; return 1;
    case MIR_TY_I128: *out = sr_from_s(sr_min_i128(), sr_max_i128()); *bits = 128; *is_signed = 1; return 1;
    case MIR_TY_BOOL: *out = sr_from_u(0, 1); *bits = 1; *is_signed = 0; return 1;
    default:
        return 0;
    }
}

static int sr_fits_range(SimdRange sr, SimdRange target) {
    if (!sr.known || !target.known) return 0;
    if (target.is_unsigned)
        return sr_ge_zero(sr) && sr_hi_le_u128(sr, target.hi);
    return sr_lo_ge_s128(sr, (__int128)target.lo) && sr_hi_le_s128(sr, (__int128)target.hi);
}

static SimdRange sr_clamp_to(SimdRange sr, SimdRange target) {
    if (!target.known) return (SimdRange){ 0, 0, 0, 0 };
    if (!sr.known) return target;
    if (target.is_unsigned) {
        unsigned __int128 lo = sr_ge_zero(sr) ? sr.lo : 0;
        if (lo > target.hi) lo = target.hi;
        unsigned __int128 hi = sr_ge_zero(sr)
            ? (sr.is_unsigned ? sr.hi : ((__int128)sr.hi < 0 ? 0 : (unsigned __int128)(__int128)sr.hi))
            : target.hi;
        if (hi > target.hi) hi = target.hi;
        if (lo > hi) return target;
        return sr_from_u(lo, hi);
    }
    __int128 tlo = (__int128)target.lo, thi = (__int128)target.hi;
    __int128 lo = sr.is_unsigned ? (sr.lo > (unsigned __int128)thi ? thi : (__int128)sr.lo) : (__int128)sr.lo;
    __int128 hi = sr.is_unsigned ? (sr.hi > (unsigned __int128)thi ? thi : (__int128)sr.hi) : (__int128)sr.hi;
    if (lo < tlo) lo = tlo;
    if (lo > thi) lo = thi;
    if (hi < tlo) hi = tlo;
    if (hi > thi) hi = thi;
    if (lo > hi) return target;
    return sr_from_s(lo, hi);
}

static SimdRange type_full_range(const MirType *t) {
    SimdRange r = { 0, 0, 0, 0 };
    if (!t) return r;
    const MirType *et = (t->kind == MIR_TY_SIMD) ? t->inner : t;
    int bits = 0, sgn = 0;
    if (!int_type_bounds(et, &r, &bits, &sgn)) return (SimdRange){ 0, 0, 0, 0 };
    return r;
}

static int parse_req_ident(const char **p, char *buf, size_t cap) {
    while (**p && isspace((unsigned char)**p)) (*p)++;
    if (!isalpha((unsigned char)**p) && **p != '_') return 0;
    size_t n = 0;
    while (**p && (isalnum((unsigned char)**p) || **p == '_' || **p == '.')) {
        if (n + 1 < cap) buf[n++] = **p;
        (*p)++;
    }
    buf[n] = '\0';
    return n > 0;
}

static int parse_req_uint(const char **p, uint64_t *out) {
    while (**p && isspace((unsigned char)**p)) (*p)++;
    if (!isdigit((unsigned char)**p)) return 0;
    uint64_t v = 0;
    while (isdigit((unsigned char)**p)) {
        v = v * 10u + (uint64_t)(**p - '0');
        (*p)++;
    }
    *out = v;
    return 1;
}

static int ends_with_len(const char *s, char *base, size_t cap) {
    size_t l = strlen(s);
    if (l <= 4 || strcmp(s + l - 4, ".len") != 0) return 0;
    size_t bl = l - 4;
    if (bl + 1 > cap) return 0;
    memcpy(base, s, bl);
    base[bl] = '\0';
    return 1;
}

static void parse_requires_slice_facts(const char *req, SliceReqFact *facts, uint32_t *fc, uint32_t cap,
                                       const MirFunc *fn, uint64_t *param_min, uint64_t *param_max,
                                       uint64_t *param_mod, uint32_t *param_lt_len) {
    if (!req || !*req) return;
    const char *p = req;
    while (*p && *fc < cap) {
        while (*p && (isspace((unsigned char)*p) || *p == '&' || *p == '(' || *p == ')')) p++;
        if (!*p) break;
        const char *seg_end = strstr(p, "&&");
        if (!seg_end) seg_end = p + strlen(p);
        const char *q = p;
        char lhs[128] = "", rhs[128] = "", bl[128] = "", br[128] = "";
        if (parse_req_ident(&q, lhs, sizeof(lhs))) {
            while (q < seg_end && isspace((unsigned char)*q)) q++;
            if (q + 2 <= seg_end && !strncmp(q, "==", 2)) {
                q += 2;
                const char *q2 = q;
                uint64_t mul = 0;
                if (parse_req_uint(&q2, &mul)) {
                    while (q2 < seg_end && isspace((unsigned char)*q2)) q2++;
                    if (q2 < seg_end && *q2 == '*') {
                        q2++;
                        if (parse_req_ident(&q2, rhs, sizeof(rhs)) &&
                            ends_with_len(lhs, bl, sizeof(bl)) &&
                            ends_with_len(rhs, br, sizeof(br))) {
                            facts[(*fc)++] = (SliceReqFact){
                                .slice_a = strdup(bl), .slice_b = strdup(br), .mul_a = (__int128)mul
                            };
                        }
                    }
                }
            } else if (q < seg_end && *q == '%') {
                q++;
                uint64_t mv = 0;
                if (parse_req_uint(&q, &mv) && mv > 0) {
                    while (q < seg_end && isspace((unsigned char)*q)) q++;
                    if (q + 2 <= seg_end && !strncmp(q, "==", 2)) {
                        q += 2;
                        uint64_t rv = 1;
                        if (parse_req_uint(&q, &rv) && rv == 0) {
                            if (ends_with_len(lhs, bl, sizeof(bl))) {
                                facts[(*fc)++] = (SliceReqFact){
                                    .slice_b = strdup(bl), .mod_b = mv
                                };
                            } else {
                                for (uint32_t pi = 0; pi < fn->param_count; ++pi)
                                    if (!strcmp(fn->params[pi].name, lhs)) param_mod[pi] = mv;
                            }
                        }
                    }
                }
            } else if (q + 2 <= seg_end && !strncmp(q, ">=", 2)) {
                q += 2;
                uint64_t mv = 0;
                if (parse_req_uint(&q, &mv)) {
                    if (ends_with_len(lhs, bl, sizeof(bl))) {
                        facts[(*fc)++] = (SliceReqFact){
                            .slice_a = strdup(bl), .min_len_a = mv
                        };
                    } else {
                        for (uint32_t pi = 0; pi < fn->param_count; ++pi)
                            if (!strcmp(fn->params[pi].name, lhs)) param_min[pi] = mv;
                    }
                }
            } else if (q + 2 <= seg_end && !strncmp(q, "<=", 2)) {
                q += 2;
                uint64_t mv = 0;
                if (parse_req_uint(&q, &mv)) {
                    for (uint32_t pi = 0; pi < fn->param_count; ++pi)
                        if (!strcmp(fn->params[pi].name, lhs)) param_max[pi] = mv;
                }
            } else if (q < seg_end && *q == '<') {
                q++;
                const char *q2 = q;
                uint64_t mv = 0;
                if (parse_req_uint(&q2, &mv) && mv > 0) {
                    for (uint32_t pi = 0; pi < fn->param_count; ++pi)
                        if (!strcmp(fn->params[pi].name, lhs)) param_max[pi] = mv - 1u;
                } else if (parse_req_ident(&q, rhs, sizeof(rhs)) && ends_with_len(rhs, br, sizeof(br))) {
                    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                        if (!strcmp(fn->params[pi].name, lhs)) {
                            for (uint32_t pj = 0; pj < fn->param_count; ++pj)
                                if (!strcmp(fn->params[pj].name, br))
                                    param_lt_len[pi] = pj + 1u;
                        }
                    }
                }
            }
        }
        p = (*seg_end) ? (seg_end + 2) : seg_end;
    }
}

static void free_slice_facts(SliceReqFact *facts, uint32_t fc) {
    for (uint32_t i = 0; i < fc; ++i) {
        free((void *)facts[i].slice_a);
        free((void *)facts[i].slice_b);
    }
}

static uint64_t slice_min_len_from_facts(const MirFunc *fn, uint32_t local_id,
                                         const SliceReqFact *facts, uint32_t fc) {
    if (local_id >= fn->local_count) return 0;
    const MirType *t = fn->locals[local_id].type;
    if (t && t->kind == MIR_TY_VIEW_REF && t->inner) t = t->inner;
    if (t && t->kind == MIR_TY_ARRAY) return t->array_len;
    if (t && t->kind == MIR_TY_SIMD) return t->array_len;
    const char *nm = fn->locals[local_id].name;
    if (!nm) return 0;
    uint64_t best = 0;
    for (uint32_t i = 0; i < fc; ++i) {
        if (facts[i].slice_a && !strcmp(facts[i].slice_a, nm) && facts[i].min_len_a > best)
            best = facts[i].min_len_a;
    }
    return best;
}

static uint64_t slice_mod_from_facts(const MirFunc *fn, uint32_t local_id,
                                     const SliceReqFact *facts, uint32_t fc) {
    if (local_id >= fn->local_count || !fn->locals[local_id].name) return 0;
    const char *nm = fn->locals[local_id].name;
    for (uint32_t i = 0; i < fc; ++i) {
        if (facts[i].slice_b && !strcmp(facts[i].slice_b, nm) && facts[i].mod_b > 0)
            return facts[i].mod_b;
    }
    return 0;
}

static int prove_slice_access(const MirFunc *fn, uint32_t slice_local, uint32_t off_local,
                              uint64_t needed, const SimdRange *ranges, const AffineInfo *aff,
                              const SliceReqFact *facts, uint32_t fc,
                              const uint64_t *param_mod, const uint32_t *param_lt_len) {
    if (slice_local >= fn->local_count || needed == 0) return 0;
    /* Static constant offset + known array/literal/min length */
    uint64_t min_len = slice_min_len_from_facts(fn, slice_local, facts, fc);
    if (off_local < fn->local_count && ranges[off_local].known && sr_ge_zero(ranges[off_local])) {
        if (min_len > 0 && sr_hi_le_u128(ranges[off_local], min_len) &&
            (unsigned __int128)needed <= min_len &&
            sr_hi_le_u128(ranges[off_local], min_len - (unsigned __int128)needed))
            return 1;
        /* Check `@requires(a.len == mul * b.len && b.len >= ...)` */
        const char *sn = fn->locals[slice_local].name;
        for (uint32_t i = 0; sn && i < fc; ++i) {
            if (facts[i].slice_a && !strcmp(facts[i].slice_a, sn) && facts[i].mul_a > 0 && facts[i].slice_b) {
                for (uint32_t pj = 0; pj < fn->param_count; ++pj) {
                    if (!strcmp(fn->params[pj].name, facts[i].slice_b)) {
                        uint64_t blen = slice_min_len_from_facts(fn, fn->params[pj].local_id, facts, fc);
                        unsigned __int128 prod = 0;
                        if (blen > 0 &&
                            !__builtin_mul_overflow((unsigned __int128)facts[i].mul_a, (unsigned __int128)blen, &prod) &&
                            (unsigned __int128)needed <= prod &&
                            sr_hi_le_u128(ranges[off_local], prod - (unsigned __int128)needed))
                            return 1;
                    }
                }
            }
        }
    }
    if (off_local >= fn->local_count) return 0;

    /* Exact loop-aligned proof (handles `grayscale`: i < gray.len, i % 16 == 0, gray.len % 16 == 0, rgb.len == 3 * gray.len)! */
    uint32_t base_idx = off_local;
    uint32_t scale = 1u;
    if (aff[off_local].scale > 0 && aff[off_local].base_local < fn->local_count) {
        scale = aff[off_local].scale;
        base_idx = aff[off_local].base_local;
    }
    uint64_t mod_i = aff[base_idx].step_mod;
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        if (fn->params[pi].local_id == base_idx && param_mod[pi] > 0) mod_i = param_mod[pi];
    }
    uint32_t bound_slice = MIR_NO_LOCAL;
    if (aff[base_idx].has_lt_bound) bound_slice = aff[base_idx].lt_len_local;
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        if (fn->params[pi].local_id == base_idx && param_lt_len[pi] > 0)
            bound_slice = fn->params[param_lt_len[pi] - 1u].local_id;
    }
    if (bound_slice != MIR_NO_LOCAL && scale == 1u && bound_slice == slice_local) {
        uint64_t mod_len = slice_mod_from_facts(fn, slice_local, facts, fc);
        if (needed == 1u) return 1;
        if (mod_i > 0 && mod_len > 0 && (mod_i % needed) == 0 && (mod_len % needed) == 0)
            return 1;
    }
    if (bound_slice != MIR_NO_LOCAL && fn->locals[slice_local].name && fn->locals[bound_slice].name) {
        const char *sa = fn->locals[slice_local].name;
        const char *sb = fn->locals[bound_slice].name;
        for (uint32_t i = 0; i < fc; ++i) {
            if (facts[i].slice_a && facts[i].slice_b && facts[i].mul_a > 0 &&
                !strcmp(facts[i].slice_a, sa) && !strcmp(facts[i].slice_b, sb) &&
                (__int128)scale == facts[i].mul_a) {
                uint64_t per_b = (needed + scale - 1u) / scale;
                uint64_t mod_len = slice_mod_from_facts(fn, bound_slice, facts, fc);
                if (mod_i > 0 && mod_len > 0 && (mod_i % per_b) == 0 && (mod_len % per_b) == 0)
                    return 1;
            }
        }
    }
    return 0;
}

static const MirInst *slice_operand_def(const MirBlock *block, uint32_t before, uint32_t local) {
    while (before) {
        const MirInst *inst = &block->insts[--before];
        if (inst->op == MIR_OP_CALL || inst->op == MIR_OP_CALL_INDIRECT || inst->op == MIR_OP_BOX_LAMBDA_CALL ||
            (inst->has_dst_path && inst->dst_path.root_local == local))
            return NULL;
        if (inst->dst_local == local) return inst;
    }
    return NULL;
}

static int exact_slice_window(const MirFunc *fn, const MirBlock *block, uint32_t before,
                              const MirPath *base, const MirPath *offset, uint64_t lanes) {
    if (base->proj_count || offset->proj_count || base->root_local >= fn->local_count ||
        offset->root_local >= fn->local_count || !fn->locals[base->root_local].is_temp ||
        !fn->locals[offset->root_local].is_temp) return 0;
    const MirInst *zero = slice_operand_def(block, before, offset->root_local);
    const MirInst *slice = slice_operand_def(block, before, base->root_local);
    return zero && zero->op == MIR_OP_CONST_INT && zero->int_imm == 0 &&
           slice && slice->op == MIR_OP_SLICE_SUB && slice->cast_type &&
           slice->cast_type->array_len == lanes;
}

static int target_feature_satisfies(const char *fn_feat, const char *needed) {
    if (!fn_feat || !fn_feat[0]) return 0;
    if (!strcmp(needed, "neon")) return strstr(fn_feat, "neon") != NULL;
    if (!strcmp(needed, "avx512f")) return strstr(fn_feat, "avx512") != NULL;
    if (!strcmp(needed, "avx2")) return strstr(fn_feat, "avx2") != NULL || strstr(fn_feat, "avx512") != NULL;
    if (!strcmp(needed, "sse4.2")) return strstr(fn_feat, "sse4.2") != NULL || strstr(fn_feat, "avx2") != NULL || strstr(fn_feat, "avx512") != NULL;
    return 0;
}

static int check_binop_range(MirSubOp sub, SimdRange a, SimdRange b, const MirType *elem_ty, SimdRange *out) {
    SimdRange tlim = { 0, 0, 0, 0 };
    int bits = 0, sgn = 0;
    if (!int_type_bounds(elem_ty, &tlim, &bits, &sgn)) {
        *out = (SimdRange){ 0, 0, 0, 0 };
        return 0;
    }
    if (!a.known) a = tlim;
    if (!b.known) b = tlim;
    a = sr_clamp_to(a, tlim);
    b = sr_clamp_to(b, tlim);
    SimdRange res = tlim;
    int ok = 0;
    if (!sgn) {
        unsigned __int128 alo = a.lo, ahi = a.hi, blo = b.lo, bhi = b.hi, thi = tlim.hi;
        switch (sub) {
        case MIR_BIN_ADD: {
            unsigned __int128 rlo = 0, rhi = 0;
            if (!__builtin_add_overflow(alo, blo, &rlo) && !__builtin_add_overflow(ahi, bhi, &rhi) &&
                rhi <= thi) {
                res = sr_from_u(rlo, rhi);
                ok = 1;
            }
            break;
        }
        case MIR_BIN_SUB:
            if (alo >= bhi) {
                res = sr_from_u(alo - bhi, ahi - blo);
                ok = 1;
            }
            break;
        case MIR_BIN_MUL: {
            unsigned __int128 rlo = 0, rhi = 0;
            if (!__builtin_mul_overflow(alo, blo, &rlo) && !__builtin_mul_overflow(ahi, bhi, &rhi) &&
                rhi <= thi) {
                res = sr_from_u(rlo, rhi);
                ok = 1;
            }
            break;
        }
        case MIR_BIN_SHL:
            if (bhi < (unsigned __int128)bits) {
                unsigned __int128 rlo = alo << (unsigned)blo;
                unsigned __int128 rhi = (bhi == 0) ? ahi : thi;
                if (bhi > 0 && bits < 128 && ahi <= (thi >> (unsigned)bhi))
                    rhi = ahi << (unsigned)bhi;
                else if (bhi > 0 && bits == 128 && ahi <= (sr_max_u128() >> (unsigned)bhi))
                    rhi = ahi << (unsigned)bhi;
                res = sr_from_u(rlo > thi ? thi : rlo, rhi > thi ? thi : rhi);
                ok = 1;
            }
            break;
        case MIR_BIN_SHR:
            if (bhi < (unsigned __int128)bits) {
                res = sr_from_u(alo >> (unsigned)bhi, ahi >> (unsigned)blo);
                ok = 1;
            }
            break;
        case MIR_BIN_AND:
            res = sr_from_u(0, ahi < bhi ? ahi : bhi);
            ok = 1;
            break;
        case MIR_BIN_OR:
        case MIR_BIN_XOR: {
            unsigned __int128 m = (ahi > bhi) ? ahi : bhi;
            unsigned __int128 mask = 0;
            while (mask < m && mask < thi) mask = (mask << 1) | 1u;
            res = sr_from_u(0, mask > thi ? thi : mask);
            ok = 1;
            break;
        }
        case MIR_BIN_DIV:
            if (blo > 0) { res = tlim; ok = 1; }
            break;
        case MIR_BIN_MOD:
            if (blo > 0) { res = sr_from_u(0, bhi - 1u); ok = 1; }
            break;
        default:
            break;
        }
    } else {
        __int128 alo = (__int128)a.lo, ahi = (__int128)a.hi;
        __int128 blo = (__int128)b.lo, bhi = (__int128)b.hi;
        __int128 tlo = (__int128)tlim.lo, thi = (__int128)tlim.hi;
        switch (sub) {
        case MIR_BIN_ADD: {
            __int128 rlo = 0, rhi = 0;
            if (!__builtin_add_overflow(alo, blo, &rlo) && !__builtin_add_overflow(ahi, bhi, &rhi) &&
                rlo >= tlo && rhi <= thi) {
                res = sr_from_s(rlo, rhi);
                ok = 1;
            }
            break;
        }
        case MIR_BIN_SUB: {
            __int128 rlo = 0, rhi = 0;
            if (!__builtin_sub_overflow(alo, bhi, &rlo) && !__builtin_sub_overflow(ahi, blo, &rhi) &&
                rlo >= tlo && rhi <= thi) {
                res = sr_from_s(rlo, rhi);
                ok = 1;
            }
            break;
        }
        case MIR_BIN_MUL: {
            __int128 p1 = 0, p2 = 0, p3 = 0, p4 = 0;
            if (!__builtin_mul_overflow(alo, blo, &p1) && !__builtin_mul_overflow(alo, bhi, &p2) &&
                !__builtin_mul_overflow(ahi, blo, &p3) && !__builtin_mul_overflow(ahi, bhi, &p4)) {
                __int128 rlo = p1, rhi = p1;
                if (p2 < rlo) rlo = p2;
                if (p3 < rlo) rlo = p3;
                if (p4 < rlo) rlo = p4;
                if (p2 > rhi) rhi = p2;
                if (p3 > rhi) rhi = p3;
                if (p4 > rhi) rhi = p4;
                if (rlo >= tlo && rhi <= thi) {
                    res = sr_from_s(rlo, rhi);
                    ok = 1;
                }
            }
            break;
        }
        case MIR_BIN_SHL:
            if (blo >= 0 && bhi < bits) {
                if (alo >= 0 && bhi < bits - 1) {
                    __int128 rlo = (alo <= (thi >> (int)blo)) ? (alo << (int)blo) : tlo;
                    __int128 rhi = (ahi <= (thi >> (int)bhi)) ? (ahi << (int)bhi) : thi;
                    if (rlo <= rhi && rlo >= tlo && rhi <= thi) res = sr_from_s(rlo, rhi);
                    else res = tlim;
                } else {
                    res = tlim;
                }
                ok = 1;
            }
            break;
        case MIR_BIN_SHR:
            if (blo >= 0 && bhi < bits) {
                if (alo >= 0) res = sr_from_s(alo >> (int)bhi, ahi >> (int)blo);
                else res = tlim;
                ok = 1;
            }
            break;
        case MIR_BIN_AND:
            if (alo >= 0 && blo >= 0) res = sr_from_s(0, ahi < bhi ? ahi : bhi);
            else res = tlim;
            ok = 1;
            break;
        case MIR_BIN_OR:
        case MIR_BIN_XOR:
            if (alo >= 0 && blo >= 0) {
                unsigned __int128 m = (unsigned __int128)(ahi > bhi ? ahi : bhi);
                unsigned __int128 mask = 0;
                while (mask < m && mask < (unsigned __int128)thi) mask = (mask << 1) | 1u;
                res = sr_from_s(0, (__int128)(mask > (unsigned __int128)thi ? (unsigned __int128)thi : mask));
            } else {
                res = tlim;
            }
            ok = 1;
            break;
        case MIR_BIN_DIV:
            if ((blo > 0 || bhi < 0) && !(alo == tlo && blo <= -1 && bhi >= -1)) {
                res = tlim;
                ok = 1;
            }
            break;
        case MIR_BIN_MOD:
            if (blo > 0) {
                res = sr_from_s(alo >= 0 ? 0 : -(bhi - 1), bhi - 1);
                ok = 1;
            }
            break;
        default:
            break;
        }
    }
    *out = res;
    return ok;
}

int mir_verify_simd_func(MirModule *m, MirFunc *fn, MirDiagList *diags) {
    if (!m || !fn || fn->is_extern || !fn->block_count) return 1;
    int ok = 1;
    int disallow_elide = (m->draft_mode || fn->assurance.is_draft);
    int enforce_no_abort = (fn->assurance.is_no_abort || m->verify_all);

    uint32_t lc = fn->local_count;
    SimdRange *ranges = calloc(lc ? lc : 1u, sizeof(*ranges));
    AffineInfo *aff = calloc(lc ? lc : 1u, sizeof(*aff));
    uint64_t *param_min = calloc(fn->param_count ? fn->param_count : 1u, sizeof(*param_min));
    uint64_t *param_max = calloc(fn->param_count ? fn->param_count : 1u, sizeof(*param_max));
    uint64_t *param_mod = calloc(fn->param_count ? fn->param_count : 1u, sizeof(*param_mod));
    uint32_t *param_lt_len = calloc(fn->param_count ? fn->param_count : 1u, sizeof(*param_lt_len));
    SliceReqFact facts[32];
    uint32_t fc = 0;

    if (m->contracts_verified) {
        parse_requires_slice_facts(fn->requires_expr, facts, &fc, 32, fn,
                                   param_min, param_max, param_mod, param_lt_len);
    }

    for (uint32_t li = 0; li < lc; ++li)
        ranges[li] = type_full_range(fn->locals[li].type);
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        uint32_t lid = fn->params[pi].local_id;
        if (lid >= lc || !ranges[lid].known) continue;
        if (param_min[pi] > 0) {
            if (ranges[lid].is_unsigned) {
                if ((unsigned __int128)param_min[pi] > ranges[lid].lo)
                    ranges[lid].lo = (unsigned __int128)param_min[pi];
            } else if ((__int128)param_min[pi] > (__int128)ranges[lid].lo) {
                ranges[lid].lo = (unsigned __int128)(__int128)param_min[pi];
            }
        }
        if (param_max[pi] > 0) {
            if (ranges[lid].is_unsigned) {
                if ((unsigned __int128)param_max[pi] < ranges[lid].hi)
                    ranges[lid].hi = (unsigned __int128)param_max[pi];
            } else if ((__int128)param_max[pi] < (__int128)ranges[lid].hi) {
                ranges[lid].hi = (unsigned __int128)(__int128)param_max[pi];
            }
        }
    }

    /* Pass 1: discover constant loop steps (e.g. `i += 16`) for induction variables */
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if ((in->op == MIR_OP_CHECKED_BINOP || in->op == MIR_OP_WRAP_BINOP) &&
                in->sub_op == MIR_BIN_ADD && in->dst_local < lc &&
                in->has_src_path && in->has_src2_path &&
                in->src2_path.root_local < lc &&
                ranges[in->src2_path.root_local].known &&
                ranges[in->src2_path.root_local].lo == ranges[in->src2_path.root_local].hi &&
                ranges[in->src2_path.root_local].lo > 0) {
                /* Wait until constants are populated below; handle step discovery cleanly in pass 2 */
            }
        }
    }

    /* Pass 2: propagate scalar/SIMD ranges, affine slice facts, and verify target gating. */
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->op == MIR_OP_CONST_INT && in->dst_local < lc) {
                const MirType *dt = fn->locals[in->dst_local].type;
                if (in->has_int_imm_hi) {
                    unsigned __int128 u = (((unsigned __int128)in->int_imm_hi) << 64) |
                                          (unsigned __int128)(uint64_t)in->int_imm;
                    if (dt && dt->kind == MIR_TY_I128)
                        ranges[in->dst_local] = sr_from_s((__int128)u, (__int128)u);
                    else
                        ranges[in->dst_local] = sr_from_u(u, u);
                } else if (dt && (dt->kind == MIR_TY_U8 || dt->kind == MIR_TY_U16 ||
                                  dt->kind == MIR_TY_U32 || dt->kind == MIR_TY_U64 ||
                                  dt->kind == MIR_TY_U128 || dt->kind == MIR_TY_BOOL)) {
                    unsigned __int128 u = (unsigned __int128)(uint64_t)in->int_imm;
                    ranges[in->dst_local] = sr_from_u(u, u);
                } else {
                    ranges[in->dst_local] = sr_from_s((__int128)in->int_imm, (__int128)in->int_imm);
                }
            } else if (in->op == MIR_OP_SLICE_LEN && in->dst_local < lc && in->has_src_path) {
                aff[in->dst_local].is_len_of = 1;
                aff[in->dst_local].slice_local = in->src_path.root_local;
            }
        }
    }

    /* Record loop-header `i < s.len` bounds (allowing CAST on i / s.len) */
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        if (blk->term.kind == MIR_TERM_COND_BR && blk->term.cond_local < lc) {
            for (int k = (int)blk->inst_count - 1; k >= 0; --k) {
                const MirInst *in = &blk->insts[k];
                if (in->dst_local == blk->term.cond_local && in->op == MIR_OP_CMP &&
                    in->sub_op == MIR_CMP_LT && in->has_src_path && in->has_src2_path) {
                    uint32_t l_var = in->src_path.root_local;
                    uint32_t r_len = in->src2_path.root_local;
                    for (int m2 = k - 1; m2 >= 0; --m2) {
                        const MirInst *pi = &blk->insts[m2];
                        if ((pi->op == MIR_OP_CAST || pi->op == MIR_OP_COPY) && pi->has_src_path && pi->src_path.proj_count == 0) {
                            if (pi->dst_local == l_var) l_var = pi->src_path.root_local;
                            if (pi->dst_local == r_len) r_len = pi->src_path.root_local;
                        }
                    }
                    if (l_var < lc && r_len < lc && aff[r_len].is_len_of) {
                        aff[l_var].has_lt_bound = 1;
                        aff[l_var].lt_len_local = aff[r_len].slice_local;
                    }
                    break;
                }
            }
        }
    }

    /* Propagate loop-step alignment (`i = i + 16`) across STORE / COPY */
    uint64_t *init_step = calloc(lc ? lc : 1u, sizeof(*init_step));
    uint64_t *cand_step = calloc(lc ? lc : 1u, sizeof(*cand_step));
    uint32_t *add_base = malloc((lc ? lc : 1u) * sizeof(*add_base));
    for (uint32_t li = 0; li < lc; ++li) add_base[li] = MIR_NO_LOCAL;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->op == MIR_OP_COPY && in->dst_local < lc && in->has_src_path &&
                in->src_path.proj_count == 0 && in->src_path.root_local < lc &&
                sr_is_zero(ranges[in->src_path.root_local])) {
                init_step[in->dst_local] = 1; /* initialized to 0 */
            }
            if ((in->op == MIR_OP_CHECKED_BINOP || in->op == MIR_OP_WRAP_BINOP) &&
                in->sub_op == MIR_BIN_ADD && in->dst_local < lc &&
                in->has_src_path && in->has_src2_path) {
                uint32_t bl = in->src_path.root_local;
                uint32_t sr = in->src2_path.root_local;
                if (bl < lc && sr < lc && sr_is_const(ranges[sr]) && sr_gt_zero(ranges[sr]) &&
                    sr_hi_le_u128(ranges[sr], UINT64_MAX)) {
                    cand_step[in->dst_local] = (uint64_t)ranges[sr].lo;
                    add_base[in->dst_local] = bl;
                }
            }
            if (in->op == MIR_OP_STORE && in->has_dst_path && in->dst_path.proj_count == 0 &&
                in->dst_path.root_local < lc && in->has_src_path && in->src_path.root_local < lc) {
                uint32_t dl = in->dst_path.root_local;
                uint32_t sl = in->src_path.root_local;
                if (sr_is_zero(ranges[sl]))
                    init_step[dl] = 1;
                if (init_step[dl] == 1 && cand_step[sl] > 0 && add_base[sl] == dl) {
                    aff[dl].step_mod = cand_step[sl];
                }
            }
            if (in->op == MIR_OP_COPY && in->dst_local < lc && in->has_src_path &&
                in->src_path.proj_count == 0 && in->src_path.root_local < lc) {
                uint32_t sl = in->src_path.root_local;
                if (aff[sl].step_mod > 0) aff[in->dst_local].step_mod = aff[sl].step_mod;
                if (aff[sl].has_lt_bound) {
                    aff[in->dst_local].has_lt_bound = 1;
                    aff[in->dst_local].lt_len_local = aff[sl].lt_len_local;
                }
            }
        }
    }
    free(init_step);
    free(cand_step);
    free(add_base);

    /* Main verification & range-propagation pass */
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            MirInst *in = &blk->insts[ii];
            switch (in->op) {
            case MIR_OP_COPY:
            case MIR_OP_MOVE:
            case MIR_OP_LOAD:
                if (in->dst_local < lc && in->has_src_path && in->src_path.proj_count == 0 &&
                    in->src_path.root_local < lc) {
                    ranges[in->dst_local] = ranges[in->src_path.root_local];
                    if (aff[in->src_path.root_local].scale > 0) aff[in->dst_local] = aff[in->src_path.root_local];
                    else if (aff[in->src_path.root_local].step_mod > 0 || aff[in->src_path.root_local].has_lt_bound) {
                        aff[in->dst_local].step_mod = aff[in->src_path.root_local].step_mod;
                        aff[in->dst_local].has_lt_bound = aff[in->src_path.root_local].has_lt_bound;
                        aff[in->dst_local].lt_len_local = aff[in->src_path.root_local].lt_len_local;
                    }
                }
                break;
            case MIR_OP_CHECKED_BINOP:
            case MIR_OP_WRAP_BINOP:
                if (in->sub_op == MIR_BIN_MUL && in->dst_local < lc &&
                    in->has_src_path && in->has_src2_path &&
                    in->src_path.root_local < lc && in->src2_path.root_local < lc) {
                    uint32_t sl = in->src_path.root_local, sr = in->src2_path.root_local;
                    uint32_t sc = 0, bl = MIR_NO_LOCAL;
                    if (sr_is_const(ranges[sl]) && sr_gt_zero(ranges[sl]) && sr_hi_le_u128(ranges[sl], UINT32_MAX)) {
                        sc = (uint32_t)ranges[sl].lo; bl = sr;
                    } else if (sr_is_const(ranges[sr]) && sr_gt_zero(ranges[sr]) && sr_hi_le_u128(ranges[sr], UINT32_MAX)) {
                        sc = (uint32_t)ranges[sr].lo; bl = sl;
                    }
                    if (sc > 0 && bl != MIR_NO_LOCAL) {
                        aff[in->dst_local].scale = sc;
                        aff[in->dst_local].base_local = bl;
                        /* If bl < b.len and @requires has a.len == sc * b.len, then 0 <= sc*bl < a.len <= INT64_MAX! */
                        if (aff[bl].has_lt_bound && aff[bl].lt_len_local < lc &&
                            fn->locals[aff[bl].lt_len_local].name) {
                            const char *sb = fn->locals[aff[bl].lt_len_local].name;
                            for (uint32_t fi = 0; fi < fc; ++fi) {
                                if (facts[fi].slice_b && !strcmp(facts[fi].slice_b, sb) &&
                                    facts[fi].mul_a == (__int128)sc) {
                                    ranges[in->dst_local] = sr_from_s(0, (__int128)INT64_MAX - 1);
                                    if (!disallow_elide) in->proof_flags |= MIR_INSN_PROVED_TRAP_FREE;
                                    break;
                                }
                            }
                        }
                    }
                }
                break;
            case MIR_OP_CAST:
                if (in->dst_local < lc && in->has_src_path && in->src_path.root_local < lc) {
                    uint32_t sl = in->src_path.root_local;
                    if (aff[sl].scale > 0) aff[in->dst_local] = aff[sl];
                    else if (aff[sl].step_mod > 0 || aff[sl].has_lt_bound) {
                        aff[in->dst_local].step_mod = aff[sl].step_mod;
                        aff[in->dst_local].has_lt_bound = aff[sl].has_lt_bound;
                        aff[in->dst_local].lt_len_local = aff[sl].lt_len_local;
                    }
                    SimdRange sr = ranges[sl];
                    SimdRange tlim = { 0, 0, 0, 0 }; int b = 0, sg = 0;
                    if (sr.known && int_type_bounds(fn->locals[in->dst_local].type, &tlim, &b, &sg)) {
                        if (sr_fits_range(sr, tlim) && !disallow_elide)
                            in->proof_flags |= MIR_INSN_PROVED_TRAP_FREE;
                        ranges[in->dst_local] = sr_clamp_to(sr, tlim);
                    }
                }
                break;
            case MIR_OP_SIMD_SPLAT:
                if (in->dst_local < lc && in->has_src_path && in->src_path.root_local < lc)
                    ranges[in->dst_local] = ranges[in->src_path.root_local];
                break;
            case MIR_OP_SIMD_IOTA:
                if (in->dst_local < lc && fn->locals[in->dst_local].type) {
                    const MirType *dty = fn->locals[in->dst_local].type;
                    const MirType *et = dty->inner;
                    uint64_t l = dty->array_len;
                    uint64_t span = l ? l - 1u : 0;
                    if (et && (et->kind == MIR_TY_U8 || et->kind == MIR_TY_U16 ||
                               et->kind == MIR_TY_U32 || et->kind == MIR_TY_U64 ||
                               et->kind == MIR_TY_U128)) {
                        unsigned __int128 base = in->has_int_imm_hi
                            ? ((((unsigned __int128)in->int_imm_hi) << 64) | (unsigned __int128)(uint64_t)in->int_imm)
                            : (unsigned __int128)(uint64_t)in->int_imm;
                        unsigned __int128 hi = 0;
                        if (!__builtin_add_overflow(base, (unsigned __int128)span, &hi))
                            ranges[in->dst_local] = sr_from_u(base, hi);
                        else
                            ranges[in->dst_local] = type_full_range(dty);
                    } else {
                        __int128 base = in->has_int_imm_hi
                            ? (__int128)((((unsigned __int128)in->int_imm_hi) << 64) | (unsigned __int128)(uint64_t)in->int_imm)
                            : (__int128)in->int_imm;
                        __int128 hi = 0;
                        if (!__builtin_add_overflow(base, (__int128)span, &hi))
                            ranges[in->dst_local] = sr_from_s(base, hi);
                        else
                            ranges[in->dst_local] = type_full_range(dty);
                    }
                    if (!disallow_elide) in->proof_flags |= MIR_INSN_PROVED_TRAP_FREE;
                }
                break;
            case MIR_OP_SIMD_WIDE:
                if (in->dst_local < lc && in->has_src_path && in->src_path.root_local < lc) {
                    ranges[in->dst_local] = ranges[in->src_path.root_local];
                    if (!disallow_elide) in->proof_flags |= MIR_INSN_PROVED_TRAP_FREE;
                }
                break;
            case MIR_OP_SIMD_BINOP: {
                if (in->dst_local >= lc || !in->has_src_path || !in->has_src2_path) break;
                const MirType *vt = fn->locals[in->dst_local].type;
                if (!vt || vt->kind != MIR_TY_SIMD) break;
                SimdRange ra = ranges[in->src_path.root_local];
                SimdRange rb = ranges[in->src2_path.root_local];
                if (in->int_imm == 0 && vt->inner &&
                    vt->inner->kind != MIR_TY_F32 && vt->inner->kind != MIR_TY_F64) {
                    SimdRange out_r;
                    int proved = check_binop_range(in->sub_op, ra, rb, vt->inner, &out_r);
                    ranges[in->dst_local] = out_r;
                    if (proved && !disallow_elide) {
                        in->proof_flags |= MIR_INSN_PROVED_TRAP_FREE;
                    } else if (!proved && enforce_no_abort) {
                        mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                                     "SIMD arithmetic may overflow/trap in a lane under @no_abort",
                                     "use +| / +% or narrow the operand bounds");
                        ok = 0;
                    }
                } else {
                    ranges[in->dst_local] = type_full_range(vt);
                    if (!disallow_elide) in->proof_flags |= MIR_INSN_PROVED_TRAP_FREE;
                }
                break;
            }
            case MIR_OP_SIMD_NARROW: {
                if (in->dst_local >= lc || !in->has_src_path) break;
                const MirType *dst_t = fn->locals[in->dst_local].type;
                const MirType *et = (dst_t && dst_t->kind == MIR_TY_SIMD) ? dst_t->inner : dst_t;
                SimdRange sr = ranges[in->src_path.root_local];
                SimdRange tlim = { 0, 0, 0, 0 }; int b = 0, sg = 0;
                if (in->int_imm == 1) {
                    ranges[in->dst_local] = type_full_range(dst_t);
                    if (!disallow_elide) in->proof_flags |= MIR_INSN_PROVED_TRAP_FREE;
                } else if (int_type_bounds(et, &tlim, &b, &sg)) {
                    int proved = sr_fits_range(sr, tlim);
                    ranges[in->dst_local] = tlim;
                    if (proved && !disallow_elide) {
                        in->proof_flags |= MIR_INSN_PROVED_TRAP_FREE;
                    } else if (!proved && enforce_no_abort) {
                        mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                                     "narrow<T>() may truncate a lane under @no_abort",
                                     "prove range fits or use narrow_sat<T>()");
                        ok = 0;
                    }
                }
                break;
            }
            case MIR_OP_SIMD_TBL: {
                if (in->dst_local >= lc || !in->has_src_path || !in->has_src2_path) break;
                const MirType *tbl_t = fn->locals[in->src_path.root_local].type;
                uint64_t tbl_lanes = (tbl_t && tbl_t->kind == MIR_TY_SIMD) ? tbl_t->array_len : 0;
                SimdRange ir = ranges[in->src2_path.root_local];
                int proved = tbl_lanes > 0 && ir.known && sr_ge_zero(ir) && sr_hi_lt_u128(ir, tbl_lanes);
                ranges[in->dst_local] = type_full_range(fn->locals[in->dst_local].type);
                if (proved && !disallow_elide) {
                    in->proof_flags |= MIR_INSN_PROVED_TRAP_FREE;
                } else if (!proved && enforce_no_abort) {
                    mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                                 "SIMD table lookup index is not proved in bounds under @no_abort",
                                 "mask or shift the index into 0..table_lanes-1");
                    ok = 0;
                }
                break;
            }
            case MIR_OP_SIMD_LOAD: {
                if (in->proof_flags & MIR_INSN_PROVED_TRAP_FREE) {
                    /* Static string-literal load validated during mir_build */
                    if (disallow_elide) in->proof_flags &= ~MIR_INSN_PROVED_TRAP_FREE;
                    break;
                }
                const MirType *vt = (in->dst_local < lc) ? fn->locals[in->dst_local].type : NULL;
                uint64_t lanes = (vt && vt->kind == MIR_TY_SIMD) ? vt->array_len : 0;
                int proved = exact_slice_window(fn, blk, ii, &in->src_path, &in->src2_path, lanes) ||
                             prove_slice_access(fn, in->src_path.root_local, in->src2_path.root_local,
                                                lanes, ranges, aff, facts, fc, param_mod, param_lt_len);
                if (proved && !disallow_elide) {
                    in->proof_flags |= MIR_INSN_PROVED_TRAP_FREE;
                } else if (!proved && enforce_no_abort) {
                    mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                                 "SIMD load is not proved in bounds under @no_abort",
                                 "add a @requires bound or aligned loop invariant");
                    ok = 0;
                }
                break;
            }
            case MIR_OP_SIMD_STORE: {
                const MirType *vt = (in->has_src_path && in->src_path.root_local < lc)
                                        ? fn->locals[in->src_path.root_local].type : NULL;
                uint64_t lanes = (vt && vt->kind == MIR_TY_SIMD) ? vt->array_len : 0;
                int proved = exact_slice_window(fn, blk, ii, &in->dst_path, &in->src2_path, lanes) ||
                             prove_slice_access(fn, in->dst_path.root_local, in->src2_path.root_local,
                                                lanes, ranges, aff, facts, fc, param_mod, param_lt_len);
                if (proved && !disallow_elide) {
                    in->proof_flags |= MIR_INSN_PROVED_TRAP_FREE;
                } else if (!proved && enforce_no_abort) {
                    mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                                 "SIMD store is not proved in bounds under @no_abort",
                                 "add a @requires bound or aligned loop invariant");
                    ok = 0;
                }
                break;
            }
            case MIR_OP_SIMD_UNZIP: {
                const MirType *vt = (in->dst_local < lc) ? fn->locals[in->dst_local].type : NULL;
                uint64_t lanes = (vt && vt->kind == MIR_TY_SIMD) ? vt->array_len : 0;
                uint64_t k = (in->int_imm == 3) ? 3u : 2u;
                int proved = exact_slice_window(fn, blk, ii, &in->src_path, &in->src2_path, lanes * k) ||
                             prove_slice_access(fn, in->src_path.root_local, in->src2_path.root_local,
                                                lanes * k, ranges, aff, facts, fc, param_mod, param_lt_len);
                if (proved && !disallow_elide) {
                    in->proof_flags |= MIR_INSN_PROVED_TRAP_FREE;
                } else if (!proved && enforce_no_abort) {
                    mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                                 "SIMD unzip load is not proved in bounds under @no_abort",
                                 "add rgb.len == k * out.len and aligned loop invariant");
                    ok = 0;
                }
                break;
            }
            case MIR_OP_SIMD_GATHER: {
                uint32_t sl = in->src_path.root_local;
                uint64_t min_len = slice_min_len_from_facts(fn, sl, facts, fc);
                SimdRange ir = (in->has_src2_path && in->src2_path.root_local < lc)
                                   ? ranges[in->src2_path.root_local] : (SimdRange){ 0, 0, 0, 0 };
                int proved = min_len > 0 && ir.known && sr_ge_zero(ir) && sr_hi_lt_u128(ir, min_len);
                if (proved && !disallow_elide) {
                    in->proof_flags |= MIR_INSN_PROVED_TRAP_FREE;
                } else if (!proved && enforce_no_abort) {
                    mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                                 "SIMD gather indices are not proved in bounds under @no_abort",
                                 "bound every lane index within slice length");
                    ok = 0;
                }
                break;
            }
            case MIR_OP_SIMD_SCATTER: {
                uint32_t dl = in->dst_path.root_local;
                uint64_t min_len = slice_min_len_from_facts(fn, dl, facts, fc);
                SimdRange ir = (in->has_src_path && in->src_path.root_local < lc)
                                   ? ranges[in->src_path.root_local] : (SimdRange){ 0, 0, 0, 0 };
                int proved = min_len > 0 && ir.known && sr_ge_zero(ir) && sr_hi_lt_u128(ir, min_len);
                if (proved && !disallow_elide) {
                    in->proof_flags |= MIR_INSN_PROVED_TRAP_FREE;
                } else if (!proved && enforce_no_abort) {
                    mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                                 "SIMD scatter indices are not proved in bounds under @no_abort",
                                 "bound every lane index within slice length");
                    ok = 0;
                }
                break;
            }
            case MIR_OP_SIMD_MASKED_STORE: {
                /* Active lanes must stay in bounds; safe only if slice min_len >= mask lanes */
                uint32_t dl = in->dst_path.root_local;
                const MirType *mt = (in->has_src2_path && in->src2_path.root_local < lc)
                                        ? fn->locals[in->src2_path.root_local].type : NULL;
                uint64_t ml = (mt && mt->kind == MIR_TY_SIMD_MASK) ? mt->array_len : 0;
                uint64_t min_len = slice_min_len_from_facts(fn, dl, facts, fc);
                int proved = (min_len > 0 && ml > 0 && min_len >= ml);
                if (proved && !disallow_elide) in->proof_flags |= MIR_INSN_PROVED_TRAP_FREE;
                else if (!proved && enforce_no_abort) {
                    mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                                 "SIMD masked store is not proved in bounds under @no_abort",
                                 "ensure slice length covers all active mask lanes");
                    ok = 0;
                }
                break;
            }
            case MIR_OP_SIMD_TARGET_INTRIN: {
                const char *cn = in->callee_name ? in->callee_name : "";
                const char *need = !strncmp(cn, "std_simd_avx512_", 16) ? "avx512f"
                                 : (!strncmp(cn, "std_simd_avx2_", 14) ? "avx2" : "neon");
                if (!target_feature_satisfies(fn->target_feature, need)) {
                    char msg[192];
                    snprintf(msg, sizeof(msg),
                             "target intrinsic '%s' requires `@target(\"%s\")` on function '%s'",
                             cn, need, fn->name);
                    mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name, msg,
                                 "annotate the enclosing function with the required @target(\"...\")");
                    ok = 0;
                }
                break;
            }
            case MIR_OP_CALL:
                if (in->callee_name) {
                    const MirFunc *callee = mir_find_func(m, in->callee_name);
                    if (callee && callee->target_feature && callee->target_feature[0] &&
                        !target_feature_satisfies(fn->target_feature, callee->target_feature)) {
                        char msg[256];
                        snprintf(msg, sizeof(msg),
                                 "calling `@target(\"%s\")` function '%s' from '%s' requires matching `@target`",
                                 callee->target_feature, callee->name, fn->name);
                        mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name, msg,
                                     "annotate the caller with matching @target(\"...\")");
                        ok = 0;
                    }
                }
                break;
            default:
                break;
            }
        }
    }

    free_slice_facts(facts, fc);
    free(ranges);
    free(aff);
    free(param_min);
    free(param_max);
    free(param_mod);
    free(param_lt_len);
    return ok;
}
