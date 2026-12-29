// SPDX-License-Identifier: Apache-2.0
/* Fast, sound abstract-interpretation range, bitmask, relational, and
 * fixed-array-element bound analysis over wky_mir.
 *
 * Runs strictly at -O2/-O3 when !draft_mode and sets MIR_INSN_OPT_TRAP_FREE
 * (kept separate from verifier-owned MIR_INSN_PROVED_TRAP_FREE) ONLY when
 * an instruction's exact overflow/shift/div/cast/bounds obligation is
 * mathematically proven across ALL reachable executions.
 *
 * Soundness invariants:
 *   1. No optimistic stamping during iteration; flags are stamped strictly
 *      in a final read-only pass after fixed-point convergence of ALL edges
 *      (including backedges) and ALL array element stores.
 *   2. Exact 128-bit intervals (__int128) hold both i64 and u64 without wrap.
 *   3. Checked arithmetic wraps are impossible on non-trapping continuations,
 *      so widening keeps proven lower/upper bounds on the reachable domain.
 *   4. Wrapping arithmetic (WRAP_BINOP) widens to TOP on potential overflow
 *      except exact bitwise rules (e.g. x & C with C >= 0 -> [0, C]).
 *   5. Address-taken, mutated-via-call, or global locals are always TOP. */

#include "still/mir.h"
#include <limits.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef __int128 i128;
typedef unsigned __int128 u128;

#define RO_MAX_LOCALS 4096u
#define RO_MAX_RELS   64u
#define RO_MAX_ITERS  12u

enum {
    RV_BOT = 0,
    RV_RANGE = 1,
    RV_TOP = 2
};

typedef struct RangeVal {
    uint8_t kind;
    uint8_t is_unsigned;
    u128 lo; /* raw signed bit-pattern cast to i128 when !is_unsigned */
    u128 hi;
} RangeVal;

static inline i128 ro_min_i128(void) { return -(((i128)1) << 126) - (((i128)1) << 126); }
static inline i128 ro_max_i128(void) { return ((((i128)1) << 126) - 1) + (((i128)1) << 126); }
static inline u128 ro_max_u128(void) { return ~(u128)0; }

typedef enum {
    REL_LT = 0,   /* a < b  (signed) */
    REL_LE = 1,   /* a <= b (signed) */
    REL_ULT = 2,  /* a < b  (unsigned) */
    REL_ULE = 3,  /* a <= b (unsigned) */
    REL_DIFF = 4, /* d <= a - b (signed, with a >= b >= 0) */
    REL_EQ = 5    /* a == b */
} RelKind;

typedef struct RelFact {
    uint8_t kind;
    uint32_t a;
    uint32_t b;
    uint32_t c; /* for REL_DIFF: c <= a - b, i.e. b + c <= a */
} RelFact;

typedef struct CmpDef {
    uint8_t valid;
    uint8_t sub_op;
    uint8_t is_signed;
    uint8_t is_not;
    uint32_t lhs;
    uint32_t rhs;
    uint32_t inner; /* for UN_NOT */
} CmpDef;

typedef struct Env {
    uint32_t local_count;
    uint8_t reachable;
    RangeVal *vals;
    RelFact rels[RO_MAX_RELS];
    uint32_t rel_count;
    CmpDef *cmps;
} Env;

static int int_type_bounds(const MirType *ty, int *is_signed, unsigned *bits,
                           u128 *tmin, u128 *tmax) {
    if (!ty) return 0;
    switch (ty->kind) {
    case MIR_TY_BOOL: *is_signed = 0; *bits = 1;   *tmin = 0; *tmax = 1; return 1;
    case MIR_TY_I8:   *is_signed = 1; *bits = 8;   *tmin = (u128)(i128)INT8_MIN;  *tmax = (u128)(i128)INT8_MAX;  return 1;
    case MIR_TY_I16:  *is_signed = 1; *bits = 16;  *tmin = (u128)(i128)INT16_MIN; *tmax = (u128)(i128)INT16_MAX; return 1;
    case MIR_TY_I32:  *is_signed = 1; *bits = 32;  *tmin = (u128)(i128)INT32_MIN; *tmax = (u128)(i128)INT32_MAX; return 1;
    case MIR_TY_I64:  *is_signed = 1; *bits = 64;  *tmin = (u128)(i128)INT64_MIN; *tmax = (u128)(i128)INT64_MAX; return 1;
    case MIR_TY_I128: *is_signed = 1; *bits = 128; *tmin = (u128)ro_min_i128();   *tmax = (u128)ro_max_i128();   return 1;
    case MIR_TY_U8:   *is_signed = 0; *bits = 8;   *tmin = 0; *tmax = UINT8_MAX;  return 1;
    case MIR_TY_U16:  *is_signed = 0; *bits = 16;  *tmin = 0; *tmax = UINT16_MAX; return 1;
    case MIR_TY_U32:  *is_signed = 0; *bits = 32;  *tmin = 0; *tmax = UINT32_MAX; return 1;
    case MIR_TY_U64:  *is_signed = 0; *bits = 64;  *tmin = 0; *tmax = UINT64_MAX; return 1;
    case MIR_TY_U128: *is_signed = 0; *bits = 128; *tmin = 0; *tmax = ro_max_u128(); return 1;
    default: return 0;
    }
}

static RangeVal rv_bot(void) { return (RangeVal){ .kind = RV_BOT, .is_unsigned = 0, .lo = 0, .hi = 0 }; }
static RangeVal rv_top(void) { return (RangeVal){ .kind = RV_TOP, .is_unsigned = 0, .lo = 0, .hi = 0 }; }
static RangeVal rv_make_s(i128 lo, i128 hi) {
    if (lo > hi) return rv_bot();
    return (RangeVal){ .kind = RV_RANGE, .is_unsigned = 0, .lo = (u128)lo, .hi = (u128)hi };
}
static RangeVal rv_make_u(u128 lo, u128 hi) {
    if (lo > hi) return rv_bot();
    return (RangeVal){ .kind = RV_RANGE, .is_unsigned = 1, .lo = lo, .hi = hi };
}
static RangeVal rv_make_t(u128 lo, u128 hi, int is_unsigned) {
    return is_unsigned ? rv_make_u(lo, hi) : rv_make_s((i128)lo, (i128)hi);
}
static RangeVal rv_make(i128 lo, i128 hi) { return rv_make_s(lo, hi); }
static int rv_ge_zero(RangeVal v) {
    return v.kind == RV_RANGE && (v.is_unsigned || (i128)v.lo >= 0);
}
static int rv_hi_lt_u128(RangeVal v, u128 lim) {
    if (v.kind != RV_RANGE) return 0;
    if (v.is_unsigned) return v.hi < lim;
    return (i128)v.hi < 0 || (u128)(i128)v.hi < lim;
}
static int rv_fits_i64_range(RangeVal v) {
    if (v.kind != RV_RANGE) return 0;
    if (v.is_unsigned) return v.hi < (u128)INT64_MAX;
    return (i128)v.lo >= INT64_MIN && (i128)v.hi < INT64_MAX;
}
static int rv_strictly_narrower(RangeVal v, u128 tmin, u128 tmax, int sgn) {
    if (v.kind != RV_RANGE) return 0;
    if (!sgn) return rv_ge_zero(v) && (v.lo > tmin || (v.is_unsigned ? v.hi < tmax : (u128)(i128)v.hi < tmax));
    return !v.is_unsigned && ((i128)v.lo > (i128)tmin || (i128)v.hi < (i128)tmax);
}
static RangeVal rv_type_top(const MirType *ty) {
    int sgn = 0; unsigned bits = 0; u128 tmin = 0, tmax = 0;
    if (!int_type_bounds(ty, &sgn, &bits, &tmin, &tmax)) return rv_top();
    return rv_make_t(tmin, tmax, !sgn);
}
static int rv_eq(RangeVal a, RangeVal b) {
    if (a.kind != b.kind) return 0;
    if (a.kind != RV_RANGE) return 1;
    return a.is_unsigned == b.is_unsigned && a.lo == b.lo && a.hi == b.hi;
}
static RangeVal rv_join(RangeVal a, RangeVal b) {
    if (a.kind == RV_BOT) return b;
    if (b.kind == RV_BOT) return a;
    if (a.kind == RV_TOP || b.kind == RV_TOP) return rv_top();
    if (a.is_unsigned == b.is_unsigned) {
        if (a.is_unsigned)
            return rv_make_u(a.lo < b.lo ? a.lo : b.lo, a.hi > b.hi ? a.hi : b.hi);
        i128 lo = (i128)a.lo < (i128)b.lo ? (i128)a.lo : (i128)b.lo;
        i128 hi = (i128)a.hi > (i128)b.hi ? (i128)a.hi : (i128)b.hi;
        return rv_make_s(lo, hi);
    }
    RangeVal u = a.is_unsigned ? a : b;
    RangeVal s = a.is_unsigned ? b : a;
    if ((i128)s.lo >= 0) {
        u128 slo = (u128)(i128)s.lo, shi = (u128)(i128)s.hi;
        return rv_make_u(u.lo < slo ? u.lo : slo, u.hi > shi ? u.hi : shi);
    }
    if (u.hi <= (u128)ro_max_i128()) {
        i128 ulo = (i128)u.lo, uhi = (i128)u.hi;
        return rv_make_s((i128)s.lo < ulo ? (i128)s.lo : ulo, (i128)s.hi > uhi ? (i128)s.hi : uhi);
    }
    return rv_top();
}
static RangeVal rv_meet(RangeVal a, RangeVal b) {
    if (a.kind == RV_TOP) return b;
    if (b.kind == RV_TOP) return a;
    if (a.kind == RV_BOT || b.kind == RV_BOT) return rv_bot();
    if (a.is_unsigned == b.is_unsigned) {
        if (a.is_unsigned) {
            u128 lo = a.lo > b.lo ? a.lo : b.lo;
            u128 hi = a.hi < b.hi ? a.hi : b.hi;
            return lo <= hi ? rv_make_u(lo, hi) : rv_bot();
        }
        i128 lo = (i128)a.lo > (i128)b.lo ? (i128)a.lo : (i128)b.lo;
        i128 hi = (i128)a.hi < (i128)b.hi ? (i128)a.hi : (i128)b.hi;
        return lo <= hi ? rv_make_s(lo, hi) : rv_bot();
    }
    RangeVal u = a.is_unsigned ? a : b;
    RangeVal s = a.is_unsigned ? b : a;
    if ((i128)s.hi < 0) return rv_bot();
    u128 slo = (i128)s.lo < 0 ? 0 : (u128)(i128)s.lo;
    u128 shi = (u128)(i128)s.hi;
    u128 lo = u.lo > slo ? u.lo : slo;
    u128 hi = u.hi < shi ? u.hi : shi;
    return lo <= hi ? rv_make_u(lo, hi) : rv_bot();
}
static RangeVal rv_widen(RangeVal old_v, RangeVal new_v, const MirType *ty) {
    if (old_v.kind == RV_BOT) return new_v;
    if (new_v.kind == RV_BOT) return old_v;
    if (old_v.kind == RV_TOP || new_v.kind == RV_TOP) return rv_top();
    int sgn = 0; unsigned bits = 0; u128 tmin = 0, tmax = 0;
    if (!int_type_bounds(ty, &sgn, &bits, &tmin, &tmax)) return rv_top();
    if (old_v.is_unsigned != new_v.is_unsigned) return rv_make_t(tmin, tmax, !sgn);
    if (old_v.is_unsigned) {
        u128 lo = (new_v.lo < old_v.lo) ? (!sgn ? 0 : tmin) : old_v.lo;
        u128 hi = (new_v.hi > old_v.hi) ? tmax : old_v.hi;
        return rv_make_u(lo, hi);
    }
    i128 lo = ((i128)new_v.lo < (i128)old_v.lo) ? (i128)tmin : (i128)old_v.lo;
    i128 hi = ((i128)new_v.hi > (i128)old_v.hi) ? (i128)tmax : (i128)old_v.hi;
    return rv_make_s(lo, hi);
}

static RangeVal norm_const_inst(const MirInst *in, const MirType *ty) {
    int sgn = 0; unsigned bits = 0; u128 tmin = 0, tmax = 0;
    if (!int_type_bounds(ty, &sgn, &bits, &tmin, &tmax)) return rv_top();
    if (in->has_int_imm_hi) {
        u128 u = (((u128)in->int_imm_hi) << 64) | (u128)(uint64_t)in->int_imm;
        return sgn ? rv_make_s((i128)u, (i128)u) : rv_make_u(u, u);
    }
    if (sgn) {
        if (bits == 128) return rv_make_s((i128)in->int_imm, (i128)in->int_imm);
        if (bits == 64) return rv_make_s((i128)in->int_imm, (i128)in->int_imm);
        int64_t sh = 64 - (int64_t)bits;
        i128 c = (i128)(((int64_t)((uint64_t)in->int_imm << sh)) >> sh);
        return rv_make_s(c, c);
    }
    if (bits >= 64) return rv_make_u((u128)(uint64_t)in->int_imm, (u128)(uint64_t)in->int_imm);
    uint64_t mask = (bits == 1) ? 1ULL : ((1ULL << bits) - 1ULL);
    u128 c = (u128)((uint64_t)in->int_imm & mask);
    return rv_make_u(c, c);
}

static RangeVal rv_clamp_to_type(RangeVal v, const MirType *ty) {
    int sgn = 0; unsigned bits = 0; u128 tmin = 0, tmax = 0;
    if (!int_type_bounds(ty, &sgn, &bits, &tmin, &tmax)) return rv_top();
    RangeVal t = rv_make_t(tmin, tmax, !sgn);
    if (v.kind != RV_RANGE) return t;
    RangeVal m = rv_meet(v, t);
    if (m.kind != RV_RANGE) return m;
    if (!sgn && !m.is_unsigned) return rv_make_u((u128)(i128)m.lo, (u128)(i128)m.hi);
    if (sgn && m.is_unsigned) return rv_make_s((i128)m.lo, (i128)m.hi);
    return m;
}

static int rel_eq(RelFact x, RelFact y) {
    return x.kind == y.kind && x.a == y.a && x.b == y.b && x.c == y.c;
}

static void rel_add(Env *e, RelKind k, uint32_t a, uint32_t b, uint32_t c) {
    if (k == REL_LT && a == b) return;
    if (k == REL_ULT && a == b) return;
    if ((k == REL_LE || k == REL_ULE || k == REL_EQ) && a == b) return;
    RelFact rf = { .kind = (uint8_t)k, .a = a, .b = b, .c = c };
    for (uint32_t i = 0; i < e->rel_count; ++i)
        if (rel_eq(e->rels[i], rf)) return;
    if (e->rel_count < RO_MAX_RELS) e->rels[e->rel_count++] = rf;
}

static int rel_has(const Env *e, RelKind k, uint32_t a, uint32_t b) {
    for (uint32_t i = 0; i < e->rel_count; ++i) {
        if (e->rels[i].kind == (uint8_t)k && e->rels[i].a == a && e->rels[i].b == b)
            return 1;
    }
    return 0;
}

static int rel_implies_lt(const Env *e, uint32_t a, uint32_t b, int is_signed) {
    RelKind klt = is_signed ? REL_LT : REL_ULT;
    RelKind kle = is_signed ? REL_LE : REL_ULE;
    if (rel_has(e, klt, a, b)) return 1;
    for (uint32_t i = 0; i < e->rel_count; ++i) {
        RelFact r = e->rels[i];
        if (r.kind == (uint8_t)klt && r.a == a && (rel_has(e, kle, r.b, b) || rel_has(e, klt, r.b, b)))
            return 1;
        if (r.kind == (uint8_t)kle && r.a == a && rel_has(e, klt, r.b, b))
            return 1;
        if (r.kind == (uint8_t)REL_EQ && r.a == a && rel_has(e, klt, r.b, b))
            return 1;
        if (r.kind == (uint8_t)REL_EQ && r.b == a && rel_has(e, klt, r.a, b))
            return 1;
    }
    return 0;
}

static int rel_implies_le(const Env *e, uint32_t a, uint32_t b, int is_signed) {
    if (a == b) return 1;
    RelKind klt = is_signed ? REL_LT : REL_ULT;
    RelKind kle = is_signed ? REL_LE : REL_ULE;
    if (rel_has(e, kle, a, b) || rel_has(e, klt, a, b) || rel_has(e, REL_EQ, a, b) || rel_has(e, REL_EQ, b, a))
        return 1;
    for (uint32_t i = 0; i < e->rel_count; ++i) {
        RelFact r = e->rels[i];
        if ((r.kind == (uint8_t)kle || r.kind == (uint8_t)klt) && r.a == a &&
            (rel_has(e, kle, r.b, b) || rel_has(e, klt, r.b, b)))
            return 1;
    }
    return 0;
}

/* Prove a + b <= bound (signed, non-negative a, b) via REL_DIFF facts:
 *   c <= bound - a   and   b <= c  (or b < c)  ==>  a + b <= bound. */
static int rel_implies_sum_le(const Env *e, uint32_t a, uint32_t b, uint32_t *bound_out) {
    for (uint32_t i = 0; i < e->rel_count; ++i) {
        RelFact r = e->rels[i];
        if (r.kind != REL_DIFF) continue;
        /* r: r.c <= r.a - r.b  (i.e. r.b + r.c <= r.a) */
        if (r.b == a && rel_implies_le(e, b, r.c, 1)) {
            if (bound_out) *bound_out = r.a;
            return 1;
        }
        if (r.b == b && rel_implies_le(e, a, r.c, 1)) {
            if (bound_out) *bound_out = r.a;
            return 1;
        }
        if (r.c == a && rel_implies_le(e, b, r.b, 1)) {
            if (bound_out) *bound_out = r.a;
            return 1;
        }
        if (r.c == b && rel_implies_le(e, a, r.b, 1)) {
            if (bound_out) *bound_out = r.a;
            return 1;
        }
    }
    return 0;
}

static u128 next_pow2_mask(u128 v) {
    if (v == 0) return 0;
    v |= v >> 1;
    v |= v >> 2;
    v |= v >> 4;
    v |= v >> 8;
    v |= v >> 16;
    v |= v >> 32;
    v |= v >> 64;
    return v;
}

typedef struct VecOptState {
    uint8_t *vec_ok;
    RangeVal *vec_elem;
    uint8_t *vec_f_ok;
    RangeVal (*vec_f_elem)[4];
    uint8_t *opt_ok;
    RangeVal *opt_elem;
    uint8_t *opt_f_ok;
    RangeVal (*opt_f_elem)[4];
    uint8_t *sf_ok;
    RangeVal (*sf_elem)[4];
    uint8_t *scalar_assume_ok;
    RangeVal *scalar_assume;
} VecOptState;

static int is_struct_int4(const MirModule *mod, const MirType *ty, uint32_t *out_fc) {
    if (!ty || ty->kind != MIR_TY_STRUCT || !ty->name) return 0;
    const MirStruct *sd = mir_find_struct(mod, ty->name);
    if (!sd || sd->field_count == 0 || sd->field_count > 4) return 0;
    for (uint32_t f = 0; f < sd->field_count; ++f) {
        int sgn = 0; unsigned bits = 0; u128 tmin = 0, tmax = 0;
        if (!int_type_bounds(sd->fields[f].type, &sgn, &bits, &tmin, &tmax)) return 0;
    }
    if (out_fc) *out_fc = sd->field_count;
    return 1;
}

/* Structurally verifies that `callee` is the exact pop-last-element-or-none helper
 * (never trusts function names). */
static int is_authentic_vec_pop(const MirModule *mod, const char *name) {
    if (!name) return 0;
    const MirFunc *callee = mir_find_func(mod, name);
    if (!callee || callee->is_extern || callee->assurance.is_draft ||
        callee->param_count != 1 || callee->block_count != 3 ||
        !callee->params[0].type || callee->params[0].type->kind != MIR_TY_VEC ||
        !callee->ret_type || callee->ret_type->kind != MIR_TY_OPTION)
        return 0;
    uint32_t p0 = callee->params[0].local_id;
    const MirBlock *b0 = &callee->blocks[0];
    const MirBlock *b1 = &callee->blocks[1];
    const MirBlock *b2 = &callee->blocks[2];
    if (b0->inst_count != 3 || b0->term.kind != MIR_TERM_COND_BR ||
        b0->term.target != 1 || b0->term.else_target != 2)
        return 0;
    if (b0->insts[0].op != MIR_OP_SLICE_LEN || !b0->insts[0].has_src_path ||
        b0->insts[0].src_path.proj_count != 0 || b0->insts[0].src_path.root_local != p0 ||
        b0->insts[1].op != MIR_OP_CONST_INT || b0->insts[1].int_imm != 0 ||
        b0->insts[2].op != MIR_OP_CMP || b0->insts[2].sub_op != MIR_CMP_EQ ||
        !b0->insts[2].has_src_path || !b0->insts[2].has_src2_path ||
        b0->insts[2].src_path.proj_count != 0 || b0->insts[2].src2_path.proj_count != 0 ||
        b0->insts[2].src_path.root_local != b0->insts[0].dst_local ||
        b0->insts[2].src2_path.root_local != b0->insts[1].dst_local ||
        b0->term.cond_local != b0->insts[2].dst_local)
        return 0;
    if (b1->inst_count != 1 || b1->term.kind != MIR_TERM_RET || !b1->term.has_ret_path ||
        b1->insts[0].op != MIR_OP_ENUM_CONSTRUCT || b1->insts[0].variant_index != 0 ||
        b1->insts[0].arg_count != 0 ||
        b1->term.ret_path.proj_count != 0 || b1->term.ret_path.root_local != b1->insts[0].dst_local)
        return 0;
    if (b2->inst_count != 2 || b2->term.kind != MIR_TERM_RET || !b2->term.has_ret_path ||
        b2->insts[0].op != MIR_OP_VEC_POP || !b2->insts[0].has_src_path ||
        b2->insts[0].src_path.proj_count != 0 || b2->insts[0].src_path.root_local != p0 ||
        b2->insts[1].op != MIR_OP_ENUM_CONSTRUCT || b2->insts[1].variant_index != 1 ||
        b2->insts[1].arg_count != 1 || !b2->insts[1].args ||
        b2->insts[1].args[0].path.proj_count != 0 ||
        b2->insts[1].args[0].path.root_local != b2->insts[0].dst_local ||
        b2->term.ret_path.proj_count != 0 || b2->term.ret_path.root_local != b2->insts[1].dst_local)
        return 0;
    return 1;
}

static void rel_kill_local(Env *e, uint32_t l) {
    uint32_t out = 0;
    for (uint32_t i = 0; i < e->rel_count; ++i) {
        RelFact r = e->rels[i];
        if (r.a == l || r.b == l || (r.kind == REL_DIFF && r.c == l)) continue;
        e->rels[out++] = r;
    }
    e->rel_count = out;
    e->cmps[l].valid = 0;
    for (uint32_t i = 0; i < e->local_count; ++i) {
        if (!e->cmps[i].valid) continue;
        if (e->cmps[i].is_not) {
            if (e->cmps[i].inner == l) e->cmps[i].valid = 0;
        } else if (e->cmps[i].lhs == l || e->cmps[i].rhs == l) {
            e->cmps[i].valid = 0;
        }
    }
}

static void env_copy(Env *dst, const Env *src) {
    dst->reachable = src->reachable;
    dst->rel_count = src->rel_count;
    memcpy(dst->vals, src->vals, sizeof(RangeVal) * src->local_count);
    if (src->rel_count) memcpy(dst->rels, src->rels, sizeof(RelFact) * src->rel_count);
    memcpy(dst->cmps, src->cmps, sizeof(CmpDef) * src->local_count);
}

static int env_join_into(Env *dst, const Env *src, const MirFunc *fn, int widen) {
    if (!src->reachable) return 0;
    if (!dst->reachable) {
        env_copy(dst, src);
        return 1;
    }
    int changed = 0;
    for (uint32_t l = 0; l < dst->local_count; ++l) {
        RangeVal ov = dst->vals[l];
        RangeVal nv = widen ? rv_widen(ov, src->vals[l], fn->locals[l].type)
                            : rv_join(ov, src->vals[l]);
        if (!rv_eq(ov, nv)) {
            dst->vals[l] = nv;
            changed = 1;
        }
    }
    /* Intersect relational facts (keep only facts present in BOTH). */
    uint32_t kept = 0;
    for (uint32_t i = 0; i < dst->rel_count; ++i) {
        int found = 0;
        for (uint32_t j = 0; j < src->rel_count; ++j) {
            if (rel_eq(dst->rels[i], src->rels[j])) { found = 1; break; }
        }
        if (found) dst->rels[kept++] = dst->rels[i];
    }
    if (kept != dst->rel_count) {
        dst->rel_count = kept;
        changed = 1;
    }
    for (uint32_t l = 0; l < dst->local_count; ++l) {
        if (dst->cmps[l].valid &&
            (!src->cmps[l].valid || memcmp(&dst->cmps[l], &src->cmps[l], sizeof(CmpDef)) != 0)) {
            dst->cmps[l].valid = 0;
            changed = 1;
        }
    }
    return changed;
}

static RangeVal eval_path(const Env *e, const MirModule *mod, const MirFunc *fn, const MirPath *p,
                          const RangeVal *arr_elem, const uint8_t *arr_ok,
                          const RangeVal (*arr_f_elem)[4], const uint8_t *arr_f_ok) {
    if (p->root_local >= fn->local_count) return rv_top();
    if (p->proj_count == 0) return e->vals[p->root_local];
    if (p->proj_count == 1 && p->projs && p->projs[0].kind == MIR_PROJ_INDEX) {
        const MirType *rt = fn->locals[p->root_local].type;
        if (rt && rt->kind == MIR_TY_ARRAY && arr_ok[p->root_local])
            return arr_elem[p->root_local];
    }
    if (p->proj_count == 2 && p->projs &&
        p->projs[0].kind == MIR_PROJ_INDEX && p->projs[1].kind == MIR_PROJ_FIELD &&
        p->projs[1].field_index < 4 && arr_f_ok[p->root_local]) {
        uint32_t fi = p->projs[1].field_index;
        if (arr_f_elem[p->root_local][fi].kind == RV_RANGE)
            return arr_f_elem[p->root_local][fi];
    }
    (void)mod;
    return rv_top();
}

static int path_bounds_proved(const Env *e, const MirFunc *fn, const MirPath *p) {
    if (!p->projs || p->proj_count == 0) return 1;
    const MirType *cur = (p->root_local < fn->local_count) ? fn->locals[p->root_local].type : NULL;
    for (uint32_t k = 0; k < p->proj_count; ++k) {
        const MirProj *pr = &p->projs[k];
        if (!cur) return 0;
        if (pr->kind == MIR_PROJ_FIELD) {
            return 0; /* conservative for field projections */
        }
        if (pr->kind == MIR_PROJ_DEREF) {
            if (cur->kind == MIR_TY_VIEW_REF) cur = cur->inner;
            else return 0;
            continue;
        }
        if (pr->kind == MIR_PROJ_INDEX) {
            if (cur->kind == MIR_TY_VIEW_REF) cur = cur->inner;
            if (!cur || cur->kind != MIR_TY_ARRAY) return 0;
            int64_t len = (int64_t)cur->array_len;
            if (len <= 0) return 0;
            if (pr->index_expr.kind == MIR_SYM_CONST) {
                if (pr->index_expr.value >= 0 && pr->index_expr.value < len) {
                    cur = cur->inner;
                    continue;
                }
                return 0;
            }
            if (pr->index_expr.kind == MIR_SYM_LOCAL && pr->index_expr.local_id < fn->local_count) {
                RangeVal iv = e->vals[pr->index_expr.local_id];
                if (rv_ge_zero(iv) && rv_hi_lt_u128(iv, (u128)len)) {
                    cur = cur->inner;
                    continue;
                }
                return 0;
            }
            return 0;
        }
        return 0;
    }
    return 1;
}

static int binop_is_trap_free(const Env *e, const MirModule *mod, const MirFunc *fn, const MirInst *in,
                              const RangeVal *arr_elem, const uint8_t *arr_ok,
                              const RangeVal (*arr_f_elem)[4], const uint8_t *arr_f_ok,
                              RangeVal *out_rv) {
    const MirType *dty = (in->dst_local < fn->local_count) ? fn->locals[in->dst_local].type : NULL;
    int sgn = 0; unsigned bits = 0; u128 tmin_u = 0, tmax_u = 0;
    if (!int_type_bounds(dty, &sgn, &bits, &tmin_u, &tmax_u)) {
        if (out_rv) *out_rv = rv_top();
        return 0;
    }
    RangeVal lv = eval_path(e, mod, fn, &in->src_path, arr_elem, arr_ok, arr_f_elem, arr_f_ok);
    RangeVal rv = eval_path(e, mod, fn, &in->src2_path, arr_elem, arr_ok, arr_f_elem, arr_f_ok);
    lv = rv_clamp_to_type(lv, dty);
    rv = rv_clamp_to_type(rv, dty);
    RangeVal full = rv_make_t(tmin_u, tmax_u, !sgn);
    if (lv.kind == RV_BOT || rv.kind == RV_BOT) {
        if (out_rv) *out_rv = full;
        return 0;
    }

    if (in->op == MIR_OP_WRAP_BINOP) {
        if (in->sub_op == MIR_BIN_AND) {
            RangeVal res = full;
            if (!sgn) {
                u128 hi = rv.hi < lv.hi ? rv.hi : lv.hi;
                res = rv_clamp_to_type(rv_make_u(0, hi), dty);
            } else if ((i128)rv.lo >= 0) {
                i128 hi = (i128)rv.hi;
                if ((i128)lv.lo >= 0 && (i128)lv.hi < hi) hi = (i128)lv.hi;
                res = rv_clamp_to_type(rv_make_s(0, hi), dty);
            } else if ((i128)lv.lo >= 0) {
                res = rv_clamp_to_type(rv_make_s(0, (i128)lv.hi), dty);
            }
            if (out_rv) *out_rv = res;
            return 1;
        }
        if (in->sub_op == MIR_BIN_OR || in->sub_op == MIR_BIN_XOR) {
            RangeVal res = full;
            if (!sgn) {
                u128 mask = next_pow2_mask(lv.hi | rv.hi);
                u128 lo = (in->sub_op == MIR_BIN_OR) ? (lv.lo > rv.lo ? lv.lo : rv.lo) : 0;
                u128 hi = mask <= tmax_u ? mask : tmax_u;
                res = rv_clamp_to_type(rv_make_u(lo, hi), dty);
            } else if ((i128)lv.lo >= 0 && (i128)rv.lo >= 0) {
                u128 mask = next_pow2_mask((u128)(i128)lv.hi | (u128)(i128)rv.hi);
                i128 lo = (in->sub_op == MIR_BIN_OR) ? ((i128)lv.lo > (i128)rv.lo ? (i128)lv.lo : (i128)rv.lo) : 0;
                i128 hi = mask <= (u128)(i128)tmax_u ? (i128)mask : (i128)tmax_u;
                res = rv_clamp_to_type(rv_make_s(lo, hi), dty);
            }
            if (out_rv) *out_rv = res;
            return 1;
        }
        if (in->sub_op == MIR_BIN_SHL || in->sub_op == MIR_BIN_SHR) {
            int ok = rv_ge_zero(rv) && rv_hi_lt_u128(rv, (u128)bits);
            if (out_rv) {
                if (ok && in->sub_op == MIR_BIN_SHR && rv_ge_zero(lv)) {
                    unsigned sh_hi = (unsigned)(rv.is_unsigned ? rv.hi : (u128)(i128)rv.hi);
                    unsigned sh_lo = (unsigned)(rv.is_unsigned ? rv.lo : (u128)(i128)rv.lo);
                    if (!sgn) {
                        u128 nlo = (sh_hi < 128u) ? (lv.lo >> sh_hi) : 0;
                        u128 nhi = (sh_lo < 128u) ? (lv.hi >> sh_lo) : 0;
                        *out_rv = rv_clamp_to_type(rv_make_u(nlo, nhi), dty);
                    } else {
                        i128 nlo = (sh_hi < 127u) ? ((i128)lv.lo >> sh_hi) : 0;
                        i128 nhi = (sh_lo < 127u) ? ((i128)lv.hi >> sh_lo) : 0;
                        *out_rv = rv_clamp_to_type(rv_make_s(nlo, nhi), dty);
                    }
                } else {
                    *out_rv = full;
                }
            }
            return ok;
        }
        if (out_rv) *out_rv = full;
        return 1;
    }

    /* MIR_OP_CHECKED_BINOP */
    int safe = 0;
    RangeVal res = full;
    if (!sgn) {
        u128 alo = lv.lo, ahi = lv.hi, blo = rv.lo, bhi = rv.hi;
        if (in->sub_op == MIR_BIN_ADD) {
            u128 rlo = 0, rhi = 0;
            if (!__builtin_add_overflow(alo, blo, &rlo) &&
                !__builtin_add_overflow(ahi, bhi, &rhi) && rhi <= tmax_u) {
                safe = 1;
                res = rv_make_u(rlo, rhi);
            }
        } else if (in->sub_op == MIR_BIN_SUB) {
            if (alo >= bhi) {
                safe = 1;
                res = rv_make_u(alo - bhi, ahi - blo);
            } else if (in->src_path.proj_count == 0 && in->src2_path.proj_count == 0 &&
                       rel_implies_le(e, in->src2_path.root_local, in->src_path.root_local, 0)) {
                safe = 1;
                res = rv_make_u(0, ahi);
            }
        } else if (in->sub_op == MIR_BIN_MUL) {
            u128 rlo = 0, rhi = 0;
            if (!__builtin_mul_overflow(alo, blo, &rlo) &&
                !__builtin_mul_overflow(ahi, bhi, &rhi) && rhi <= tmax_u) {
                safe = 1;
                res = rv_make_u(rlo, rhi);
            }
        } else if (in->sub_op == MIR_BIN_DIV || in->sub_op == MIR_BIN_MOD) {
            if (blo > 0) {
                safe = 1;
                if (in->sub_op == MIR_BIN_MOD) res = rv_make_u(0, bhi - 1u);
                else res = rv_make_u(alo / bhi, ahi / blo);
            }
        } else if (in->sub_op == MIR_BIN_AND) {
            safe = 1;
            res = rv_clamp_to_type(rv_make_u(0, ahi < bhi ? ahi : bhi), dty);
        } else if (in->sub_op == MIR_BIN_OR || in->sub_op == MIR_BIN_XOR) {
            safe = 1;
            u128 mask = next_pow2_mask(ahi | bhi);
            u128 lo = (in->sub_op == MIR_BIN_OR) ? (alo > blo ? alo : blo) : 0;
            u128 hi = mask <= tmax_u ? mask : tmax_u;
            res = rv_clamp_to_type(rv_make_u(lo, hi), dty);
        } else {
            safe = 1;
        }
    } else {
        i128 tmin = (i128)tmin_u, tmax = (i128)tmax_u;
        i128 alo = (i128)lv.lo, ahi = (i128)lv.hi;
        i128 blo = (i128)rv.lo, bhi = (i128)rv.hi;
        if (in->sub_op == MIR_BIN_ADD) {
            i128 rlo = 0, rhi = 0;
            if (!__builtin_add_overflow(alo, blo, &rlo) &&
                !__builtin_add_overflow(ahi, bhi, &rhi) && rlo >= tmin && rhi <= tmax) {
                safe = 1;
                res = rv_make_s(rlo, rhi);
            } else if (in->src_path.proj_count == 0 && in->src2_path.proj_count == 0 &&
                       alo >= 0 && blo >= 0) {
                uint32_t bnd = MIR_NO_LOCAL;
                if (rel_implies_sum_le(e, in->src_path.root_local, in->src2_path.root_local, &bnd)) {
                    safe = 1;
                    i128 hi = tmax;
                    if (bnd < fn->local_count && e->vals[bnd].kind == RV_RANGE &&
                        !e->vals[bnd].is_unsigned && (i128)e->vals[bnd].hi < hi)
                        hi = (i128)e->vals[bnd].hi;
                    i128 sum_lo = 0;
                    if (__builtin_add_overflow(alo, blo, &sum_lo) || sum_lo > hi) sum_lo = 0;
                    res = rv_make_s(sum_lo, hi);
                }
            }
        } else if (in->sub_op == MIR_BIN_SUB) {
            i128 rlo = 0, rhi = 0;
            if (!__builtin_sub_overflow(alo, bhi, &rlo) &&
                !__builtin_sub_overflow(ahi, blo, &rhi) && rlo >= tmin && rhi <= tmax) {
                safe = 1;
                res = rv_make_s(rlo, rhi);
            } else if (in->src_path.proj_count == 0 && in->src2_path.proj_count == 0 &&
                       blo >= 0 && rel_implies_le(e, in->src2_path.root_local, in->src_path.root_local, 1)) {
                safe = 1;
                i128 lo = rel_implies_lt(e, in->src2_path.root_local, in->src_path.root_local, 1) ? 1 : 0;
                i128 hi = tmax;
                i128 dhi = 0;
                if (!__builtin_sub_overflow(ahi, blo, &dhi) && dhi < hi) hi = dhi;
                res = rv_make_s(lo, hi);
            }
        } else if (in->sub_op == MIR_BIN_MUL) {
            i128 p0 = 0, p1 = 0, p2 = 0, p3 = 0;
            if (!__builtin_mul_overflow(alo, blo, &p0) && !__builtin_mul_overflow(alo, bhi, &p1) &&
                !__builtin_mul_overflow(ahi, blo, &p2) && !__builtin_mul_overflow(ahi, bhi, &p3)) {
                i128 lo = p0, hi = p0;
                if (p1 < lo) lo = p1;
                if (p1 > hi) hi = p1;
                if (p2 < lo) lo = p2;
                if (p2 > hi) hi = p2;
                if (p3 < lo) lo = p3;
                if (p3 > hi) hi = p3;
                if (lo >= tmin && hi <= tmax) {
                    safe = 1;
                    res = rv_make_s(lo, hi);
                }
            }
        } else if (in->sub_op == MIR_BIN_DIV || in->sub_op == MIR_BIN_MOD) {
            int nz = (blo > 0 || bhi < 0);
            int no_min_ov = !(alo == tmin && blo <= -1 && bhi >= -1);
            if (nz && no_min_ov) {
                safe = 1;
                if (in->sub_op == MIR_BIN_MOD && blo > 0) {
                    i128 m = bhi - 1;
                    res = rv_make_s(alo >= 0 ? 0 : -m, m);
                } else if (in->sub_op == MIR_BIN_DIV && blo > 0 && alo >= 0) {
                    res = rv_make_s(alo / bhi, ahi / blo);
                }
            }
        } else if (in->sub_op == MIR_BIN_AND) {
            safe = 1;
            if (blo >= 0 && bhi >= 0) {
                i128 hi = bhi;
                if (alo >= 0 && ahi < hi) hi = ahi;
                res = rv_clamp_to_type(rv_make_s(0, hi), dty);
            }
        } else if (in->sub_op == MIR_BIN_OR || in->sub_op == MIR_BIN_XOR) {
            safe = 1;
            if (alo >= 0 && blo >= 0) {
                u128 mask = next_pow2_mask((u128)ahi | (u128)bhi);
                i128 lo = (in->sub_op == MIR_BIN_OR) ? (alo > blo ? alo : blo) : 0;
                i128 hi = mask <= (u128)tmax ? (i128)mask : tmax;
                res = rv_clamp_to_type(rv_make_s(lo, hi), dty);
            }
        } else {
            safe = 1;
        }
    }

    if (out_rv) *out_rv = res;
    return safe;
}

static int rv_fits_bounds(RangeVal sv, int dsgn, u128 dmin, u128 dmax) {
    if (sv.kind != RV_RANGE) return 0;
    if (!dsgn) {
        if (!rv_ge_zero(sv)) return 0;
        u128 hi = sv.is_unsigned ? sv.hi : (u128)(i128)sv.hi;
        return hi <= dmax;
    }
    if (sv.is_unsigned) return sv.hi <= (u128)(i128)dmax;
    return (i128)sv.lo >= (i128)dmin && (i128)sv.hi <= (i128)dmax;
}

static int cast_is_trap_free(const Env *e, const MirModule *mod, const MirFunc *fn, const MirInst *in,
                             const RangeVal *arr_elem, const uint8_t *arr_ok,
                             const RangeVal (*arr_f_elem)[4], const uint8_t *arr_f_ok,
                             RangeVal *out_rv) {
    const MirType *dty = (in->dst_local < fn->local_count) ? fn->locals[in->dst_local].type : NULL;
    const MirType *sty = (in->src_path.root_local < fn->local_count) ? fn->locals[in->src_path.root_local].type : NULL;
    int dsgn = 0, ssgn = 0; unsigned db = 0, sb = 0;
    u128 dmin = 0, dmax = 0, smin = 0, smax = 0;
    if (!int_type_bounds(dty, &dsgn, &db, &dmin, &dmax) ||
        !int_type_bounds(sty, &ssgn, &sb, &smin, &smax)) {
        if (out_rv) *out_rv = rv_top();
        return 0;
    }
    RangeVal sv = rv_clamp_to_type(eval_path(e, mod, fn, &in->src_path, arr_elem, arr_ok, arr_f_elem, arr_f_ok), sty);
    RangeVal dfull = rv_make_t(dmin, dmax, !dsgn);
    int fits = rv_fits_bounds(sv, dsgn, dmin, dmax);
    if (in->int_imm != MIR_CAST_CHECKED) {
        if (out_rv) *out_rv = fits ? rv_clamp_to_type(sv, dty) : dfull;
        return 1;
    }
    if (fits) {
        if (out_rv) *out_rv = rv_clamp_to_type(sv, dty);
        return 1;
    }
    if (out_rv) *out_rv = dfull;
    return 0;
}

static RangeVal rv_sub_one_bound(RangeVal v, const MirType *ty) {
    RangeVal top = rv_type_top(ty);
    if (v.kind != RV_RANGE) return rv_bot();
    if (v.is_unsigned) {
        if (v.hi == 0) return rv_bot();
        return rv_meet(rv_make_u(0, v.hi - 1u), top);
    }
    if ((i128)v.hi == ro_min_i128()) return rv_bot();
    return rv_meet(rv_make_s(ro_min_i128(), (i128)v.hi - 1), top);
}

static RangeVal rv_add_one_bound(RangeVal v, const MirType *ty) {
    RangeVal top = rv_type_top(ty);
    if (v.kind != RV_RANGE) return rv_bot();
    if (v.is_unsigned) {
        if (v.lo == ro_max_u128()) return rv_bot();
        return rv_meet(rv_make_u(v.lo + 1u, ro_max_u128()), top);
    }
    if ((i128)v.lo == ro_max_i128()) return rv_bot();
    return rv_meet(rv_make_s((i128)v.lo + 1, ro_max_i128()), top);
}

static void apply_branch_refinement(Env *e, const MirFunc *fn, uint32_t cond_local, int taken) {
    if (cond_local >= fn->local_count) return;
    CmpDef cd = e->cmps[cond_local];
    int neg = !taken;
    while (cd.valid && cd.is_not) {
        neg = !neg;
        if (cd.inner >= fn->local_count) { cd.valid = 0; break; }
        cd = e->cmps[cd.inner];
    }
    if (!cd.valid) return;
    MirSubOp op = (MirSubOp)cd.sub_op;
    if (neg) {
        switch (op) {
        case MIR_CMP_EQ: op = MIR_CMP_NE; break;
        case MIR_CMP_NE: op = MIR_CMP_EQ; break;
        case MIR_CMP_LT: op = MIR_CMP_GE; break;
        case MIR_CMP_LE: op = MIR_CMP_GT; break;
        case MIR_CMP_GT: op = MIR_CMP_LE; break;
        case MIR_CMP_GE: op = MIR_CMP_LT; break;
        default: return;
        }
    }
    uint32_t a = cd.lhs, b = cd.rhs;
    if (a >= fn->local_count || b >= fn->local_count) return;
    RangeVal av = e->vals[a], bv = e->vals[b];
    if (op == MIR_CMP_LT) {
        rel_add(e, cd.is_signed ? REL_LT : REL_ULT, a, b, 0);
        if (bv.kind == RV_RANGE) e->vals[a] = rv_meet(e->vals[a], rv_sub_one_bound(bv, fn->locals[a].type));
        if (av.kind == RV_RANGE) e->vals[b] = rv_meet(e->vals[b], rv_add_one_bound(av, fn->locals[b].type));
    } else if (op == MIR_CMP_LE) {
        rel_add(e, cd.is_signed ? REL_LE : REL_ULE, a, b, 0);
        if (bv.kind == RV_RANGE) {
            RangeVal ub = bv.is_unsigned ? rv_make_u(0, bv.hi) : rv_make_s(ro_min_i128(), (i128)bv.hi);
            e->vals[a] = rv_meet(e->vals[a], rv_meet(ub, rv_type_top(fn->locals[a].type)));
        }
        if (av.kind == RV_RANGE) {
            RangeVal lb = av.is_unsigned ? rv_make_u(av.lo, ro_max_u128()) : rv_make_s((i128)av.lo, ro_max_i128());
            e->vals[b] = rv_meet(e->vals[b], rv_meet(lb, rv_type_top(fn->locals[b].type)));
        }
    } else if (op == MIR_CMP_GT) {
        rel_add(e, cd.is_signed ? REL_LT : REL_ULT, b, a, 0);
        if (bv.kind == RV_RANGE) e->vals[a] = rv_meet(e->vals[a], rv_add_one_bound(bv, fn->locals[a].type));
        if (av.kind == RV_RANGE) e->vals[b] = rv_meet(e->vals[b], rv_sub_one_bound(av, fn->locals[b].type));
    } else if (op == MIR_CMP_GE) {
        rel_add(e, cd.is_signed ? REL_LE : REL_ULE, b, a, 0);
        if (bv.kind == RV_RANGE) {
            RangeVal lb = bv.is_unsigned ? rv_make_u(bv.lo, ro_max_u128()) : rv_make_s((i128)bv.lo, ro_max_i128());
            e->vals[a] = rv_meet(e->vals[a], rv_meet(lb, rv_type_top(fn->locals[a].type)));
        }
        if (av.kind == RV_RANGE) {
            RangeVal ub = av.is_unsigned ? rv_make_u(0, av.hi) : rv_make_s(ro_min_i128(), (i128)av.hi);
            e->vals[b] = rv_meet(e->vals[b], rv_meet(ub, rv_type_top(fn->locals[b].type)));
        }
    } else if (op == MIR_CMP_EQ) {
        rel_add(e, REL_EQ, a, b, 0);
        RangeVal m = rv_meet(av, bv);
        e->vals[a] = m;
        e->vals[b] = m;
    }
    if (e->vals[a].kind == RV_BOT || e->vals[b].kind == RV_BOT) e->reachable = 0;
}

/* Abstractly evaluates a pure straight-line single-block callee on caller argument intervals.
 * Returns 1 for scalar int result (`*out_scalar`), 2 for struct-of-<=4-ints result (`out_fields`),
 * or 0 when unsupported. */
static int eval_leaf_call(const MirModule *mod, const MirFunc *caller, const Env *caller_env,
                          const MirInst *call_in, const RangeVal *arr_elem, const uint8_t *arr_ok,
                          const RangeVal (*arr_f_elem)[4], const uint8_t *arr_f_ok,
                          RangeVal *out_scalar, RangeVal out_fields[4]) {
    if (!call_in->callee_name) return 0;
    const MirFunc *callee = mir_find_func(mod, call_in->callee_name);
    if (!callee || callee->is_extern || callee->assurance.is_draft || callee->block_count != 1 ||
        callee->local_count == 0 || callee->local_count > 64 || callee->param_count != call_in->arg_count)
        return 0;
    const MirBlock *blk = &callee->blocks[0];
    if (blk->inst_count > 32 || blk->term.kind != MIR_TERM_RET || !blk->term.has_ret_path ||
        blk->term.ret_path.proj_count != 0 || blk->term.ret_path.root_local >= callee->local_count)
        return 0;
    for (uint32_t k = 0; k < callee->param_count; ++k) {
        if (callee->params[k].mode == MIR_MODE_MUT || callee->params[k].mode == MIR_MODE_OUT)
            return 0;
    }
    uint32_t clc = callee->local_count;
    RangeVal vals[64];
    RangeVal fvals[64][4];
    uint8_t fok[64];
    memset(fok, 0, clc);
    for (uint32_t l = 0; l < clc; ++l) {
        vals[l] = rv_type_top(callee->locals[l].type);
        for (uint32_t f = 0; f < 4; ++f) fvals[l][f] = rv_bot();
    }
    for (uint32_t k = 0; k < callee->param_count; ++k) {
        uint32_t pl = callee->params[k].local_id;
        if (pl >= clc) return 0;
        RangeVal av = eval_path(caller_env, mod, caller, &call_in->args[k].path,
                                arr_elem, arr_ok, arr_f_elem, arr_f_ok);
        vals[pl] = rv_clamp_to_type(av, callee->locals[pl].type);
    }
    Env sub = { .local_count = clc, .reachable = 1, .vals = vals, .rel_count = 0, .cmps = NULL };
    RangeVal no_arr[1] = {{0}};
    uint8_t no_ok[1] = {0};
    RangeVal no_f[1][4] = {{{0}}};
    for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
        const MirInst *in = &blk->insts[ii];
        uint32_t dst = in->dst_local;
        switch (in->op) {
        case MIR_OP_CONST_INT:
            if (dst < clc) {
                vals[dst] = norm_const_inst(in, callee->locals[dst].type);
            }
            break;
        case MIR_OP_CONST_BOOL:
            if (dst < clc) vals[dst] = rv_make(in->int_imm ? 1 : 0, in->int_imm ? 1 : 0);
            break;
        case MIR_OP_CONST_NULL:
            if (dst < clc) {
                vals[dst] = rv_clamp_to_type(rv_make(0, 0), callee->locals[dst].type);
                uint32_t fc = 0;
                if (is_struct_int4(mod, callee->locals[dst].type, &fc)) {
                    fok[dst] = 1;
                    for (uint32_t f = 0; f < fc; ++f) fvals[dst][f] = rv_make(0, 0);
                }
            }
            break;
        case MIR_OP_COPY:
        case MIR_OP_MOVE:
        case MIR_OP_LOAD:
            if (dst < clc && in->has_src_path && in->src_path.proj_count == 0 &&
                in->src_path.root_local < clc) {
                uint32_t sl = in->src_path.root_local;
                vals[dst] = vals[sl];
                if (fok[sl]) { fok[dst] = 1; memcpy(fvals[dst], fvals[sl], sizeof(fvals[dst])); }
            } else return 0;
            break;
        case MIR_OP_STORE:
        case MIR_OP_REINIT:
            if (!in->has_dst_path || !in->has_src_path || in->src_path.proj_count != 0 ||
                in->src_path.root_local >= clc || in->dst_path.root_local >= clc)
                return 0;
            if (in->dst_path.proj_count == 0) {
                uint32_t dl = in->dst_path.root_local, sl = in->src_path.root_local;
                vals[dl] = vals[sl];
                fok[dl] = fok[sl];
                if (fok[sl]) memcpy(fvals[dl], fvals[sl], sizeof(fvals[dl]));
            } else if (in->dst_path.proj_count == 1 && in->dst_path.projs &&
                       in->dst_path.projs[0].kind == MIR_PROJ_FIELD &&
                       in->dst_path.projs[0].field_index < 4 && fok[in->dst_path.root_local]) {
                uint32_t dl = in->dst_path.root_local, fi = in->dst_path.projs[0].field_index;
                fvals[dl][fi] = vals[in->src_path.root_local];
            } else return 0;
            break;
        case MIR_OP_CHECKED_BINOP:
        case MIR_OP_WRAP_BINOP: {
            if (!in->has_src_path || !in->has_src2_path ||
                in->src_path.proj_count != 0 || in->src2_path.proj_count != 0 ||
                in->src_path.root_local >= clc || in->src2_path.root_local >= clc)
                return 0;
            RangeVal out = rv_top();
            binop_is_trap_free(&sub, mod, callee, in, no_arr, no_ok, no_f, no_ok, &out);
            if (dst < clc) vals[dst] = out;
            break;
        }
        case MIR_OP_UNOP:
            if (dst < clc && in->has_src_path && in->src_path.proj_count == 0 &&
                in->src_path.root_local < clc && in->sub_op == MIR_UN_NEG &&
                vals[in->src_path.root_local].kind == RV_RANGE &&
                !vals[in->src_path.root_local].is_unsigned) {
                RangeVal sv = vals[in->src_path.root_local];
                i128 slo = (i128)sv.lo, shi = (i128)sv.hi;
                if (slo > ro_min_i128() && shi > ro_min_i128())
                    vals[dst] = rv_clamp_to_type(rv_make_s(-shi, -slo), callee->locals[dst].type);
                else
                    vals[dst] = rv_type_top(callee->locals[dst].type);
            } else return 0;
            break;
        case MIR_OP_CAST: {
            if (!in->has_src_path || in->src_path.proj_count != 0 || in->src_path.root_local >= clc)
                return 0;
            RangeVal out = rv_top();
            cast_is_trap_free(&sub, mod, callee, in, no_arr, no_ok, no_f, no_ok, &out);
            if (dst < clc) vals[dst] = out;
            break;
        }
        default:
            return 0;
        }
    }
    uint32_t retl = blk->term.ret_path.root_local;
    uint32_t fc = 0;
    if (is_struct_int4(mod, callee->locals[retl].type, &fc) && fok[retl]) {
        for (uint32_t f = 0; f < 4; ++f) out_fields[f] = (f < fc) ? fvals[retl][f] : rv_bot();
        return 2;
    }
    if (vals[retl].kind == RV_RANGE) {
        *out_scalar = vals[retl];
        return 1;
    }
    return 0;
}

static void transfer_inst(Env *e, const MirModule *mod, const MirFunc *fn, MirInst *in,
                          RangeVal *arr_elem, uint8_t *arr_ok,
                          RangeVal (*arr_f_elem)[4], uint8_t *arr_f_ok,
                          VecOptState *vs, int stamp_mode, int *arr_changed) {
    uint32_t dst = in->dst_local;
    switch (in->op) {
    case MIR_OP_CONST_INT:
        if (dst < fn->local_count) {
            rel_kill_local(e, dst);
            e->vals[dst] = norm_const_inst(in, fn->locals[dst].type);
        }
        break;
    case MIR_OP_CONST_BOOL:
        if (dst < fn->local_count) {
            rel_kill_local(e, dst);
            e->vals[dst] = rv_make(in->int_imm ? 1 : 0, in->int_imm ? 1 : 0);
        }
        break;
    case MIR_OP_CONST_NULL:
        if (dst < fn->local_count) {
            rel_kill_local(e, dst);
            if (fn->locals[dst].type && fn->locals[dst].type->kind == MIR_TY_ARRAY && arr_ok[dst]) {
                RangeVal nv = rv_join(arr_elem[dst], rv_make(0, 0));
                if (!rv_eq(nv, arr_elem[dst])) { arr_elem[dst] = nv; *arr_changed = 1; }
            }
            if (fn->locals[dst].type && fn->locals[dst].type->kind == MIR_TY_ARRAY && arr_f_ok[dst]) {
                for (uint32_t f = 0; f < 4; ++f) {
                    RangeVal nv = rv_join(arr_f_elem[dst][f], rv_make(0, 0));
                    if (!rv_eq(nv, arr_f_elem[dst][f])) { arr_f_elem[dst][f] = nv; *arr_changed = 1; }
                }
            }
            e->vals[dst] = rv_clamp_to_type(rv_make(0, 0), fn->locals[dst].type);
        }
        break;
    case MIR_OP_SLICE_LEN:
        if (dst < fn->local_count) {
            rel_kill_local(e, dst);
            const MirType *st = (in->has_src_path && in->src_path.root_local < fn->local_count)
                                    ? fn->locals[in->src_path.root_local].type : NULL;
            if (st && st->kind == MIR_TY_ARRAY && in->src_path.proj_count == 0)
                e->vals[dst] = rv_make((i128)st->array_len, (i128)st->array_len);
            else
                e->vals[dst] = rv_make(0, INT64_MAX);
        }
        break;
    case MIR_OP_LOAD:
    case MIR_OP_COPY:
    case MIR_OP_MOVE: {
        int b_ok = (!in->has_src_path || path_bounds_proved(e, fn, &in->src_path)) &&
                   (!in->has_dst_path || path_bounds_proved(e, fn, &in->dst_path));
        if (stamp_mode && b_ok && ((in->has_src_path && in->src_path.proj_count > 0) ||
                                   (in->has_dst_path && in->dst_path.proj_count > 0))) {
            in->proof_flags |= MIR_INSN_OPT_TRAP_FREE;
        }
        RangeVal sv = in->has_src_path ? eval_path(e, mod, fn, &in->src_path, arr_elem, arr_ok, arr_f_elem, arr_f_ok) : rv_top();
        CmpDef sc = (in->has_src_path && in->src_path.proj_count == 0 &&
                     in->src_path.root_local < fn->local_count) ? e->cmps[in->src_path.root_local] : (CmpDef){0};
        if (dst < fn->local_count) {
            rel_kill_local(e, dst);
            e->vals[dst] = sv;
            if (in->has_src_path && in->src_path.proj_count == 0) {
                uint32_t sl = in->src_path.root_local;
                if (sl != dst && sl < fn->local_count) {
                    rel_add(e, REL_EQ, dst, sl, 0);
                    e->cmps[dst] = sc;
                    /* Propagate simple transitive relations from sl -> dst (including REL_DIFF). */
                    uint32_t rc = e->rel_count;
                    for (uint32_t i = 0; i < rc; ++i) {
                        RelFact r = e->rels[i];
                        if (r.kind == REL_DIFF) {
                            if (r.c == sl) rel_add(e, REL_DIFF, r.a, r.b, dst);
                            continue;
                        }
                        if (r.a == sl && r.b != dst) rel_add(e, (RelKind)r.kind, dst, r.b, 0);
                        if (r.b == sl && r.a != dst) rel_add(e, (RelKind)r.kind, r.a, dst, 0);
                    }
                    if (arr_ok[dst] && arr_ok[sl]) {
                        RangeVal nv = rv_join(arr_elem[dst], arr_elem[sl]);
                        if (!rv_eq(nv, arr_elem[dst])) { arr_elem[dst] = nv; *arr_changed = 1; }
                    } else if (arr_ok[dst] && !arr_ok[sl]) {
                        arr_ok[dst] = 0; *arr_changed = 1;
                    }
                    if (arr_f_ok[dst] && arr_f_ok[sl]) {
                        for (uint32_t f = 0; f < 4; ++f) {
                            RangeVal nv = rv_join(arr_f_elem[dst][f], arr_f_elem[sl][f]);
                            if (!rv_eq(nv, arr_f_elem[dst][f])) { arr_f_elem[dst][f] = nv; *arr_changed = 1; }
                        }
                    } else if (arr_f_ok[dst] && !arr_f_ok[sl]) {
                        arr_f_ok[dst] = 0; *arr_changed = 1;
                    }
                    if (vs) {
                        if (vs->vec_ok[dst] && vs->vec_ok[sl]) {
                            RangeVal nv = rv_join(vs->vec_elem[dst], vs->vec_elem[sl]);
                            if (!rv_eq(nv, vs->vec_elem[dst])) { vs->vec_elem[dst] = nv; *arr_changed = 1; }
                        } else if (vs->vec_ok[dst] && !vs->vec_ok[sl]) {
                            vs->vec_ok[dst] = 0; *arr_changed = 1;
                        }
                        if (vs->vec_f_ok[dst] && vs->vec_f_ok[sl]) {
                            for (uint32_t f = 0; f < 4; ++f) {
                                RangeVal nv = rv_join(vs->vec_f_elem[dst][f], vs->vec_f_elem[sl][f]);
                                if (!rv_eq(nv, vs->vec_f_elem[dst][f])) { vs->vec_f_elem[dst][f] = nv; *arr_changed = 1; }
                            }
                        } else if (vs->vec_f_ok[dst] && !vs->vec_f_ok[sl]) {
                            vs->vec_f_ok[dst] = 0; *arr_changed = 1;
                        }
                        if (vs->opt_ok[dst] && vs->opt_ok[sl]) {
                            RangeVal nv = rv_join(vs->opt_elem[dst], vs->opt_elem[sl]);
                            if (!rv_eq(nv, vs->opt_elem[dst])) { vs->opt_elem[dst] = nv; *arr_changed = 1; }
                        } else if (vs->opt_ok[dst] && !vs->opt_ok[sl]) {
                            vs->opt_ok[dst] = 0; *arr_changed = 1;
                        }
                        if (vs->opt_f_ok[dst] && vs->opt_f_ok[sl]) {
                            for (uint32_t f = 0; f < 4; ++f) {
                                RangeVal nv = rv_join(vs->opt_f_elem[dst][f], vs->opt_f_elem[sl][f]);
                                if (!rv_eq(nv, vs->opt_f_elem[dst][f])) { vs->opt_f_elem[dst][f] = nv; *arr_changed = 1; }
                            }
                        } else if (vs->opt_f_ok[dst] && !vs->opt_f_ok[sl]) {
                            vs->opt_f_ok[dst] = 0; *arr_changed = 1;
                        }
                        if (vs->sf_ok[dst] && vs->sf_ok[sl]) {
                            for (uint32_t f = 0; f < 4; ++f) {
                                RangeVal nv = rv_join(vs->sf_elem[dst][f], vs->sf_elem[sl][f]);
                                if (!rv_eq(nv, vs->sf_elem[dst][f])) { vs->sf_elem[dst][f] = nv; *arr_changed = 1; }
                            }
                        } else if (vs->sf_ok[dst] && !vs->sf_ok[sl]) {
                            vs->sf_ok[dst] = 0; *arr_changed = 1;
                        }
                    }
                }
            } else {
                if (arr_ok[dst]) { arr_ok[dst] = 0; *arr_changed = 1; }
                if (arr_f_ok[dst]) { arr_f_ok[dst] = 0; *arr_changed = 1; }
                if (vs) {
                    if (vs->vec_ok[dst]) { vs->vec_ok[dst] = 0; *arr_changed = 1; }
                    if (vs->vec_f_ok[dst]) { vs->vec_f_ok[dst] = 0; *arr_changed = 1; }
                    if (vs->opt_ok[dst]) { vs->opt_ok[dst] = 0; *arr_changed = 1; }
                    if (vs->opt_f_ok[dst]) { vs->opt_f_ok[dst] = 0; *arr_changed = 1; }
                    if (vs->sf_ok[dst]) { vs->sf_ok[dst] = 0; *arr_changed = 1; }
                }
            }
        }
        break;
    }
    case MIR_OP_STORE:
    case MIR_OP_REINIT: {
        int b_ok = (!in->has_src_path || path_bounds_proved(e, fn, &in->src_path)) &&
                   (!in->has_dst_path || path_bounds_proved(e, fn, &in->dst_path));
        if (stamp_mode && b_ok && ((in->has_src_path && in->src_path.proj_count > 0) ||
                                   (in->has_dst_path && in->dst_path.proj_count > 0))) {
            in->proof_flags |= MIR_INSN_OPT_TRAP_FREE;
        }
        if (in->has_dst_path && in->dst_path.root_local < fn->local_count) {
            uint32_t dl = in->dst_path.root_local;
            RangeVal sv = in->has_src_path ? eval_path(e, mod, fn, &in->src_path, arr_elem, arr_ok, arr_f_elem, arr_f_ok) : rv_top();
            if (in->dst_path.proj_count == 0) {
                CmpDef sc = (in->has_src_path && in->src_path.proj_count == 0 &&
                             in->src_path.root_local < fn->local_count) ? e->cmps[in->src_path.root_local] : (CmpDef){0};
                uint32_t sl = (in->has_src_path && in->src_path.proj_count == 0) ? in->src_path.root_local : MIR_NO_LOCAL;
                /* Preserve REL_DIFF(a, b, dl) when dl is clamped downward (new_sv <= old_dl). */
                RangeVal old_dl = e->vals[dl];
                RelFact saved_diff[8];
                uint32_t saved_dc = 0;
                if (sv.kind == RV_RANGE && old_dl.kind == RV_RANGE &&
                    sv.is_unsigned == old_dl.is_unsigned &&
                    (sv.is_unsigned ? (sv.hi <= old_dl.lo) : ((i128)sv.hi <= (i128)old_dl.lo))) {
                    for (uint32_t i = 0; i < e->rel_count && saved_dc < 8; ++i) {
                        if (e->rels[i].kind == REL_DIFF && e->rels[i].c == dl &&
                            e->rels[i].a != dl && e->rels[i].b != dl)
                            saved_diff[saved_dc++] = e->rels[i];
                    }
                }
                rel_kill_local(e, dl);
                e->vals[dl] = sv;
                for (uint32_t i = 0; i < saved_dc; ++i)
                    rel_add(e, REL_DIFF, saved_diff[i].a, saved_diff[i].b, dl);
                if (sl != MIR_NO_LOCAL && sl != dl && sl < fn->local_count) {
                    rel_add(e, REL_EQ, dl, sl, 0);
                    e->cmps[dl] = sc;
                    uint32_t rc = e->rel_count;
                    for (uint32_t i = 0; i < rc; ++i) {
                        RelFact r = e->rels[i];
                        if (r.kind == REL_DIFF) {
                            if (r.c == sl) rel_add(e, REL_DIFF, r.a, r.b, dl);
                            continue;
                        }
                        if (r.a == sl && r.b != dl) rel_add(e, (RelKind)r.kind, dl, r.b, 0);
                        if (r.b == sl && r.a != dl) rel_add(e, (RelKind)r.kind, r.a, dl, 0);
                    }
                }
                if (sl != dl) {
                    int bad_src = (sl == MIR_NO_LOCAL || sl >= fn->local_count);
                    if (arr_ok[dl] && (bad_src || !arr_ok[sl])) {
                        arr_ok[dl] = 0; *arr_changed = 1;
                    } else if (!bad_src && arr_ok[dl] && arr_ok[sl]) {
                        RangeVal nv = rv_join(arr_elem[dl], arr_elem[sl]);
                        if (!rv_eq(nv, arr_elem[dl])) { arr_elem[dl] = nv; *arr_changed = 1; }
                    }
                    if (arr_f_ok[dl] && (bad_src || !arr_f_ok[sl])) {
                        arr_f_ok[dl] = 0; *arr_changed = 1;
                    } else if (!bad_src && arr_f_ok[dl] && arr_f_ok[sl]) {
                        for (uint32_t f = 0; f < 4; ++f) {
                            RangeVal nv = rv_join(arr_f_elem[dl][f], arr_f_elem[sl][f]);
                            if (!rv_eq(nv, arr_f_elem[dl][f])) { arr_f_elem[dl][f] = nv; *arr_changed = 1; }
                        }
                    }
                    if (vs) {
                        if (vs->vec_ok[dl] && (bad_src || !vs->vec_ok[sl])) {
                            vs->vec_ok[dl] = 0; *arr_changed = 1;
                        } else if (!bad_src && vs->vec_ok[dl] && vs->vec_ok[sl]) {
                            RangeVal nv = rv_join(vs->vec_elem[dl], vs->vec_elem[sl]);
                            if (!rv_eq(nv, vs->vec_elem[dl])) { vs->vec_elem[dl] = nv; *arr_changed = 1; }
                        }
                        if (vs->vec_f_ok[dl] && (bad_src || !vs->vec_f_ok[sl])) {
                            vs->vec_f_ok[dl] = 0; *arr_changed = 1;
                        } else if (!bad_src && vs->vec_f_ok[dl] && vs->vec_f_ok[sl]) {
                            for (uint32_t f = 0; f < 4; ++f) {
                                RangeVal nv = rv_join(vs->vec_f_elem[dl][f], vs->vec_f_elem[sl][f]);
                                if (!rv_eq(nv, vs->vec_f_elem[dl][f])) { vs->vec_f_elem[dl][f] = nv; *arr_changed = 1; }
                            }
                        }
                        if (vs->opt_ok[dl] && (bad_src || !vs->opt_ok[sl])) {
                            vs->opt_ok[dl] = 0; *arr_changed = 1;
                        } else if (!bad_src && vs->opt_ok[dl] && vs->opt_ok[sl]) {
                            RangeVal nv = rv_join(vs->opt_elem[dl], vs->opt_elem[sl]);
                            if (!rv_eq(nv, vs->opt_elem[dl])) { vs->opt_elem[dl] = nv; *arr_changed = 1; }
                        }
                        if (vs->opt_f_ok[dl] && (bad_src || !vs->opt_f_ok[sl])) {
                            vs->opt_f_ok[dl] = 0; *arr_changed = 1;
                        } else if (!bad_src && vs->opt_f_ok[dl] && vs->opt_f_ok[sl]) {
                            for (uint32_t f = 0; f < 4; ++f) {
                                RangeVal nv = rv_join(vs->opt_f_elem[dl][f], vs->opt_f_elem[sl][f]);
                                if (!rv_eq(nv, vs->opt_f_elem[dl][f])) { vs->opt_f_elem[dl][f] = nv; *arr_changed = 1; }
                            }
                        }
                        if (vs->sf_ok[dl] && (bad_src || !vs->sf_ok[sl])) {
                            vs->sf_ok[dl] = 0; *arr_changed = 1;
                        } else if (!bad_src && vs->sf_ok[dl] && vs->sf_ok[sl]) {
                            for (uint32_t f = 0; f < 4; ++f) {
                                RangeVal nv = rv_join(vs->sf_elem[dl][f], vs->sf_elem[sl][f]);
                                if (!rv_eq(nv, vs->sf_elem[dl][f])) { vs->sf_elem[dl][f] = nv; *arr_changed = 1; }
                            }
                        }
                    }
                }
            } else if (in->dst_path.proj_count == 1 && in->dst_path.projs &&
                       in->dst_path.projs[0].kind == MIR_PROJ_INDEX && arr_ok[dl]) {
                RangeVal nv = rv_join(arr_elem[dl], sv);
                if (!rv_eq(nv, arr_elem[dl])) { arr_elem[dl] = nv; *arr_changed = 1; }
            } else if (in->dst_path.proj_count == 2 && in->dst_path.projs &&
                       in->dst_path.projs[0].kind == MIR_PROJ_INDEX &&
                       in->dst_path.projs[1].kind == MIR_PROJ_FIELD &&
                       in->dst_path.projs[1].field_index < 4 && arr_f_ok[dl]) {
                uint32_t fi = in->dst_path.projs[1].field_index;
                RangeVal nv = rv_join(arr_f_elem[dl][fi], sv);
                if (!rv_eq(nv, arr_f_elem[dl][fi])) { arr_f_elem[dl][fi] = nv; *arr_changed = 1; }
            }
        }
        break;
    }
    case MIR_OP_CHECKED_BINOP:
    case MIR_OP_WRAP_BINOP: {
        int b_ok = (!in->has_src_path || path_bounds_proved(e, fn, &in->src_path)) &&
                   (!in->has_src2_path || path_bounds_proved(e, fn, &in->src2_path));
        RangeVal out = rv_top();
        int op_ok = binop_is_trap_free(e, mod, fn, in, arr_elem, arr_ok, arr_f_elem, arr_f_ok, &out);
        if (stamp_mode && b_ok && op_ok) in->proof_flags |= MIR_INSN_OPT_TRAP_FREE;
        if (dst < fn->local_count) {
            uint32_t a = (in->has_src_path && in->src_path.proj_count == 0) ? in->src_path.root_local : MIR_NO_LOCAL;
            uint32_t b = (in->has_src2_path && in->src2_path.proj_count == 0) ? in->src2_path.root_local : MIR_NO_LOCAL;
            /* Capture diff relation BEFORE killing dst (safe when dst != a && dst != b). */
            int add_diff = (in->op == MIR_OP_CHECKED_BINOP && in->sub_op == MIR_BIN_SUB &&
                            a != MIR_NO_LOCAL && b != MIR_NO_LOCAL && a != dst && b != dst &&
                            op_ok && a < fn->local_count && b < fn->local_count &&
                            rv_ge_zero(e->vals[b]) && rv_ge_zero(e->vals[a]));
            rel_kill_local(e, dst);
            e->vals[dst] = out;
            if (add_diff) rel_add(e, REL_DIFF, a, b, dst);
        }
        break;
    }
    case MIR_OP_UNOP:
        if (dst < fn->local_count) {
            uint32_t sl = (in->has_src_path && in->src_path.proj_count == 0) ? in->src_path.root_local : MIR_NO_LOCAL;
            RangeVal sv = in->has_src_path ? eval_path(e, mod, fn, &in->src_path, arr_elem, arr_ok, arr_f_elem, arr_f_ok) : rv_top();
            rel_kill_local(e, dst);
            if (in->sub_op == MIR_UN_NOT && sl != MIR_NO_LOCAL && sl != dst) {
                e->cmps[dst] = (CmpDef){ .valid = 1, .is_not = 1, .inner = sl };
                e->vals[dst] = rv_make(0, 1);
            } else if (in->sub_op == MIR_UN_NEG && sv.kind == RV_RANGE && !sv.is_unsigned &&
                       (i128)sv.lo > ro_min_i128() && (i128)sv.hi > ro_min_i128()) {
                e->vals[dst] = rv_clamp_to_type(rv_make_s(-(i128)sv.hi, -(i128)sv.lo), fn->locals[dst].type);
            } else {
                e->vals[dst] = rv_type_top(fn->locals[dst].type);
            }
        }
        break;
    case MIR_OP_CMP:
        if (dst < fn->local_count && in->has_src_path && in->has_src2_path) {
            uint32_t a = in->src_path.proj_count == 0 ? in->src_path.root_local : MIR_NO_LOCAL;
            uint32_t b = in->src2_path.proj_count == 0 ? in->src2_path.root_local : MIR_NO_LOCAL;
            rel_kill_local(e, dst);
            e->vals[dst] = rv_make(0, 1);
            if (a != MIR_NO_LOCAL && b != MIR_NO_LOCAL && a != dst && b != dst && a < fn->local_count) {
                int sgn = 0; unsigned bits = 0; u128 tmin = 0, tmax = 0;
                if (int_type_bounds(fn->locals[a].type, &sgn, &bits, &tmin, &tmax)) {
                    e->cmps[dst] = (CmpDef){
                        .valid = 1, .sub_op = (uint8_t)in->sub_op,
                        .is_signed = (uint8_t)sgn, .lhs = a, .rhs = b
                    };
                }
            }
        }
        break;
    case MIR_OP_CAST: {
        int b_ok = !in->has_src_path || path_bounds_proved(e, fn, &in->src_path);
        RangeVal out = rv_top();
        int c_ok = cast_is_trap_free(e, mod, fn, in, arr_elem, arr_ok, arr_f_elem, arr_f_ok, &out);
        if (stamp_mode && b_ok && c_ok && in->int_imm == MIR_CAST_CHECKED)
            in->proof_flags |= MIR_INSN_OPT_TRAP_FREE;
        if (dst < fn->local_count) {
            uint32_t sl = (in->has_src_path && in->src_path.proj_count == 0) ? in->src_path.root_local : MIR_NO_LOCAL;
            rel_kill_local(e, dst);
            e->vals[dst] = out;
            if (c_ok && sl != MIR_NO_LOCAL && sl != dst) rel_add(e, REL_EQ, dst, sl, 0);
        }
        break;
    }
    case MIR_OP_VEC_NEW:
    case MIR_OP_VEC_RESERVE:
    case MIR_OP_VEC_CAPACITY:
    case MIR_OP_END_SCOPE:
    case MIR_OP_LOOP_INDEX:
        break;
    case MIR_OP_VEC_PUSH:
        if (vs && in->has_dst_path && in->dst_path.root_local < fn->local_count) {
            uint32_t vl = in->dst_path.root_local;
            if (in->dst_path.proj_count == 0 && in->has_src_path &&
                in->src_path.proj_count == 0 && in->src_path.root_local < fn->local_count) {
                uint32_t sl = in->src_path.root_local;
                if (vs->vec_ok[vl]) {
                    RangeVal nv = rv_join(vs->vec_elem[vl], e->vals[sl]);
                    if (!rv_eq(nv, vs->vec_elem[vl])) { vs->vec_elem[vl] = nv; *arr_changed = 1; }
                }
                if (vs->vec_f_ok[vl]) {
                    if (vs->sf_ok[sl]) {
                        for (uint32_t f = 0; f < 4; ++f) {
                            RangeVal nv = rv_join(vs->vec_f_elem[vl][f], vs->sf_elem[sl][f]);
                            if (!rv_eq(nv, vs->vec_f_elem[vl][f])) { vs->vec_f_elem[vl][f] = nv; *arr_changed = 1; }
                        }
                    } else {
                        vs->vec_f_ok[vl] = 0; *arr_changed = 1;
                    }
                }
            } else {
                if (vs->vec_ok[vl]) { vs->vec_ok[vl] = 0; *arr_changed = 1; }
                if (vs->vec_f_ok[vl]) { vs->vec_f_ok[vl] = 0; *arr_changed = 1; }
            }
        }
        break;
    case MIR_OP_ENUM_PAYLOAD:
        if (dst < fn->local_count) {
            rel_kill_local(e, dst);
            e->vals[dst] = rv_type_top(fn->locals[dst].type);
            if (vs && in->has_src_path && in->src_path.proj_count == 0 &&
                in->src_path.root_local < fn->local_count && in->variant_index == 1 &&
                fn->locals[in->src_path.root_local].type &&
                fn->locals[in->src_path.root_local].type->kind == MIR_TY_OPTION) {
                uint32_t sl = in->src_path.root_local;
                if (vs->opt_ok[sl] && vs->opt_elem[sl].kind == RV_RANGE) {
                    e->vals[dst] = vs->opt_elem[sl];
                    if (vs->scalar_assume_ok[dst]) {
                        RangeVal nv = rv_join(vs->scalar_assume[dst], vs->opt_elem[sl]);
                        if (!rv_eq(nv, vs->scalar_assume[dst])) { vs->scalar_assume[dst] = nv; *arr_changed = 1; }
                    }
                } else if (vs->scalar_assume_ok[dst]) {
                    vs->scalar_assume_ok[dst] = 0; *arr_changed = 1;
                }
                if (vs->opt_f_ok[sl] && vs->sf_ok[dst]) {
                    for (uint32_t f = 0; f < 4; ++f) {
                        RangeVal nv = rv_join(vs->sf_elem[dst][f], vs->opt_f_elem[sl][f]);
                        if (!rv_eq(nv, vs->sf_elem[dst][f])) { vs->sf_elem[dst][f] = nv; *arr_changed = 1; }
                    }
                } else if (vs->sf_ok[dst]) {
                    vs->sf_ok[dst] = 0; *arr_changed = 1;
                }
            }
        }
        break;
    case MIR_OP_CALL:
    case MIR_OP_CALL_INDIRECT:
    case MIR_OP_BOX_LAMBDA_CALL: {
        int handled = 0;
        if (in->op == MIR_OP_CALL && vs && dst < fn->local_count && in->arg_count == 1 &&
            in->args[0].path.proj_count == 0 && in->args[0].path.root_local < fn->local_count &&
            is_authentic_vec_pop(mod, in->callee_name)) {
            uint32_t vl = in->args[0].path.root_local;
            if (vs->vec_ok[vl] && vs->opt_ok[dst]) {
                RangeVal nv = rv_join(vs->opt_elem[dst], vs->vec_elem[vl]);
                if (!rv_eq(nv, vs->opt_elem[dst])) { vs->opt_elem[dst] = nv; *arr_changed = 1; }
                handled = 1;
            } else if (vs->opt_ok[dst]) {
                vs->opt_ok[dst] = 0; *arr_changed = 1;
            }
            if (vs->vec_f_ok[vl] && vs->opt_f_ok[dst]) {
                for (uint32_t f = 0; f < 4; ++f) {
                    RangeVal nv = rv_join(vs->opt_f_elem[dst][f], vs->vec_f_elem[vl][f]);
                    if (!rv_eq(nv, vs->opt_f_elem[dst][f])) { vs->opt_f_elem[dst][f] = nv; *arr_changed = 1; }
                }
                handled = 1;
            } else if (vs->opt_f_ok[dst]) {
                vs->opt_f_ok[dst] = 0; *arr_changed = 1;
            }
        }
        if (dst < fn->local_count) {
            rel_kill_local(e, dst);
            e->vals[dst] = rv_type_top(fn->locals[dst].type);
            if (!handled && in->op == MIR_OP_CALL) {
                RangeVal sc = rv_top(), fs[4] = {0};
                int rk = eval_leaf_call(mod, fn, e, in, arr_elem, arr_ok, arr_f_elem, arr_f_ok, &sc, fs);
                if (rk == 1) {
                    e->vals[dst] = sc;
                } else if (rk == 2 && vs && vs->sf_ok[dst]) {
                    for (uint32_t f = 0; f < 4; ++f) {
                        RangeVal nv = rv_join(vs->sf_elem[dst][f], fs[f]);
                        if (!rv_eq(nv, vs->sf_elem[dst][f])) { vs->sf_elem[dst][f] = nv; *arr_changed = 1; }
                    }
                    handled = 1;
                }
            }
            if (!handled && vs) {
                if (vs->sf_ok[dst]) { vs->sf_ok[dst] = 0; *arr_changed = 1; }
                if (vs->opt_ok[dst]) { vs->opt_ok[dst] = 0; *arr_changed = 1; }
                if (vs->opt_f_ok[dst]) { vs->opt_f_ok[dst] = 0; *arr_changed = 1; }
            }
        }
        for (uint32_t k = 0; k < in->arg_count; ++k) {
            const MirCallArg *ca = &in->args[k];
            if ((ca->mode == MIR_MODE_MUT || ca->mode == MIR_MODE_OUT || ca->mode == MIR_MODE_TAKE) &&
                ca->path.root_local < fn->local_count) {
                rel_kill_local(e, ca->path.root_local);
                e->vals[ca->path.root_local] = rv_type_top(fn->locals[ca->path.root_local].type);
            }
        }
        break;
    }
    default:
        if (dst < fn->local_count) {
            rel_kill_local(e, dst);
            e->vals[dst] = rv_type_top(fn->locals[dst].type);
            if (arr_ok[dst]) { arr_ok[dst] = 0; *arr_changed = 1; }
            if (arr_f_ok[dst]) { arr_f_ok[dst] = 0; *arr_changed = 1; }
            if (vs) {
                if (vs->vec_ok[dst]) { vs->vec_ok[dst] = 0; *arr_changed = 1; }
                if (vs->vec_f_ok[dst]) { vs->vec_f_ok[dst] = 0; *arr_changed = 1; }
                if (vs->opt_ok[dst]) { vs->opt_ok[dst] = 0; *arr_changed = 1; }
                if (vs->opt_f_ok[dst]) { vs->opt_f_ok[dst] = 0; *arr_changed = 1; }
                if (vs->sf_ok[dst]) { vs->sf_ok[dst] = 0; *arr_changed = 1; }
            }
        }
        if (in->has_dst_path && in->dst_path.root_local < fn->local_count && in->dst_path.proj_count == 0) {
            uint32_t dl = in->dst_path.root_local;
            rel_kill_local(e, dl);
            e->vals[dl] = rv_type_top(fn->locals[dl].type);
            if (arr_ok[dl]) { arr_ok[dl] = 0; *arr_changed = 1; }
            if (arr_f_ok[dl]) { arr_f_ok[dl] = 0; *arr_changed = 1; }
            if (vs) {
                if (vs->vec_ok[dl]) { vs->vec_ok[dl] = 0; *arr_changed = 1; }
                if (vs->vec_f_ok[dl]) { vs->vec_f_ok[dl] = 0; *arr_changed = 1; }
                if (vs->opt_ok[dl]) { vs->opt_ok[dl] = 0; *arr_changed = 1; }
                if (vs->opt_f_ok[dl]) { vs->opt_f_ok[dl] = 0; *arr_changed = 1; }
                if (vs->sf_ok[dl]) { vs->sf_ok[dl] = 0; *arr_changed = 1; }
            }
        }
        break;
    }
}

typedef struct ScInfo {
    uint8_t valid;
    uint8_t is_and; /* 0 = || (false edge => p_rhs & !c_rhs), 1 = && (true edge => p_rhs & c_rhs) */
    uint32_t p_rhs;
    uint32_t c_rhs;
} ScInfo;

/* Returns 1 if block writes a known const_bool (0/1) to target_local and never overwrites it after.
 * Sets *out_src_local to the assigned local if it is a copy/store from a plain local (not const_bool). */
static int block_tail_assign_bool(const MirBlock *blk, uint32_t target_local,
                                  int *out_is_const, int *out_const_val, uint32_t *out_src_local) {
    *out_is_const = 0;
    *out_const_val = 0;
    *out_src_local = MIR_NO_LOCAL;
    int last_idx = -1;
    for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
        const MirInst *in = &blk->insts[ii];
        if (in->dst_local == target_local ||
            (in->has_dst_path && in->dst_path.proj_count == 0 && in->dst_path.root_local == target_local))
            last_idx = (int)ii;
    }
    if (last_idx < 0) return 0;
    const MirInst *in = &blk->insts[last_idx];
    if (in->op == MIR_OP_CONST_BOOL && in->dst_local == target_local) {
        *out_is_const = 1;
        *out_const_val = in->int_imm ? 1 : 0;
        return 1;
    }
    if ((in->op == MIR_OP_STORE || in->op == MIR_OP_COPY || in->op == MIR_OP_MOVE) &&
        in->has_src_path && in->src_path.proj_count == 0) {
        uint32_t sl = in->src_path.root_local;
        /* Check if sl was assigned a CONST_BOOL right before without intervening overwrite. */
        int src_def = -1;
        for (int jj = last_idx - 1; jj >= 0; --jj) {
            const MirInst *pj = &blk->insts[jj];
            if (pj->dst_local == sl ||
                (pj->has_dst_path && pj->dst_path.proj_count == 0 && pj->dst_path.root_local == sl)) {
                src_def = jj;
                break;
            }
        }
        if (src_def >= 0 && blk->insts[src_def].op == MIR_OP_CONST_BOOL) {
            *out_is_const = 1;
            *out_const_val = blk->insts[src_def].int_imm ? 1 : 0;
            return 1;
        }
        /* Ensure sl is not overwritten after last_idx. */
        for (uint32_t jj = (uint32_t)last_idx + 1; jj < blk->inst_count; ++jj) {
            const MirInst *pj = &blk->insts[jj];
            if (pj->dst_local == sl ||
                (pj->has_dst_path && pj->dst_path.proj_count == 0 && pj->dst_path.root_local == sl))
                return 0;
        }
        *out_src_local = sl;
        return 1;
    }
    return 0;
}

static void build_sc_info(const MirFunc *fn, ScInfo *sc) {
    uint32_t bc = fn->block_count;
    uint32_t *pred_cnt = calloc(bc, sizeof(uint32_t));
    uint32_t *pred0 = calloc(bc, sizeof(uint32_t));
    uint32_t *pred1 = calloc(bc, sizeof(uint32_t));
    if (!pred_cnt || !pred0 || !pred1) { free(pred_cnt); free(pred0); free(pred1); return; }
    for (uint32_t bi = 0; bi < bc; ++bi) {
        const MirTerm *tm = &fn->blocks[bi].term;
        uint32_t tgts[2];
        uint32_t nt = 0;
        if (tm->kind == MIR_TERM_BR && tm->target < bc) tgts[nt++] = tm->target;
        else if (tm->kind == MIR_TERM_COND_BR) {
            if (tm->target < bc) tgts[nt++] = tm->target;
            if (tm->else_target < bc) tgts[nt++] = tm->else_target;
        }
        for (uint32_t k = 0; k < nt; ++k) {
            uint32_t t = tgts[k];
            if (pred_cnt[t] == 0) pred0[t] = bi;
            else if (pred_cnt[t] == 1) pred1[t] = bi;
            pred_cnt[t]++;
        }
    }
    for (uint32_t bi = 0; bi < bc; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        if (blk->inst_count != 0 || blk->term.kind != MIR_TERM_COND_BR || pred_cnt[bi] != 2) continue;
        uint32_t cond = blk->term.cond_local;
        uint32_t pa = pred0[bi], pb = pred1[bi];
        if (fn->blocks[pa].term.kind != MIR_TERM_BR || fn->blocks[pa].term.target != bi) continue;
        if (fn->blocks[pb].term.kind != MIR_TERM_BR || fn->blocks[pb].term.target != bi) continue;
        int ca = 0, va = 0, cb = 0, vb = 0;
        uint32_t sa = MIR_NO_LOCAL, sb = MIR_NO_LOCAL;
        if (!block_tail_assign_bool(&fn->blocks[pa], cond, &ca, &va, &sa) ||
            !block_tail_assign_bool(&fn->blocks[pb], cond, &cb, &vb, &sb)) continue;
        if (ca && !cb && sb != MIR_NO_LOCAL) {
            sc[bi] = (ScInfo){ .valid = 1, .is_and = (uint8_t)(va == 0), .p_rhs = pb, .c_rhs = sb };
        } else if (cb && !ca && sa != MIR_NO_LOCAL) {
            sc[bi] = (ScInfo){ .valid = 1, .is_and = (uint8_t)(vb == 0), .p_rhs = pa, .c_rhs = sa };
        }
    }
    free(pred_cnt); free(pred0); free(pred1);
}

static void opt_func(const MirModule *mod, MirFunc *fn) {
    if (!fn || fn->is_extern || fn->assurance.is_draft || fn->assurance.is_spec_fn ||
        fn->assurance.is_proof_fn || fn->block_count == 0 || fn->local_count == 0 ||
        fn->local_count > RO_MAX_LOCALS)
        return;

    uint32_t lc = fn->local_count;
    uint32_t bc = fn->block_count;

    uint8_t *arr_ok = calloc(lc, 1);
    RangeVal *arr_elem = calloc(lc, sizeof(RangeVal));
    uint8_t *arr_f_ok = calloc(lc, 1);
    RangeVal (*arr_f_elem)[4] = calloc(lc, sizeof(*arr_f_elem));
    uint8_t *vec_ok = calloc(lc, 1);
    RangeVal *vec_elem = calloc(lc, sizeof(RangeVal));
    uint8_t *vec_f_ok = calloc(lc, 1);
    RangeVal (*vec_f_elem)[4] = calloc(lc, sizeof(*vec_f_elem));
    uint8_t *opt_ok = calloc(lc, 1);
    RangeVal *opt_elem = calloc(lc, sizeof(RangeVal));
    uint8_t *opt_f_ok = calloc(lc, 1);
    RangeVal (*opt_f_elem)[4] = calloc(lc, sizeof(*opt_f_elem));
    uint8_t *sf_ok = calloc(lc, 1);
    RangeVal (*sf_elem)[4] = calloc(lc, sizeof(*sf_elem));
    uint8_t *sc_ass_ok = calloc(lc, 1);
    RangeVal *sc_ass = calloc(lc, sizeof(RangeVal));
    if (!arr_ok || !arr_elem || !arr_f_ok || !arr_f_elem || !vec_ok || !vec_elem ||
        !vec_f_ok || !vec_f_elem || !opt_ok || !opt_elem || !opt_f_ok || !opt_f_elem ||
        !sf_ok || !sf_elem || !sc_ass_ok || !sc_ass) {
        free(arr_ok); free(arr_elem); free(arr_f_ok); free(arr_f_elem);
        free(vec_ok); free(vec_elem); free(vec_f_ok); free(vec_f_elem);
        free(opt_ok); free(opt_elem); free(opt_f_ok); free(opt_f_elem);
        free(sf_ok); free(sf_elem); free(sc_ass_ok); free(sc_ass);
        return;
    }
    VecOptState vs = {
        .vec_ok = vec_ok, .vec_elem = vec_elem, .vec_f_ok = vec_f_ok, .vec_f_elem = vec_f_elem,
        .opt_ok = opt_ok, .opt_elem = opt_elem, .opt_f_ok = opt_f_ok, .opt_f_elem = opt_f_elem,
        .sf_ok = sf_ok, .sf_elem = sf_elem, .scalar_assume_ok = sc_ass_ok, .scalar_assume = sc_ass
    };

    for (uint32_t l = 0; l < lc; ++l) {
        const MirType *ty = fn->locals[l].type;
        if (!ty || fn->locals[l].is_global || fn->locals[l].is_param) continue;
        int sgn = 0; unsigned bits = 0; u128 tmin = 0, tmax = 0;
        uint32_t fc = 0;
        if (ty->kind == MIR_TY_ARRAY) {
            if (int_type_bounds(ty->inner, &sgn, &bits, &tmin, &tmax)) {
                arr_ok[l] = 1; arr_elem[l] = rv_bot();
            } else if (is_struct_int4(mod, ty->inner, &fc)) {
                arr_f_ok[l] = 1;
                for (uint32_t f = 0; f < 4; ++f) arr_f_elem[l][f] = rv_bot();
            }
        } else if (ty->kind == MIR_TY_VEC) {
            if (int_type_bounds(ty->inner, &sgn, &bits, &tmin, &tmax)) {
                vec_ok[l] = 1; vec_elem[l] = rv_bot();
            } else if (is_struct_int4(mod, ty->inner, &fc)) {
                vec_f_ok[l] = 1;
                for (uint32_t f = 0; f < 4; ++f) vec_f_elem[l][f] = rv_bot();
            }
        } else if (ty->kind == MIR_TY_OPTION) {
            if (int_type_bounds(ty->inner, &sgn, &bits, &tmin, &tmax)) {
                opt_ok[l] = 1; opt_elem[l] = rv_bot();
            } else if (is_struct_int4(mod, ty->inner, &fc)) {
                opt_f_ok[l] = 1;
                for (uint32_t f = 0; f < 4; ++f) opt_f_elem[l][f] = rv_bot();
            }
        } else if (is_struct_int4(mod, ty, &fc)) {
            sf_ok[l] = 1;
            for (uint32_t f = 0; f < 4; ++f) sf_elem[l][f] = rv_bot();
        } else if (int_type_bounds(ty, &sgn, &bits, &tmin, &tmax)) {
            sc_ass_ok[l] = 1; sc_ass[l] = rv_bot();
        }
    }

    /* Mark any local array whose address escapes or is mutated outside simple index stores. */
    for (uint32_t bi = 0; bi < bc; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->op == MIR_OP_LOAN_MUT || in->op == MIR_OP_LOAN_READ ||
                in->op == MIR_OP_SUBVIEW || in->op == MIR_OP_MUT_PAIR ||
                in->op == MIR_OP_SLICE_SUB || in->op == MIR_OP_SLICE_SPLIT ||
                in->op == MIR_OP_SLICE_FILL || in->op == MIR_OP_SLICE_SORT ||
                in->op == MIR_OP_SLICE_COPY || in->op == MIR_OP_ATOMIC_LOAD ||
                in->op == MIR_OP_ATOMIC_STORE || in->op == MIR_OP_ATOMIC_CAS ||
                in->op == MIR_OP_ATOMIC_RMW || in->op == MIR_OP_FIELD_MOVE ||
                in->op == MIR_OP_SIMD_STORE || in->op == MIR_OP_SIMD_MASKED_STORE ||
                in->op == MIR_OP_SIMD_SCATTER ||
                (in->op == MIR_OP_CAST && in->cast_type && in->cast_type->kind == MIR_TY_RAW_PTR)) {
                if (in->has_src_path && in->src_path.root_local < lc) {
                    arr_ok[in->src_path.root_local] = 0;
                    arr_f_ok[in->src_path.root_local] = 0;
                    vec_ok[in->src_path.root_local] = 0;
                    vec_f_ok[in->src_path.root_local] = 0;
                    sf_ok[in->src_path.root_local] = 0;
                }
                if (in->has_dst_path && in->dst_path.root_local < lc) {
                    arr_ok[in->dst_path.root_local] = 0;
                    arr_f_ok[in->dst_path.root_local] = 0;
                    vec_ok[in->dst_path.root_local] = 0;
                    vec_f_ok[in->dst_path.root_local] = 0;
                    sf_ok[in->dst_path.root_local] = 0;
                }
            }
            if ((in->op == MIR_OP_CALL || in->op == MIR_OP_CALL_INDIRECT || in->op == MIR_OP_TASK_SPAWN)) {
                int is_pop = (in->op == MIR_OP_CALL && in->arg_count == 1 &&
                              in->args[0].path.proj_count == 0 && is_authentic_vec_pop(mod, in->callee_name));
                for (uint32_t k = 0; k < in->arg_count; ++k) {
                    const MirCallArg *ca = &in->args[k];
                    if (ca->path.root_local < lc &&
                        (ca->mode == MIR_MODE_MUT || ca->mode == MIR_MODE_OUT || ca->mode == MIR_MODE_TAKE)) {
                        arr_ok[ca->path.root_local] = 0;
                        arr_f_ok[ca->path.root_local] = 0;
                        if (!is_pop) {
                            vec_ok[ca->path.root_local] = 0;
                            vec_f_ok[ca->path.root_local] = 0;
                        }
                        sf_ok[ca->path.root_local] = 0;
                    }
                }
            }
            if (in->op == MIR_OP_VEC_EDIT && in->has_dst_path && in->dst_path.root_local < lc) {
                vec_ok[in->dst_path.root_local] = 0;
                vec_f_ok[in->dst_path.root_local] = 0;
            }
            if ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) && in->has_dst_path &&
                in->dst_path.root_local < lc && in->dst_path.proj_count > 0) {
                vec_ok[in->dst_path.root_local] = 0;
                vec_f_ok[in->dst_path.root_local] = 0;
                sf_ok[in->dst_path.root_local] = 0;
                opt_ok[in->dst_path.root_local] = 0;
                opt_f_ok[in->dst_path.root_local] = 0;
            }
            if (in->op == MIR_OP_ENUM_CONSTRUCT && in->dst_local < lc) {
                opt_ok[in->dst_local] = 0;
                opt_f_ok[in->dst_local] = 0;
            }
            if (in->op != MIR_OP_ENUM_PAYLOAD && in->op != MIR_OP_END_SCOPE && in->dst_local < lc) {
                sc_ass_ok[in->dst_local] = 0;
            }
            if ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) && in->has_dst_path &&
                in->dst_path.root_local < lc && in->dst_path.proj_count == 0) {
                sc_ass_ok[in->dst_path.root_local] = 0;
            }
            if ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) && in->has_dst_path &&
                in->dst_path.root_local < lc && in->dst_path.proj_count == 0 &&
                in->op == MIR_OP_REINIT) {
                if (!in->has_src_path || in->src_path.root_local >= lc || !arr_ok[in->src_path.root_local])
                    arr_ok[in->dst_path.root_local] = 0;
                if (!in->has_src_path || in->src_path.root_local >= lc || !arr_f_ok[in->src_path.root_local])
                    arr_f_ok[in->dst_path.root_local] = 0;
            }
            if ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) && in->has_dst_path &&
                in->dst_path.root_local < lc) {
                if (in->dst_path.proj_count > 1) arr_ok[in->dst_path.root_local] = 0;
                if (in->dst_path.proj_count == 1 || in->dst_path.proj_count > 2 ||
                    (in->dst_path.proj_count == 2 && in->dst_path.projs &&
                     (in->dst_path.projs[0].kind != MIR_PROJ_INDEX ||
                      in->dst_path.projs[1].kind != MIR_PROJ_FIELD ||
                      in->dst_path.projs[1].field_index >= 4)))
                    arr_f_ok[in->dst_path.root_local] = 0;
            }
        }
    }

    Env *in_envs = calloc(bc, sizeof(Env));
    ScInfo *sc_info = calloc(bc, sizeof(ScInfo));
    RangeVal *val_pool = calloc((size_t)(bc + 2) * lc, sizeof(RangeVal));
    CmpDef *cmp_pool = calloc((size_t)(bc + 2) * lc, sizeof(CmpDef));
    if (!in_envs || !sc_info || !val_pool || !cmp_pool) {
        free(arr_ok); free(arr_elem); free(arr_f_ok); free(arr_f_elem);
        free(vec_ok); free(vec_elem); free(vec_f_ok); free(vec_f_elem);
        free(opt_ok); free(opt_elem); free(opt_f_ok); free(opt_f_elem);
        free(sf_ok); free(sf_elem); free(sc_ass_ok); free(sc_ass);
        free(in_envs); free(sc_info); free(val_pool); free(cmp_pool);
        return;
    }
    build_sc_info(fn, sc_info);
    for (uint32_t bi = 0; bi < bc; ++bi) {
        in_envs[bi].local_count = lc;
        in_envs[bi].vals = val_pool + (size_t)bi * lc;
        in_envs[bi].cmps = cmp_pool + (size_t)bi * lc;
        for (uint32_t l = 0; l < lc; ++l) in_envs[bi].vals[l] = rv_bot();
    }
    Env cur = { .local_count = lc, .vals = val_pool + (size_t)bc * lc, .cmps = cmp_pool + (size_t)bc * lc };
    Env edge = { .local_count = lc, .vals = val_pool + (size_t)(bc + 1) * lc, .cmps = cmp_pool + (size_t)(bc + 1) * lc };

    in_envs[0].reachable = 1;
    for (uint32_t l = 0; l < lc; ++l)
        in_envs[0].vals[l] = rv_type_top(fn->locals[l].type);

    /* Outer loop lets arr_elem/vec_elem stabilize; fail closed if not converged. */
    int converged = 0;
    for (unsigned round = 0; round < 16; ++round) {
        int arr_changed = 0;
        for (unsigned iter = 0; iter < RO_MAX_ITERS; ++iter) {
            int changed = 0;
            for (uint32_t bi = 0; bi < bc; ++bi) {
                if (!in_envs[bi].reachable) continue;
                env_copy(&cur, &in_envs[bi]);
                MirBlock *blk = &fn->blocks[bi];
                for (uint32_t ii = 0; ii < blk->inst_count; ++ii)
                    transfer_inst(&cur, mod, fn, &blk->insts[ii], arr_elem, arr_ok, arr_f_elem, arr_f_ok, &vs, 0, &arr_changed);
                const MirTerm *tm = &blk->term;
                if (tm->kind == MIR_TERM_BR && tm->target < bc) {
                    int widen = (tm->target <= bi && iter >= 5);
                    if (env_join_into(&in_envs[tm->target], &cur, fn, widen)) changed = 1;
                } else if (tm->kind == MIR_TERM_COND_BR) {
                    if (tm->target < bc) {
                        if (sc_info[bi].valid && sc_info[bi].is_and && in_envs[sc_info[bi].p_rhs].reachable) {
                            env_copy(&edge, &in_envs[sc_info[bi].p_rhs]);
                            int tmp_chg = 0;
                            MirBlock *pb = &fn->blocks[sc_info[bi].p_rhs];
                            for (uint32_t jj = 0; jj < pb->inst_count; ++jj)
                                transfer_inst(&edge, mod, fn, &pb->insts[jj], arr_elem, arr_ok, arr_f_elem, arr_f_ok, &vs, 0, &tmp_chg);
                            apply_branch_refinement(&edge, fn, sc_info[bi].c_rhs, 1);
                        } else {
                            env_copy(&edge, &cur);
                            apply_branch_refinement(&edge, fn, tm->cond_local, 1);
                        }
                        int widen = (tm->target <= bi && iter >= 5);
                        if (env_join_into(&in_envs[tm->target], &edge, fn, widen)) changed = 1;
                    }
                    if (tm->else_target < bc) {
                        if (sc_info[bi].valid && !sc_info[bi].is_and && in_envs[sc_info[bi].p_rhs].reachable) {
                            env_copy(&edge, &in_envs[sc_info[bi].p_rhs]);
                            int tmp_chg = 0;
                            MirBlock *pb = &fn->blocks[sc_info[bi].p_rhs];
                            for (uint32_t jj = 0; jj < pb->inst_count; ++jj)
                                transfer_inst(&edge, mod, fn, &pb->insts[jj], arr_elem, arr_ok, arr_f_elem, arr_f_ok, &vs, 0, &tmp_chg);
                            apply_branch_refinement(&edge, fn, sc_info[bi].c_rhs, 0);
                        } else {
                            env_copy(&edge, &cur);
                            apply_branch_refinement(&edge, fn, tm->cond_local, 0);
                        }
                        int widen = (tm->else_target <= bi && iter >= 5);
                        if (env_join_into(&in_envs[tm->else_target], &edge, fn, widen)) changed = 1;
                    }
                }
            }
            if (!changed) break;
        }
        if (!arr_changed) { converged = 1; break; }
    }
    if (!converged) {
        memset(arr_ok, 0, lc);
        memset(arr_f_ok, 0, lc);
        memset(vec_ok, 0, lc);
        memset(vec_f_ok, 0, lc);
        memset(opt_ok, 0, lc);
        memset(opt_f_ok, 0, lc);
        memset(sf_ok, 0, lc);
        memset(sc_ass_ok, 0, lc);
    }

    /* Final read-only verification-and-stamp pass using converged envs & arr_elem. */
    for (uint32_t l = 0; l < lc; ++l) {
        if (arr_ok[l] && arr_elem[l].kind == RV_BOT) arr_ok[l] = 0;
        if (arr_ok[l] && arr_elem[l].kind == RV_RANGE) {
            const MirType *ety = fn->locals[l].type->inner;
            int sgn = 0; unsigned bits = 0; u128 tmin = 0, tmax = 0;
            if (int_type_bounds(ety, &sgn, &bits, &tmin, &tmax) &&
                rv_fits_i64_range(arr_elem[l]) &&
                rv_strictly_narrower(arr_elem[l], tmin, tmax, sgn)) {
                fn->locals[l].has_opt_elem_range = 1;
                fn->locals[l].opt_elem_lo = arr_elem[l].is_unsigned ? (int64_t)arr_elem[l].lo : (int64_t)(i128)arr_elem[l].lo;
                fn->locals[l].opt_elem_hi = arr_elem[l].is_unsigned ? (int64_t)arr_elem[l].hi : (int64_t)(i128)arr_elem[l].hi;
            }
        }
        if (arr_f_ok[l]) {
            const MirStruct *sd = mir_find_struct(mod, fn->locals[l].type->inner->name);
            uint8_t mask = 0;
            for (uint32_t f = 0; sd && f < sd->field_count && f < 4; ++f) {
                RangeVal fv = arr_f_elem[l][f];
                int sgn = 0; unsigned bits = 0; u128 tmin = 0, tmax = 0;
                if (fv.kind == RV_RANGE && int_type_bounds(sd->fields[f].type, &sgn, &bits, &tmin, &tmax) &&
                    rv_fits_i64_range(fv) && rv_strictly_narrower(fv, tmin, tmax, sgn)) {
                    mask |= (uint8_t)(1u << f);
                    fn->locals[l].opt_field_lo[f] = fv.is_unsigned ? (int64_t)fv.lo : (int64_t)(i128)fv.lo;
                    fn->locals[l].opt_field_hi[f] = fv.is_unsigned ? (int64_t)fv.hi : (int64_t)(i128)fv.hi;
                }
            }
            fn->locals[l].opt_field_range_mask = mask;
        }
        if (sc_ass_ok[l] && sc_ass[l].kind == RV_RANGE) {
            int sgn = 0; unsigned bits = 0; u128 tmin = 0, tmax = 0;
            if (int_type_bounds(fn->locals[l].type, &sgn, &bits, &tmin, &tmax) &&
                rv_fits_i64_range(sc_ass[l]) && rv_strictly_narrower(sc_ass[l], tmin, tmax, sgn)) {
                fn->locals[l].has_opt_elem_range = 1;
                fn->locals[l].opt_elem_lo = sc_ass[l].is_unsigned ? (int64_t)sc_ass[l].lo : (int64_t)(i128)sc_ass[l].lo;
                fn->locals[l].opt_elem_hi = sc_ass[l].is_unsigned ? (int64_t)sc_ass[l].hi : (int64_t)(i128)sc_ass[l].hi;
            }
        }
        if (sf_ok[l] && fn->locals[l].type && fn->locals[l].type->kind == MIR_TY_STRUCT) {
            const MirStruct *sd = mir_find_struct(mod, fn->locals[l].type->name);
            uint8_t mask = 0;
            for (uint32_t f = 0; sd && f < sd->field_count && f < 4; ++f) {
                RangeVal fv = sf_elem[l][f];
                int sgn = 0; unsigned bits = 0; u128 tmin = 0, tmax = 0;
                if (fv.kind == RV_RANGE && int_type_bounds(sd->fields[f].type, &sgn, &bits, &tmin, &tmax) &&
                    rv_fits_i64_range(fv) && rv_strictly_narrower(fv, tmin, tmax, sgn)) {
                    mask |= (uint8_t)(1u << f);
                    fn->locals[l].opt_field_lo[f] = fv.is_unsigned ? (int64_t)fv.lo : (int64_t)(i128)fv.lo;
                    fn->locals[l].opt_field_hi[f] = fv.is_unsigned ? (int64_t)fv.hi : (int64_t)(i128)fv.hi;
                }
            }
            fn->locals[l].opt_field_range_mask = mask;
        }
    }
    int dummy = 0;
    for (uint32_t bi = 0; bi < bc; ++bi) {
        if (!in_envs[bi].reachable) continue;
        env_copy(&cur, &in_envs[bi]);
        MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii)
            transfer_inst(&cur, mod, fn, &blk->insts[ii], arr_elem, arr_ok, arr_f_elem, arr_f_ok, &vs, 1, &dummy);
    }

    free(arr_ok);
    free(arr_elem);
    free(arr_f_ok);
    free(arr_f_elem);
    free(vec_ok);
    free(vec_elem);
    free(vec_f_ok);
    free(vec_f_elem);
    free(opt_ok);
    free(opt_elem);
    free(opt_f_ok);
    free(opt_f_elem);
    free(sf_ok);
    free(sf_elem);
    free(sc_ass_ok);
    free(sc_ass);
    free(in_envs);
    free(sc_info);
    free(val_pool);
    free(cmp_pool);
}

void mir_range_opt(MirModule *m) {
    if (!m || m->draft_mode) return;
    for (MirFunc *fn = m->funcs; fn; fn = fn->next) opt_func(m, fn);
}
