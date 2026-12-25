#ifndef STILL_VIR_H
#define STILL_VIR_H

#include "still/arena.h"
#include "still/mir.h"
#include <stddef.h>
#include <stdint.h>

/* =========================================================================
 * Phase 2 Custom SSA Verification IR (Vir)
 *
 * Solver-independent SSA verification IR for Whisky's typed scalar MIR subset.
 * Enforces:
 *   - Explicit math-int (QF_LIA) or fixed-width bit-vector (QF_BV) arithmetic
 *     modes with full overflow, underflow, div0, INT_MIN/-1, shift, and checked
 *     conversion obligations preserved.
 *   - Independent expected-obligation extraction directly from typed MirFunc.
 *   - Semantic manifest binding (oid, op, sub_op, width/signedness, operands,
 *     path condition, state digest, predicate, permitted assumptions, mir_sha256).
 *   - Strict fail-closed timeout/unknown handling (never treated as verified).
 * ========================================================================= */

typedef enum {
    VIR_ARITH_BV = 0,
    VIR_ARITH_MATH_INT = 1
} VirArithMode;

typedef enum {
    VIR_OB_OVERFLOW = 0,
    VIR_OB_UNDERFLOW,
    VIR_OB_DIV0,
    VIR_OB_INT_MIN_DIV,
    VIR_OB_SHIFT_OOB,
    VIR_OB_CAST_RANGE,
    VIR_OB_ENSURES,
    VIR_OB_FAULT_ENSURES,
    VIR_OB_REQUIRES,
    VIR_OB_INV_INIT,
    VIR_OB_INV_PRESERVE,
    VIR_OB_TERMINATION,
    VIR_OB_BOUNDS,
    VIR_OB_DEPTH,
    VIR_OB_REFINEMENT,
    VIR_OB_STRUCT_INV
} VirObKind;

typedef enum {
    VIR_OB_UNRESOLVED = 0,
    VIR_OB_VERIFIED_CPC_ETHOS,
    VIR_OB_REFUTED,
    VIR_OB_TIMEOUT_UNRESOLVED,
    VIR_OB_UNKNOWN_UNRESOLVED
} VirObStatus;

/* Explicit allowlist of permitted assumption sources in Vir obligations. */
enum {
    VIR_ASSUME_NONE          = 0u,
    VIR_ASSUME_REQUIRES      = 1u << 0,
    VIR_ASSUME_BRANCH_COND   = 1u << 1,
    VIR_ASSUME_EUCLID_UMOD    = 1u << 2,
    VIR_ASSUME_LOOP_INV       = 1u << 3,
    VIR_ASSUME_CALLEE_ENSURES = 1u << 4,
    VIR_ASSUME_REFINEMENT     = 1u << 5,
    VIR_ASSUME_STRUCT_INV     = 1u << 6,
    VIR_ASSUME_ALLOWED_MASK   = (VIR_ASSUME_REQUIRES |
                                 VIR_ASSUME_BRANCH_COND |
                                 VIR_ASSUME_EUCLID_UMOD |
                                 VIR_ASSUME_LOOP_INV |
                                 VIR_ASSUME_CALLEE_ENSURES |
                                 VIR_ASSUME_REFINEMENT |
                                 VIR_ASSUME_STRUCT_INV)
};

typedef enum {
    VIR_VAL_OK = 0,
    VIR_VAL_MISSING_OB,
    VIR_VAL_DUPLICATE_OB,
    VIR_VAL_SUBSTITUTED_OB,
    VIR_VAL_PREDICATE_MISMATCH,
    VIR_VAL_PATH_COND_MISMATCH,
    VIR_VAL_STATE_MISMATCH,
    VIR_VAL_UNAPPROVED_ASSUMPTION,
    VIR_VAL_STALE_EVIDENCE,
    VIR_VAL_UNRESOLVED_OB
} VirValidateStatus;

typedef struct {
    const char *oid;            /* stable fn:bb<id>:i<idx>:<kind> */
    VirObKind kind;
    uint32_t block_id;
    uint32_t inst_idx;
    MirOpcode op;
    MirSubOp sub_op;
    uint32_t bit_width;
    int is_signed;
    uint32_t line;
    uint32_t col;
    const char *operands_sig;   /* canonical typed operand signature */
    const char *path_cond;      /* canonical SSA boolean path condition */
    char state_digest[65];      /* SHA-256 of entry + current SSA env */
    const char *predicate;      /* canonical required proposition */
    uint32_t assumption_mask;   /* bitmask of VIR_ASSUME_* */
    uint32_t decl_limit;        /* decls prefix visible at obligation point (prevents post-call ensures leakage) */
    char mir_sha256[65];        /* SHA-256 binding obligation to typed MirFunc */
    VirObStatus status;
    char proof_digest[65];      /* non-empty SHA-256 when VERIFIED_CPC_ETHOS */
} VirObligation;

typedef struct {
    const char *name;
    VirArithMode mode;
    int uses_arrays;
    int depth_bound_proved;
    uint32_t ssa_count;
    char mir_sha256[65];
    const char **decls;         /* SMT-LIB2 declarations & define-funs */
    uint32_t decl_count;
    uint32_t req_decl_count;    /* prefix of decls covering params + range + @requires */
    VirObligation *obs;
    uint32_t ob_count;
} VirFunc;

/* Compute canonical SHA-256 over a single typed MirFunc (independent of line/col). */
void vir_compute_func_mir_sha256(Arena *arena, const MirFunc *fn, char out_hex[65]);

/* Lower supported scalar MirFunc subset into solver-independent SSA VirFunc.
 * Returns 1 on success, 0 (fail-closed) on any unsupported opcode/type/loop. */
int vir_lower_func(Arena *arena,
                   const MirModule *mod,
                   const MirFunc *fn,
                   VirArithMode mode,
                   VirFunc *out,
                   char *err_buf, size_t err_cap);

/* Independently walk the actual typed MirFunc (separate from vir_lower_func)
 * to derive the complete semantically bound expected obligation set.
 * Returns 1 on success, 0 (fail-closed) on unsupported constructs. */
int vir_extract_expected_obligations(Arena *arena,
                                     const MirModule *mod,
                                     const MirFunc *fn,
                                     VirArithMode mode,
                                     VirObligation **expected_out,
                                     uint32_t *count_out,
                                     char *err_buf, size_t err_cap);

/* Semantically validate emitted obligations against independently extracted
 * expected obligations. Rejects missing, duplicated, substituted, predicate-
 * mismatched, path-cond-mismatched, state-mismatched, unapproved-assumption,
 * stale-evidence, and (when require_discharged != 0) unresolved obligations. */
VirValidateStatus vir_validate_manifest(const VirObligation *expected,
                                        uint32_t expected_count,
                                        const VirObligation *emitted,
                                        uint32_t emitted_count,
                                        const char expected_mir_sha256[65],
                                        int require_discharged,
                                        char *err_buf, size_t err_cap);

/* Emit a clean, quantifier-free SMT-LIB2 query (QF_BV or QF_LIA) for one
 * obligation or the entire VirFunc. */
char *vir_emit_smt2_obligation(Arena *arena,
                               const VirFunc *vf,
                               const VirObligation *ob);

/* Strictly discharge every obligation in `vf` via cvc5 CPC + Ethos 0.3.0
 * against pinned Cpc.eo. Validates the manifest independently first.
 * Timeouts set VIR_OB_TIMEOUT_UNRESOLVED and fail closed (never VERIFIED). */
int vir_verify_func_strict(Arena *arena,
                           const MirModule *mod,
                           const MirFunc *fn,
                           VirArithMode mode,
                           const char *cpc_sig_path,
                           VirFunc *out_vf,
                           char *err_buf, size_t err_cap);

const char *vir_ob_kind_name(VirObKind k);
const char *vir_validate_status_name(VirValidateStatus st);

#endif
