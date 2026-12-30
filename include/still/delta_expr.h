#ifndef STILL_DELTA_EXPR_H
#define STILL_DELTA_EXPR_H

#include "still/arena.h"
#include "still/mir.h"
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

#define WKY_DELTA_MAX_NODES 20u

typedef enum {
    DX_SORT_UNKNOWN = 0,
    DX_SORT_BOOL,
    DX_SORT_BV,
    DX_SORT_INT,
    DX_SORT_LIT_INT,
    DX_SORT_FLOAT,
    DX_SORT_SEQ
} DxSortKind;

typedef struct {
    DxSortKind kind;
    uint32_t width;   /* for DX_SORT_BV: 8, 16, 32, 64 */
    int is_signed;    /* for DX_SORT_BV: 1 signed, 0 unsigned */
} DxSort;

typedef enum {
    DX_BOOL = 0,
    DX_INT,
    DX_VAR,
    DX_FIELD,
    DX_INDEX,
    DX_ITE,
    DX_UNOP,
    DX_CAST,
    DX_BINOP,
    DX_FORALL,
    DX_EXISTS,
    DX_SEQ_EMPTY,
    DX_SEQ_CONTENTS,
    DX_SEQ_LEN,
    DX_SEQ_SLICE,
    DX_SEQ_CONCAT,
    DX_SEQ_PUSH
} DxKind;

typedef enum {
    DOP_NOT = 0, DOP_BNOT, DOP_NEG,
    DOP_OR, DOP_AND,
    DOP_EQ, DOP_NE, DOP_LT, DOP_LE, DOP_GT, DOP_GE,
    DOP_BOR, DOP_BXOR, DOP_BAND,
    DOP_SHL, DOP_SHR,
    DOP_ADD, DOP_SUB, DOP_MUL, DOP_DIV, DOP_MOD
} DxOp;

typedef struct DxNode {
    DxKind kind;
    DxOp op;
    uint64_t uval;
    uint64_t uval_hi;
    int has_uval_hi;
    const char *name;
    const char *field;
    const char *flat_sym; /* for DX_FIELD: a__b (or post_a__b when is_post) */
    int is_raw_smt;       /* emit `name` verbatim without var_prefix (for SSA subs) */
    int is_post;          /* 1 if inside `post(...)` (exit-state of mut/out param/field) */
    int is_wrap;          /* 1 for explicit wrap_add/wrap_sub/wrap_mul (machine BV wrapping) */
    int is_domain_guard;  /* 1 for DX_ITE guarding a math fn precondition domain */
    int is_unreach;       /* 1 for unreachable CFG arm sentinel in math/spec unfolding */
    const char *const *arr_elems; /* non-NULL for scalarized fixed-size arrays in Vir/QF_BV */
    uint64_t arr_len;
    const char *arr_base_off;     /* optional 64-bit BV base offset for sub-slice SMT arrays */
    struct DxNode *cond;  /* for DX_ITE: cond ? lhs : rhs */
    struct DxNode *lhs;
    struct DxNode *rhs;
    DxSort sort;
    const MirType *mir_type;
} DxNode;

typedef struct {
    const char *name;
    const char *smt_name; /* optional override (e.g. "v_cap_a") */
    DxSort sort;
    const MirType *mir_type;
    int is_mut_param;     /* 1 for mut/out params under @contract_v2 ensures clauses */
} DxVar;

typedef struct {
    const char *name;
    const DxNode *expr;
} DxSubst;

typedef enum {
    WKY_Z3_UNSAT = 0,
    WKY_Z3_SAT = 1,
    WKY_Z3_ERROR = 2
} WkyZ3Status;

/* Derive exact SMT sort from a MirType. Returns 0 if unsupported in contract DSL. */
int dx_sort_from_mir_type(const MirType *ty, int force_math_int, DxSort *out);

/* Emit `(declare-const ...)` for uninterpreted domain-guard fallback terms in `n`. */
void dx_emit_undef_decls(FILE *f, const DxNode *n);

/* Emit SMT-LIB2 sort syntax (e.g. "Bool", "(_ BitVec 32)", "Int"). */
void dx_emit_sort(FILE *f, DxSort s);

/* Parse and typecheck a contract/delta expression against `vars`.
 * Rejects calls to helpers/P_old/P_new. Enforces WKY_DELTA_MAX_NODES if `enforce_cap`.
 * Returns 1 on success, 0 on error (setting `*escalated_out = 1` if node cap exceeded). */
int dx_parse_and_check(Arena *arena, const MirModule *mod, const char *expr,
                       const DxVar *vars, uint32_t var_count,
                       int force_math_int, int enforce_cap, int require_bool,
                       DxNode **out, uint32_t *node_count_out,
                       int *escalated_out, char *err_buf, size_t err_cap);

int dx_parse_and_check_v2(Arena *arena, const MirModule *mod, const char *expr,
                          const DxVar *vars, uint32_t var_count,
                          int force_math_int, int enforce_cap, int require_bool,
                          int contract_v2_ensures,
                          DxNode **out, uint32_t *node_count_out,
                          int *escalated_out, char *err_buf, size_t err_cap);

/* Collect flattened field symbols and `post(...)` output variables into `out_vars` (deduplicated). */
void dx_collect_fields(Arena *arena, const DxNode *n,
                       DxVar *out_vars, uint32_t *count, uint32_t max);

/* Returns 1 if `n` contains any `post(...)` state projection. */
int dx_has_post(const DxNode *n);

/* Returns 1 if `n` contains any bounded `forall(...)` quantifier node. */
int dx_has_forall(const DxNode *n);

/* Returns 1 if `n` contains any bounded `exists(...)` quantifier node. */
int dx_has_exists(const DxNode *n);

/* Returns 1 if `n` references the return value or any post-state mut/out output. */
int dx_mentions_any_output(const DxNode *n);
int dx_mentions_any_output_ex(const DxNode *n, int ret_shadowed);

/* Check whether a node contains a `forall` in a negative/non-top-level position. */
int dx_forall_is_well_placed(const DxNode *n);

/* Check whether a node contains an `exists` in a positive top-level/&&/|| position. */
int dx_exists_is_well_placed(const DxNode *n);

/* Skolemize top-level positive `exists(i in lo..hi) body` assumption(s) into fresh witnesses. */
int dx_skolemize_exists_assume(Arena *arena, const DxNode *n,
                               const char *var_prefix,
                               const DxSubst *substs, uint32_t subst_count,
                               const char *pc_sym,
                               FILE *decl_f, uint32_t *seq_p,
                               const char **ex_terms, uint32_t *ex_cnt, uint32_t ex_cap,
                               char *err_buf, size_t err_cap);

/* Expand top-level `exists(i in lo..hi) body` goal into a sound finite-witness disjunction. */
int dx_emit_exists_witness_or(Arena *arena, const DxNode *n,
                              const char *var_prefix,
                              const DxSubst *substs, uint32_t subst_count,
                              const char *const *terms, uint32_t term_count,
                              char **out_cond_smt,
                              char *err_buf, size_t err_cap);

/* Emit SMT length (64-bit unsigned BV) or element at `idx_smt` for a DX_SORT_SEQ node. */
void dx_emit_seq_len(FILE *f, const DxNode *n, const char *var_prefix,
                     const DxSubst *substs, uint32_t subst_count);
void dx_emit_seq_elem(FILE *f, const DxNode *n, const char *idx_smt,
                      const char *var_prefix,
                      const DxSubst *substs, uint32_t subst_count);

typedef struct {
    const char *smt_pred;       /* required well-definedness predicate */
    const char *kind;           /* "div0" | "shift" | "bounds" */
    const char *desc;           /* human-readable description */
    const char *guard_smt;      /* short-circuit guard under which pred must hold */
} DxDefinedOb;

/* Collect Skolemized proof obligations for top-level positive `&&`/`forall` expressions.
 * Declares fresh Skolem constants into `decl_f`, records them in `sk_terms_out` (up to `sk_cap`),
 * and writes quantifier-free SMT proof condition(s) into `out_conds` (up to `out_cap`). */
typedef struct {
    const char *guard_smt;
    const char *cond_smt;
    const char *const *sk_vars;
    uint32_t sk_count;
} DxQuantOblig;

int dx_skolemize_forall(Arena *arena, const DxNode *n,
                        const char *var_prefix,
                        const DxSubst *substs, uint32_t subst_count,
                        FILE *decl_f, uint32_t *seq_p,
                        const char *guard_smt,
                        DxQuantOblig *out_obs, uint32_t *out_cnt, uint32_t out_cap,
                        DxDefinedOb **def_arr, uint32_t *def_cnt, uint32_t *def_cap,
                        const char **sk_terms, uint32_t *sk_cnt, uint32_t sk_cap,
                        char *err_buf, size_t err_cap);

int dx_skolemize_forall_dyn(Arena *arena, const DxNode *n,
                            const char *var_prefix,
                            const DxSubst *substs, uint32_t subst_count,
                            FILE *decl_f, uint32_t *seq_p,
                            const char *guard_smt,
                            DxQuantOblig **out_obs, uint32_t *out_cnt, uint32_t *out_cap,
                            DxDefinedOb **def_arr, uint32_t *def_cnt, uint32_t *def_cap,
                            const char ***sk_terms, uint32_t *sk_cnt, uint32_t *sk_cap,
                            char *err_buf, size_t err_cap);

/* Instantiate top-level `forall(i in lo..hi) body` assumption(s) over `terms[]`.
 * Emits quantifier-free `(assert (=> ...))` facts directly into `decl_f`. */
int dx_instantiate_forall_assume(Arena *arena, const DxNode *n,
                                 const char *var_prefix,
                                 const DxSubst *substs, uint32_t subst_count,
                                 const char *pc_sym,
                                 const char *const *terms, uint32_t term_count,
                                 FILE *decl_f,
                                 char *err_buf, size_t err_cap);

/* Emit SMT-LIB2 expression for `n`. Applies optional `substs` (matched by `DX_VAR.name`)
 * and optional `var_prefix` (default "v_"). */
void dx_emit_smt(FILE *f, const DxNode *n, const char *var_prefix,
                 const DxSubst *substs, uint32_t subst_count);

/* Emit `n` coerced to `target` sort (handles BV width widening and literal coercion). */
void dx_emit_smt_as(FILE *f, const DxNode *n, DxSort target, const char *var_prefix,
                    const DxSubst *substs, uint32_t subst_count);

/* Emit `n` as a 66-bit signed bit-vector for well-founded @decreases(...) termination
 * measures without unsigned/signed wraparound on `+`/`-`. */
void dx_emit_smt_measure66(FILE *f, const DxNode *n, const char *var_prefix,
                           const DxSubst *substs, uint32_t subst_count);

/* Collect every variable/field reference name (`DX_VAR.name` or `DX_FIELD.flat_sym`) in `n`. */
void dx_collect_all_refs(const DxNode *n, const char **out_names,
                         uint32_t *count, uint32_t max);

/* Collect well-definedness proof obligations for partial specification operations
 * (division/modulo by zero, signed INT_MIN/-1, shift >= bitwidth, fixed-array OOB)
 * respecting short-circuit `&&` / `||` guards. Returns 1 on success. */
int dx_collect_definedness(Arena *arena, const DxNode *n,
                           const char *var_prefix,
                           const DxSubst *substs, uint32_t subst_count,
                           const char *guard_smt,
                           DxDefinedOb **obs_out, uint32_t *count_out);

/* Compile and cache canonical typed DxNode* contract ASTs onto MirFunc
 * (`req_ast`, `ens_ast`, `ens_ok_ast`, `ens_err_ast`) once per arithmetic mode
 * (0 = fixed-width BV, 1 = math_int). Returns 1 on success. */
int dx_compile_func_contracts(Arena *arena, const MirModule *mod, MirFunc *fn,
                              int force_math_int, char *err_buf, size_t err_cap);

/* Launch Z3 (`z3 -T:10 -smt2`) on `smt_source`. Fail-closed on error/unknown/timeout. */
WkyZ3Status wky_z3_check_smt(const char *smt_source,
                             char *counterexample, size_t ce_cap,
                             char *err_buf, size_t err_cap);

/* Check structural equality of two DxSort values. */
int dx_sorts_equal(DxSort a, DxSort b);

/* Canonical D2 non-overflowing math-int BV sort computation shared by SMT emission
 * and runtime checked-entry/invariant/refinement codegen so guards never drift. */
uint32_t dx_lit_min_bits(uint64_t v);
uint32_t dx_clamp_math_w(uint32_t w);
DxSort dx_math_bv_sort(const DxNode *n);
DxSort dx_math_cmp_sort(const DxNode *l, const DxNode *r);

/* Pluggable floating-point theory interface (no IEEE-754 proofs enabled by default).
 * Registering an implementation lets delta_expr, contract_check, and vir route
 * DX_SORT_FLOAT literals, arithmetic, comparisons, casts, and SMT logic selection
 * through a single module without refactoring the verifier front-end. */
typedef struct DxFloatTheoryOps {
    const char *logic_name; /* e.g. "ALL" or "QF_AUFBVFP" */
    int (*parse_literal)(Arena *arena, const char *start, const char **end_out, DxNode *node_out);
    int (*emit_sort)(FILE *f, uint32_t width);
    int (*emit_literal)(FILE *f, const DxNode *n, uint32_t width);
    int (*emit_unop)(FILE *f, DxOp op, const DxNode *arg, const char *var_prefix,
                     const DxSubst *substs, uint32_t subst_count);
    int (*emit_binop)(FILE *f, DxOp op, const DxNode *lhs, const DxNode *rhs,
                      const char *var_prefix, const DxSubst *substs, uint32_t subst_count);
    int (*emit_finite_pred)(FILE *f, const char *sym, uint32_t width);
} DxFloatTheoryOps;

void dx_register_float_theory(const DxFloatTheoryOps *ops);
const DxFloatTheoryOps *dx_get_float_theory(void);

#endif
