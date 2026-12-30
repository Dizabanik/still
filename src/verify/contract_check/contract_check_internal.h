#pragma once
/* Auto-split internal header for src/verify/contract_check.c (verbatim declarations). */

#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif

#include "still/contract_check.h"
#include "still/alethe_carcara.h"
#include "still/delta_expr.h"
#include "still/diagnostics.h"
#include "support/sha256.h"
#include <ctype.h>
#include <errno.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

#define CONTRACT_SCALAR_ARR_MAX 16u

typedef struct {
    const char *field_name;
    const char *sym;
    DxSort sort;
} ResFieldSnap;

typedef struct {
    const ResFieldSnap *fields;
    uint32_t field_count;
    const char *arr_sym;
    const char *arr_base;
    const char *slice_len;
    DxSort elem_sort;
    int is_slice;
    int is_arr;
    int is_smt_arr;
    uint64_t arr_len;
    const char *elems[CONTRACT_SCALAR_ARR_MAX];
} ResNonScalarSnap;

typedef struct {
    const char *sym;
    DxSort sort;
    int valid;
    int is_smt_arr;
    int is_slice_len;
    int is_checked_view;
    const char *checked_view_len;
    const char *checked_opt_i64;
    int has_vec_meta;
    const char *vec_len;
    const char *vec_cap;
    int has_vec_arr;
    const char *vec_arr_sym;
    DxSort vec_elem_sort;
    int is_checked_split;
    const char *split_left_len;
    const char *split_right_len;
    int has_tuple_lens;
    const char *tuple_len0;
    const char *tuple_len1;
    const char *checked_tuple_len0;
    const char *checked_tuple_len1;
    const char *slice_arr_sym;
    DxSort slice_elem_sort;
    const char *slice_base_off;
    uint32_t slice_src_sa;
    const char *checked_view_arr_sym;
    DxSort checked_view_elem_sort;
    const char *checked_view_base_off;
    uint32_t checked_view_src_sa;
    int is_result_val;
    const char *res_ok_sym;
    DxSort res_ok_sort;
    int res_ok_valid;
    const ResNonScalarSnap *res_ok_ns;
    const char *res_err_sym;
    DxSort res_err_sort;
    int res_err_valid;
    const ResNonScalarSnap *res_err_ns;
    /* Snapshot captured on mut subslice creation solely for immediately framed slice_fill/slice_copy. */
    int has_mut_frame;
    uint32_t mut_frame_sa;
    const char *mut_frame_arr_sym;
    const char *mut_frame_lo;
    const char *mut_frame_len;
    const char *mut_frame_elems[CONTRACT_SCALAR_ARR_MAX];
} SymVal;
typedef struct {
    const char *pc;
    const char *cond;
    uint32_t line;
    uint32_t col;
    const char *kind;
    const char *expr;
    const char *desc;
    const char *hint;
    const char *model_decls;
    size_t decl_len;
} Obligation;
typedef struct {
    uint32_t local_id;
    uint32_t field_idx;
    int has_elem_idx;
    uint64_t elem_idx;
    const char *param_name;
    const char *field_name;
    const char *entry_sym;
    DxSort sort;
    int is_mut_param;
    int is_param;
} TrackedField;
typedef struct {
    TrackedField *items;
    uint32_t count;
    uint32_t cap;
} TrackedFieldList;
typedef struct {
    uint32_t local_id;
    uint32_t elem_off;
    uint64_t len;
    const char *name;
    const char *entry_elems[CONTRACT_SCALAR_ARR_MAX];
    const char *entry_arr_sym;
    const char *entry_len_sym; /* Dynamic read-only slice, when present. */
    DxSort elem_sort;
    int is_smt_arr;
    int is_param;
    int is_mut_param;
    int has_field_idx;
    uint32_t field_idx;
    const char *field_name;
} ScalarArr;
typedef struct {
    ScalarArr *items;
    uint32_t count;
    uint32_t cap;
    uint32_t total_elems;
} ScalarArrList;
typedef struct {
    const char **items;
    uint32_t count;
    uint32_t cap;
} StrVec;
typedef struct {
    DxVar *items;
    uint32_t count;
    uint32_t cap;
} DxVarVec;
typedef struct {
    DxSubst *subs;
    DxNode *nodes;
    uint32_t count;
    uint32_t cap;
} SubstVec;
typedef struct {
    uint32_t from_bb;
    const char *cond;
    SymVal *exit_state;
    SymVal *exit_fields;
    SymVal *exit_arrs;
    unsigned char *exit_mut_loan;
} EdgeState;
typedef enum {
    LOOP_ANNOTATED = 0,
    LOOP_CANONICAL = 1,
    LOOP_UNMODELED_CALLER = 2
} LoopKind;
typedef struct {
    DxNode **nodes;
    const char **exprs;
    uint32_t count;
} DecTuple;
typedef struct {
    LoopKind kind;
    uint32_t hdr_bb;
    uint32_t step_bb;      /* for LOOP_CANONICAL */
    uint32_t body_bb;      /* for LOOP_CANONICAL */
    uint32_t exit_bb;      /* for LOOP_CANONICAL */
    uint32_t iv_local;     /* for LOOP_CANONICAL */
    uint32_t hi_local;     /* for LOOP_CANONICAL */
    MirSubOp cmp_op;       /* MIR_CMP_LT, MIR_CMP_LE, MIR_CMP_GT, or MIR_CMP_GE */
    int64_t step_const;    /* non-zero step constant (>0 ascending, <0 countdown) */
    int is_canon_total_ok; /* 1 if LOOP_ANNOTATED is also canonical counted */
    unsigned char *in_loop;   /* [block_count] */
    unsigned char *mod_locals;/* [local_count] */
    int writes_borrowed_range;
    /* For LOOP_ANNOTATED: */
    const char *inv_expr;
    const char *dec_expr;
    DxNode *inv_node;
    DecTuple dec_tuple;
    DxVar *lvars;
    uint32_t *lvar_local_ids;
    uint32_t lvar_cnt;
    const char **entry_dec_smt;   /* [dec_tuple.count] 66-bit signed BV evaluated at hdr */
    const char *canon_iv_entry_sym; /* for LOOP_CANONICAL @total strict increase check */
} NaturalLoop;
typedef struct {
    MirFunc **fns;
    uint32_t nf;
    int **adj;                     /* [nf] adjacency lists */
    uint32_t *adj_cnt;
    uint32_t *scc_id;              /* [nf] Tarjan SCC id */
    uint32_t *scc_size;            /* [scc_cnt] */
    unsigned char *self_loop;      /* [nf] direct self-edge */
    uint32_t scc_cnt;
    unsigned char *eff_no_abort;   /* [nf] */
    unsigned char *eff_total;      /* [nf] */
    unsigned char *calls_requires; /* [nf] */
    unsigned char *touches_inv;    /* [nf] */
    unsigned char *addr_taken;     /* [nf] */
    int *na_pred;                  /* [nf] BFS parent from @no_abort/@boundary root (-1 if root/none) */
    int *tot_pred;                 /* [nf] BFS parent from @total root (-1 if root/none) */
} ContractCallGraph;
typedef struct {
    const ContractCallGraph *cg;
    int *disc;
    int *low;
    int *stack;
    unsigned char *on_stack;
    uint32_t top;
    int timer;
    uint32_t scc_cnt;
    uint32_t *scc_id;
    uint32_t *scc_size;
} TarjanState;
typedef struct {
    int is_prefix_arr;         /* 0: DxNode forall; 1: canonical loop prefix array fact */
    const char *pc_sym;
    const DxNode *node;
    const DxSubst *subs;
    uint32_t sub_cnt;
    const char *dst_exit_sym;
    const char *dst_entry_sym;
    const char *lo_sym;
    const char *hi_excl_sym;
    const char *non_empty_sym; /* optional non-empty guard for reverse/strided fills */
    const char *guard_sym;     /* optional (e.g. non-wrapping hi for <=) */
    int is_copy;
    const char *src_entry_sym;
    const char *src_base_off;  /* optional offset added to src index for offset copies */
    const char *dst_base_off;  /* optional offset subtracted from dst index for offset copies */
    const char *src_rev_sum;   /* optional sum S: src index is (bvsub S k) for array reversal */
    uint64_t step_abs;         /* optional non-unit constant step (> 1) */
    const char *step_anchor_sym; /* optional start anchor for countdown step > 1 */
    const char *idx_cond_op;   /* optional per-index guard op on k (e.g. "bvult", "=") */
    const char *idx_cond_rhs;  /* optional per-index guard RHS (BV64) */
    int idx_cond_neg;          /* 1 to negate (idx_cond_op k idx_cond_rhs) */
    int is_partial_guard;      /* 1: emit (=> (and pc in_rng) (= exit rhs)) without else=entry */
    int is_linear_fill;        /* 1: dst[k] = lin_offset + lin_slope * (k - lo_sym) */
    const char *lin_slope_sym;
    const char *lin_offset_sym;
    uint32_t lin_cast_w;       /* optional destination BV width */
    int is_vec_edit;           /* 1: dst_exit = splice(dst_entry, lo..hi, added/src/ins) */
    const char *ve_added_sym;
    const char *ve_new_len_sym;
    const char *ve_insert_val;
    int is_sorted_arr;         /* 1: dst_exit sorted on [lo_sym, hi_excl_sym) */
    int is_eq_arr;             /* 1: src[src_base + k] == dst[dst_base + k] for k in [0, len) */
    int is_ne_needle;          /* 1: src[src_base + k] != val_sym for k in [0, len) */
    const char *val_sym;
    DxSort elem_sort;
} QuantAssum;
typedef struct {
    QuantAssum *items;
    uint32_t count;
    uint32_t cap;
} QuantAssumVec;
typedef struct {
    uint32_t acc_local;
    DxSort acc_sort;
    __int128 delta_k;
    int is_range_delta;
    __int128 delta_lo;
    __int128 delta_hi;
    uint32_t min_w;
    uint32_t max_w;
    int is_exact;
    int has_early_exit;
} InferredCanonAcc;

/* Cross-unit internal linkage declarations. */
ContractCallGraph build_call_graph(Arena *arena, MirModule *mod);
const char *build_lex_lt_smt(Arena *arena, const char *const *next_smts,
                                    const char *const *cur_smts, uint32_t k);
int build_loop_substs(Arena *arena, uint32_t lc,
                             const NaturalLoop *lp,
                             const SymVal *state,
                             const TrackedField *tfields, uint32_t tf_count,
                             const SymVal *fstate,
                             const ScalarArr *sarrs, uint32_t sa_count,
                             const SymVal *astate,
                             const DxNode *target_node,
                             SubstVec *sv_out);
const char *bv_all_ones(Arena *arena, uint32_t w);
int bv_int_sort(const MirType *t, DxSort *out);
const char *bv_min_signed(Arena *arena, uint32_t w);
const char *bv_msb(Arena *arena, const char *e, uint32_t w);
int cc_static_call_depth(const MirModule *mod, const MirFunc *fn,
                                const MirFunc **stack, uint32_t depth,
                                unsigned long long *max_out);
int cg_find_func(const ContractCallGraph *cg, const char *name);
char *cg_format_chain(Arena *arena, const ContractCallGraph *cg, int fn_idx, const int *pred);
int cg_is_recursive_edge(const ContractCallGraph *cg, int u, int v);
void check_loop_backedge(Arena *arena, const MirModule *mod, const MirFunc *fn,
                                FILE *df, Obligation **obs_p, uint32_t *ob_cnt_p, uint32_t *ob_cap_p,
                                const char *pc_sym, const NaturalLoop *blp,
                                const SymVal *state,
                                const TrackedField *tfields, uint32_t tf_count,
                                const SymVal *fstate,
                                const ScalarArr *sarrs, uint32_t sa_count,
                                const SymVal *astate,
                                const QuantAssum *qas, uint32_t qa_cnt,
                                const char *const *idx_terms, uint32_t idx_cnt,
                                uint32_t *sym_seq_p,
                                int check_total, uint32_t bln, uint32_t col,
                                char *err_buf, size_t err_cap);
void emit_quant_assums_at(Arena *arena, FILE *df,
                          const QuantAssum *qas, uint32_t qa_cnt,
                          const char *const *terms, uint32_t term_cnt,
                          int expand_neighbors,
                          char *err_buf, size_t err_cap);
void collect_dx_index_terms(Arena *arena, const DxNode *n,
                            const DxSubst *substs, uint32_t subst_cnt,
                            StrVec *terms);
void qavec_push(QuantAssumVec *v, QuantAssum qa);
DxSubst *clone_substs_arena(Arena *arena, const DxSubst *src, uint32_t cnt);
const char *const *clone_arr_entry_syms(Arena *arena, const ScalarArr *sa);
const char *const *clone_arr_state_syms(Arena *arena, const SymVal *astate, const ScalarArr *sa);
const char *coerce_sym_bv(Arena *arena, SymVal sv, DxSort target);
void compute_func_vc_key(Arena *arena, const MirModule *mod, const MirFunc *fn,
                                const ContractCallGraph *cg, int fn_idx,
                                int eff_no_abort, int eff_total, int in_rec_cycle,
                                char out_hex[65]);
int contract_arr_all_valid(const SymVal *astate, const ScalarArr *sa);
int contract_scalar_arr_info(const MirType *t, uint64_t *len_out, DxSort *elem_sort_out);
void emit_smt_arr_sort(FILE *f, DxSort elem_sort);
void emit_smt_arr_zero(FILE *f, DxSort elem_sort);
void push_arr_state_subst(Arena *arena, SubstVec *sv, const char *name,
                          const SymVal *astate, const ScalarArr *sa);
void push_arr_entry_subst(Arena *arena, SubstVec *sv, const char *name,
                          const ScalarArr *sa);
int contract_val_sort(const MirType *t, DxSort *out);
uint32_t count_func_insts(const MirFunc *fn);
int detect_natural_loops(Arena *arena, const MirModule *mod, const MirFunc *fn,
                                int check_total, int allow_unmodeled_loops,
                                int refine, int *can_refine, NaturalLoop **loops_out, uint32_t *loop_cnt_out,
                                char *err_buf, size_t err_cap);
int dfs_topo_skip(const MirFunc *fn, uint32_t bb, unsigned char *color,
                         const NaturalLoop *loops, uint32_t loop_cnt,
                         uint32_t *post, uint32_t *post_n);
int dx_refs_all_bound(const DxNode *n, const DxSubst *substs, uint32_t subst_cnt);
char *dx_to_smt_measure66_str(Arena *arena, const DxNode *n,
                                     const DxSubst *substs, uint32_t subst_cnt);
char *dx_to_smt_str(Arena *arena, const DxNode *n,
                           const DxSubst *substs, uint32_t subst_cnt);
void dxvarvec_push(DxVarVec *v, DxVar dv);
void emit_canon_loop_acc_formulas(Arena *arena, const MirFunc *fn,
                                         const NaturalLoop *lp,
                                         const char *lo_s, const char *hi_s, DxSort iv_sort,
                                         const SymVal *entry_state,
                                         const SymVal *bstate, const SymVal *estate,
                                         const InferredCanonAcc *accs, uint32_t acc_cnt,
                                         const char *pc_sym, uint32_t line, uint32_t col,
                                         int explain_facts,
                                         Obligation **obs_p, uint32_t *ob_cnt_p, uint32_t *ob_cap_p,
                                         const char **extra_bcond_out,
                                         const char **extra_econd_out);
const char *build_canon_loop_hdr_hint(Arena *arena, const MirFunc *fn,
                                      FILE *df, uint32_t *sym_seq_p,
                                      const NaturalLoop *lp,
                                      SymVal canon_lo_val, SymVal canon_hi_val,
                                      const SymVal *entry_state,
                                      const SymVal *hdr_state,
                                      uint32_t line, int explain_facts);
int emit_local_inv(Arena *arena, const MirModule *mod, const MirFunc *fn,
                          FILE *df, Obligation **obs_p, uint32_t *ob_cnt_p, uint32_t *ob_cap_p,
                          const char *pc_sym, uint32_t lid, const MirType *ty,
                          int has_elem_idx, uint64_t elem_idx,
                          const TrackedField *tfields, uint32_t tf_count,
                          const SymVal *fstate, int is_assume,
                          uint32_t line, uint32_t col, const char *ctx_desc);
void emit_ob_decls_slice(FILE *f, const char *decls_and_defs,
                                size_t full_len, size_t decl_len, int tighten_bv);
void emit_refinement_cond(Arena *arena, const MirModule *mod,
                                 const char *ref_name, SymVal sv,
                                 FILE *df, Obligation **obs_p, uint32_t *ob_cnt_p, uint32_t *ob_cap_p,
                                 const char *pc_sym, int assume,
                                 uint32_t line, uint32_t col, const char *ctx_label,
                                 char *err_buf, size_t err_cap);
int find_backedge_loop(const NaturalLoop *loops, uint32_t loop_cnt,
                              uint32_t src, uint32_t dst);
int find_loop_by_hdr(const NaturalLoop *loops, uint32_t loop_cnt, uint32_t hdr);
int find_scalar_arr(const ScalarArr *sarrs, uint32_t count, uint32_t local_id);
int find_scalar_arr_field(const ScalarArr *sarrs, uint32_t count, uint32_t local_id, uint32_t field_idx);
int find_tracked_field(const TrackedField *tfs, uint32_t count,
                              uint32_t local_id, uint32_t field_idx);
int find_tracked_field_elem(const TrackedField *tfs, uint32_t count,
                                   uint32_t local_id, uint32_t field_idx,
                                   int has_elem_idx, uint64_t elem_idx);
char *fmt_arena(Arena *arena, const char *fmt, ...);
void format_contract_error(char *err_buf, size_t err_cap,
                                  const MirModule *mod, const char *func_name,
                                  uint32_t line, uint32_t col,
                                  const char *desc, const char *ce, const char *hint);
int hex_nibble(char c);
uint32_t infer_canon_loop_accs(Arena *arena, const MirFunc *fn, const NaturalLoop *lp,
                                      const SymVal *entry_state,
                                      InferredCanonAcc *out_accs, uint32_t max_accs);
int inst_writes_local(const MirInst *in, uint32_t lid);
int is_bv_scalar(DxSort s);
int is_valid_hex64(const char *s);
int mir_func_may_fault(const MirFunc *fn);
int parse_decreases_tuple(Arena *arena, const MirModule *mod, const char *expr,
                                 const DxVar *vars, uint32_t var_count,
                                 DecTuple *out, char *err_buf, size_t err_cap);
void record_contract_diag(Arena *arena, WkyContractDiag *diag_out,
                                 const MirModule *mod, const char *func_name,
                                 uint32_t line, uint32_t col,
                                 const char *kind, const char *expr,
                                 const char *ce, const char *hint);
void record_inst_mod_locals(const MirFunc *fn, const MirInst *in, unsigned char *mod);
int inst_may_write_borrowed_range(const MirModule *mod, const MirFunc *fn, const MirInst *in);
const char *resolve_sym_idx64(Arena *arena, uint32_t lc, const SymVal *state,
                                     const MirSymExpr *ix);
WkyContractStatus run_obligations_z3(Arena *arena,
                                            const MirModule *mod,
                                            const char *decls_and_defs,
                                            const Obligation *obs, uint32_t ob_count,
                                            const char *func_name,
                                            uint32_t *obs_checked_out,
                                            char proof_digest_out[65],
                                            WkyContractDiag *diag_out,
                                            char *err_buf, size_t err_cap);
void sal_push(ScalarArrList *l, ScalarArr sa);
int strvec_contains(const StrVec *v, const char *s);
void strvec_free(StrVec *v);
void strvec_push_unique(StrVec *v, const char *s);
void substvec_free(SubstVec *v);
void substvec_push(SubstVec *v, const char *name, const char *raw_smt, DxSort sort);
void substvec_push_slice(SubstVec *v, const char *name, const char *arr_sym,
                         const char *base_off, DxSort elem_sort);
void substvec_push_arr(SubstVec *v, const char *name,
                              const char *const *elems, uint64_t len, DxSort elem_sort);
void tfl_push(TrackedFieldList *l, TrackedField tf);
int vc_cache_save(const char *cache_dir, const char *key_hex,
                         const MirModule *mod, const MirFunc *fn,
                         uint32_t total_insts,
                         const unsigned char *cand_proved,
                         const unsigned char *cand_proved_req,
                         int depth_proved,
                         const char proof_digest[65]);
int vc_cache_try_load(const char *cache_dir, const char *key_hex,
                             const MirModule *mod, const MirFunc *fn,
                             uint32_t total_insts,
                             unsigned char *cand_proved,
                             unsigned char *cand_proved_req,
                             int *cand_depth_proved,
                             char proof_digest_out[65],
                             char *err_buf, size_t err_cap);
int vc_mkdir_p(const char *path);
const char *vc_host_abi_id(const MirModule *mod);
WkyContractStatus verify_func_body(Arena *arena, MirModule *mod,
                                          MirFunc *fn,
                                          const ContractCallGraph *cg,
                                          int fn_idx,
                                          int eff_no_abort,
                                          int eff_total,
                                          int refine_loops, int *can_refine,
                                          unsigned char *cand_proved,
                                          unsigned char *cand_proved_req,
                                          int *cand_depth_proved,
                                          const uint32_t *inst_off,
                                          uint32_t *obs_checked_out,
                                          char proof_digest_out[65],
                                          WkyContractDiag *diag_out,
                                          char *err_buf, size_t err_cap);
int wky_mir_func_requires_is_runtime_evaluable(Arena *arena, const MirModule *mod, const MirFunc *fn);
void interproc_infer_and_verify(Arena *arena, MirModule *mod, const ContractCallGraph *cg,
                                int report_only, WkyContractCacheStats *stats,
                                char *err_buf, size_t err_cap);
const char *callee_effective_req(const MirFunc *callee, int *is_v2_out);
const char *callee_effective_ens(const MirFunc *callee, int *is_v2_out);
void record_inferred_call_site(MirModule *mod, const char *caller, const char *callee,
                               uint32_t line, uint32_t col, uint32_t bb, uint32_t ii,
                               const char *cond_expr, const char *state_note,
                               int discharged, int is_external_or_unproved);
void confirm_inferred_call_sites_for_caller(MirModule *mod, const char *caller, int succeeded,
                                              uint32_t fail_line);
void interproc_finalize_summaries(Arena *arena, MirModule *mod, const ContractCallGraph *cg,
                                  int report_only, WkyContractCacheStats *stats);
WkyContractStatus verify_induction_proof(Arena *arena, const MirModule *mod, MirFunc *fn,
                                         int *cpc_pin_verified,
                                         WkyContractDiag *diag_out,
                                         char *err_buf, size_t err_cap);
int mir_func_has_nested_recursion(const MirFunc *fn, const ContractCallGraph *cg, uint32_t fi);
WkyContractStatus wky_try_lean_nested_rec_fallback(Arena *arena, const MirModule *mod, MirFunc *fn,
                                                   const char *reason, const char *req_thm_kind,
                                                   WkyContractDiag *diag_out,
                                                   char *err_buf, size_t err_cap);
void interproc_count_all_callers(MirModule *mod, const ContractCallGraph *cg);
const WkyMirOpCoverage *wky_mir_opcode_coverage(MirOpcode op);
