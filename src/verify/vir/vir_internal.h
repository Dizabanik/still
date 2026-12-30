#pragma once
/* Auto-split internal header for src/verify/vir.c (verbatim declarations). */

#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif

#include "still/vir.h"
#include "still/alethe_carcara.h"
#include "still/delta_expr.h"
#include "support/sha256.h"
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define VIR_SCALAR_ARR_MAX 16u

typedef struct VirVal_s {
    const char *sym;
    uint32_t width;
    int is_signed;
    int is_bool;
    int is_float;
    int is_array;
    int is_scalar_arr;
    int is_slice;
    int is_vec;
    const char *slice_len;
    const char *slice_base;
    const char *vec_cap;
    uint32_t slice_src_local; /* backing local for subslice views, or MIR_NO_LOCAL */
    const char *sub_lo;       /* offset relative to backing local at subslice creation */
    int is_full_sub;          /* 1 iff subslice covers [0, backing.len) */
    int is_struct;
    const MirStruct *st;
    int is_result;
    int is_option;
    const char *res_ok;
    uint32_t ok_w;
    int ok_sgn;
    int ok_bool;
    const struct VirVal_s *ok_val;
    const char *res_err;
    uint32_t err_w;
    int err_sgn;
    int err_bool;
    const struct VirVal_s *err_val;
    uint64_t array_len;
    const char *elems[VIR_SCALAR_ARR_MAX];
    int valid;
} VirVal;
typedef struct {
    uint32_t from_bb;
    const char *pc;
    uint32_t assume;
    VirVal *vals;
} VirEdge;
typedef struct {
    VirObligation *items;
    uint32_t count;
    uint32_t cap;
} VirObVec;
typedef struct {
    const char **items;
    uint32_t count;
    uint32_t cap;
} StrArr;
/* --- Natural-loop analysis (dominators + backedges + mod_locals) --- */
typedef struct {
    uint32_t header_bb;
    unsigned char *in_loop;    /* [nb] */
    unsigned char *mod_locals; /* [lc] */
    const char *inv_expr;
    const char *dec_expr;
    const char *entry_dec_smt;
    int dec_checked;
} VirLoop;

/* Cross-unit internal linkage declarations. */
void add_ob(Arena *arena, VirObVec *obs, const MirFunc *fn, const char mir_sha[65],
                   uint32_t bi, uint32_t ii, MirOpcode op, MirSubOp sub,
                   uint32_t width, int is_signed, uint32_t line, uint32_t col,
                   VirObKind kind, const char *operands_sig, const char *pc,
                   const VirVal *entry_vals, const VirVal *cur_vals,
                   const char *pred, uint32_t assume_mask);
void add_ob_lim(Arena *arena, VirObVec *obs, uint32_t decl_limit,
                       const MirFunc *fn, const char mir_sha[65],
                       uint32_t bi, uint32_t ii, MirOpcode op, MirSubOp sub,
                       uint32_t width, int is_signed, uint32_t line, uint32_t col,
                       VirObKind kind, const char *operands_sig, const char *pc,
                       const VirVal *entry_vals, const VirVal *cur_vals,
                       const char *pred, uint32_t assume_mask);
int build_env_subst(Arena *arena, const MirFunc *fn, const VirVal *vals,
                           int include_all_locals,
                           const char *ret_sym, int has_ret,
                           const char *const *post_syms,
                           VirArithMode mode,
                           DxVar **vars_out, uint32_t *vc_out,
                           DxSubst **subs_out, uint32_t *sc_out);
int build_env_subst_res_val(Arena *arena, const MirFunc *fn, const VirVal *vals,
                            int include_all_locals,
                            const char *ret_sym, int has_ret,
                            const VirVal *ret_val,
                            const MirType *ret_ty_override,
                            const char *const *post_syms,
                            const VirVal *post_vals,
                            VirArithMode mode,
                            DxVar **vars_out, uint32_t *vc_out,
                            DxSubst **subs_out, uint32_t *sc_out);
int build_env_subst_res(Arena *arena, const MirFunc *fn, const VirVal *vals,
                        int include_all_locals,
                        const char *ret_sym, int has_ret,
                        const MirType *ret_ty_override,
                        const char *const *post_syms,
                        const VirVal *post_vals,
                        VirArithMode mode,
                        DxVar **vars_out, uint32_t *vc_out,
                        DxSubst **subs_out, uint32_t *sc_out);
int build_env_subst_ex(Arena *arena, const MirFunc *fn, const VirVal *vals,
                              int include_all_locals,
                              const char *ret_sym, int has_ret,
                              const char *const *post_syms,
                              const VirVal *post_vals,
                              VirArithMode mode,
                              DxVar **vars_out, uint32_t *vc_out,
                              DxSubst **subs_out, uint32_t *sc_out);
int check_no_ghost_leak(const MirFunc *fn, const MirInst *in, uint32_t lc,
                               char *err_buf, size_t err_cap);
void compute_state_digest(uint32_t lc, const VirVal *entry_vals, const VirVal *cur_vals,
                                 char out_hex[65]);
int wkyvir_find_backedge_loop(const VirLoop *loops, uint32_t lcnt, uint32_t from, uint32_t to);
int find_loop_by_header(const VirLoop *loops, uint32_t lcnt, uint32_t b);
void find_vir_loops(Arena *arena, const MirFunc *fn, VirLoop **loops_out, uint32_t *cnt_out);
const char *indep_arith_pred(Arena *arena, VirArithMode mode,
                                    MirSubOp sub, uint32_t w, int sgn,
                                    const char *ls, const char *rs,
                                    uint32_t src_w, int src_sgn,
                                    VirObKind kind);
void int_bounds_signed(uint32_t w, int64_t *lo, int64_t *hi);
uint64_t int_max_unsigned(uint32_t w);
const char *measure_ge0(Arena *arena, VirArithMode mode, const char *m);
const char *measure_lt(Arena *arena, VirArithMode mode, const char *next_m, const char *cur_m);
int wkyvir_mir_func_may_fault(const MirFunc *fn);
void push_vir_edge(Arena *arena, VirEdge **arr, uint32_t *cnt, uint32_t *cap,
                          uint32_t dst, uint32_t from_bb, const char *pc, uint32_t assume,
                          uint32_t lc, const VirVal *vals);
const char *smt_int_lit(Arena *arena, int64_t v);
const char *smt_uint_lit(Arena *arena, uint64_t v);
const char *vir_smt_signed_min(Arena *arena, uint32_t w);
const char *vir_smt_signed_max(Arena *arena, uint32_t w);
const char *vir_smt_unsigned_max(Arena *arena, uint32_t w);
const char *vir_bv_min_signed_str(Arena *arena, uint32_t w);
const char *vir_bv_all_ones_str(Arena *arena, uint32_t w);
void strarr_push(StrArr *v, const char *s);
int topo_with_loops(const MirFunc *fn, const VirLoop *loops, uint32_t lcnt,
                           uint32_t *order_out, uint32_t *n_out,
                           char *err_buf, size_t err_cap);
const char *vir_arr_sort_str(Arena *arena, uint32_t ew, int ebool);
int vir_array_info(const MirType *ty, uint64_t *len_out, uint32_t *ew_out, int *esgn_out, int *ebool_out);
int vir_slice_info(const MirType *ty, uint32_t *ew_out, int *esgn_out, int *ebool_out);
int vir_vec_info(const MirType *ty, uint32_t *ew_out, int *esgn_out, int *ebool_out);
int vir_res_payload_ok(const MirModule *mod, const MirType *ty, VirArithMode mode);
int vir_res_ty_supported(const MirModule *mod, const MirType *ty, VirArithMode mode);
int vir_opt_ty_supported(const MirModule *mod, const MirType *ty, VirArithMode mode);
const char *vir_slice_endpoint64(Arena *arena, const VirVal *vals, uint32_t lc, const MirPath *p);
int vir_resolve_dyn_range(Arena *arena, const VirVal *vals, uint32_t lc, const MirPath *rng_path,
                          const char *base, int is_clamp, int is_vec,
                          const char **lo_out, const char **end_out,
                          const char **bounds_out, const char **has_step_out,
                          const char **step_out, const char **removed_out);
int vir_resolve_slice_sub_bounds(Arena *arena, const MirInst *in, const VirVal *vals, uint32_t lc,
                                 const char *base, const char **lo_out, const char **len_out,
                                 const char **bounds_out, char *err_buf, size_t err_cap);
int vir_resolve_vec_edit_bounds(Arena *arena, const MirInst *in, const VirVal *vals, uint32_t lc,
                                const char *vlen, const char *vcap, const char *added,
                                unsigned kind, unsigned flags,
                                const char **lo_out, const char **hi_out,
                                const char **step_out, const char **has_step_out,
                                const char **new_len_out, const char **bounds_out,
                                const char **fits_cap_out);
const char *vir_bv_coerce(Arena *arena, const VirVal *v, uint32_t dst_w, int dst_bool);
int vir_build_ref_pred(Arena *arena, const MirModule *mod, const char *ref_name,
                              const VirVal *v, VirArithMode mode,
                              const char **pred_out, char *err_buf, size_t err_cap);
int vir_build_struct_inv_pred(Arena *arena, const MirModule *mod, const MirStruct *st,
                                     const VirVal *v, VirArithMode mode,
                                     const char **pred_out, char *err_buf, size_t err_cap);
const char *const *vir_clone_elems(Arena *arena, const VirVal *v);
void vir_compute_func_mir_sha256(Arena *arena, const MirFunc *fn, char out_hex[65]);
const char *vir_const_str(Arena *arena, VirArithMode mode, int64_t val, uint32_t w, int is_signed);
const char *vir_const_str_inst(Arena *arena, VirArithMode mode, const MirInst *in, uint32_t w, int is_signed);
char *vir_dx_to_measure_str(Arena *arena, VirArithMode mode,
                                   const DxNode *n, const DxSubst *subs, uint32_t sc);
char *vir_dx_to_str(Arena *arena, const DxNode *n, const DxSubst *subs, uint32_t sc);
int vir_extract_expected_obligations(Arena *arena, const MirModule *mod, const MirFunc *fn,
                                     VirArithMode mode, VirObligation **expected_out,
                                     uint32_t *count_out, char *err_buf, size_t err_cap);
char *vir_fmt(Arena *arena, const char *fmt, ...);
int vir_is_recursive_edge(const MirModule *mod, const MirFunc *caller, const MirFunc *callee);
int vir_lower_func(Arena *arena, const MirModule *mod, const MirFunc *fn,
                   VirArithMode mode, VirFunc *out_vf, char *err_buf, size_t err_cap);
const char *vir_ob_kind_name(VirObKind k);
int vir_op_is_math_int_ok(MirOpcode op, MirSubOp sub);
int vir_proj_idx64(Arena *arena, const MirSymExpr *ix, uint32_t lc,
                          const VirVal *vals, const char **out_idx64);
int vir_scalar_info(const MirType *ty, uint32_t *width_out, int *signed_out, int *is_bool_out);
int vir_scalar_info_ex(const MirType *ty, uint32_t *width_out, int *signed_out,
                              int *is_bool_out, int *is_float_out);
const char *vir_sort_str(Arena *arena, VirArithMode mode, uint32_t w, int is_bool);
int vir_static_call_depth(const MirModule *mod, const MirFunc *fn,
                                 const MirFunc **stack, uint32_t depth,
                                 unsigned long long *max_out);
int vir_struct_all_fields_valid(const VirVal *v);
int vir_struct_has_inv(const MirStruct *st);
int vir_struct_info(const MirModule *mod, const MirType *ty, const MirStruct **st_out);
void virobvec_push(VirObVec *v, VirObligation ob);
