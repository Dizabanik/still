#pragma once
/* Auto-split internal header for src/backend/mir_to_llvm.c (verbatim declarations). */

#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#ifdef __APPLE__
#define _DARWIN_C_SOURCE
#endif
#ifdef __APPLE__
#include <sys/sysctl.h>
#endif

#include "backend/mir_backend_internal.h"
#include "still/contract_check.h"
#include "still/delta_expr.h"
#include "support/sha256.h"
#include "wky_runtime_bc.h"
#include "wky_kama_u64_fast_bc.h"
#include <llvm-c/Analysis.h>
#include <llvm-c/BitReader.h>
#include <llvm-c/BitWriter.h>
#include <llvm-c/Error.h>
#include <llvm-c/Linker.h>
#include <llvm-c/Support.h>
#include <llvm-c/Target.h>
#include <llvm-c/Transforms/PassBuilder.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>


/* Cross-unit internal linkage declarations. */
void apply_fast_math(const MirFunc *fn, LLVMValueRef inst);
void attach_param_attrs(MirCodegen *cg, LLVMValueRef ll_fn, const MirFunc *fn, int is_proven_body);
LLVMValueRef build_entry_alloca(MirCodegen *cg, LLVMValueRef fn,
                                       LLVMTypeRef ty, const MirType *mty, const char *name);
void capture_process_arguments(MirCodegen *cg, LLVMValueRef entry);
LLVMValueRef coerce_val(MirCodegen *cg, LLVMValueRef val, LLVMTypeRef dst_ty, int is_signed);
void declare_runtime_helpers(MirCodegen *cg);
void define_enum_layouts(MirCodegen *cg);
void define_struct_bodies(MirCodegen *cg);
int emit_checked_entry_wrapper(MirCodegen *cg, const MirFunc *fn, LLVMValueRef proven_fn,
                                      char *err_buf, size_t err_cap);
void emit_drop_value(MirCodegen *cg, LLVMValueRef ll_fn,
                            LLVMValueRef addr, const MirType *ty, unsigned depth);
LLVMValueRef emit_torch_retain(MirCodegen *cg, LLVMValueRef ptr_val, const MirType *ty);
void emit_torch_free(MirCodegen *cg, LLVMValueRef ptr_val, const MirType *ty);
void emit_main_wrapper(MirCodegen *cg, const MirFunc *fn);
LLVMValueRef emit_numeric_conversion(MirCodegen *cg, LLVMValueRef fn, LLVMValueRef value,
                                             const MirType *from, const MirType *to, int policy);
LLVMValueRef emit_reduction_intrinsic(MirCodegen *cg, LLVMValueRef ll_fn,
                                             const char *op, const MirType *elem_ty,
                                             LLVMValueRef ptr0, LLVMValueRef len0, LLVMValueRef stride0,
                                             LLVMValueRef ptr1, LLVMValueRef len1, LLVMValueRef stride1,
                                             const MirType *ret_ty);
void emit_refinement_check_llvm(MirCodegen *cg, LLVMValueRef ll_fn,
                                       const MirFunc *fn, const char *ref_name,
                                       LLVMValueRef val);
LLVMValueRef emit_sat_op(MirCodegen *cg, const char *op, const MirType *dmt,
                                LLVMValueRef l, LLVMValueRef r);
void emit_secret_entry_barrier_with_params(MirCodegen *cg, LLVMValueRef ll_fn,
                                                  const MirFunc *fn, LLVMValueRef *param_vals);
LLVMValueRef emit_secret_reg_scrub(MirCodegen *cg, LLVMTypeRef rt, LLVMValueRef rv, int use_sret);
void emit_zero_slot(MirCodegen *cg, LLVMValueRef dst, LLVMTypeRef lt);
void emit_copy_slot(MirCodegen *cg, LLVMValueRef dst, LLVMValueRef src, LLVMTypeRef lt);
void emit_secret_zero_slot(MirCodegen *cg, LLVMValueRef dst, LLVMTypeRef lt);
void emit_secret_copy_slot(MirCodegen *cg, LLVMValueRef dst, LLVMValueRef src, LLVMTypeRef lt);
void emit_trap_if(MirCodegen *cg, LLVMValueRef fn, LLVMValueRef cond);
void wky_cg_set_branch_weights(MirCodegen *cg, LLVMValueRef br, uint32_t true_w, uint32_t false_w);
void emit_trap_if_site_msg(MirCodegen *cg, LLVMValueRef fn, LLVMValueRef cond,
                                  LLVMMetadataRef site, const char *msg);
LLVMValueRef emit_vec_pop(MirCodegen *cg, LLVMValueRef ll_fn, LLVMValueRef vec_slot,
                                 const MirType *elem_mir_ty, int proved_nonempty);
void emit_vec_push(MirCodegen *cg, LLVMValueRef ll_fn, LLVMValueRef vec_slot,
                          const MirType *elem_mir_ty, LLVMValueRef elem_val, int proved_no_grow);
LLVMValueRef emit_vec_reserve(MirCodegen *cg, LLVMValueRef ll_fn,
                                    LLVMValueRef vec_slot, const MirType *elem_type,
                                    LLVMValueRef requested);
LLVMTypeRef enum_payload_type(MirCodegen *cg, const MirEnumVariant *variant);
LLVMValueRef eval_sym(MirCodegen *cg, const MirSymExpr *e, LLVMValueRef *slots,
                             const MirFunc *fn);
void extract_slice_ptr_len(MirCodegen *cg, LLVMValueRef addr, const MirType *sty,
                                  LLVMValueRef *ptr_out, LLVMValueRef *len_out);
void extract_slice_ptr_len_stride(MirCodegen *cg, LLVMValueRef addr, const MirType *sty,
                                         LLVMValueRef *ptr_out, LLVMValueRef *len_out,
                                         LLVMValueRef *stride_out);
LLVMTypeRef function_llvm_type(MirCodegen *cg, const MirFunc *fn);
LLVMValueRef get_null_cb_trap_fn(MirCodegen *cg);
LLVMValueRef get_rt_lock_fn(MirCodegen *cg, int is_acq);
LLVMValueRef get_rt_send_u64_fn(MirCodegen *cg);
LLVMValueRef get_rt_conc_fn(MirCodegen *cg, const char *nm, LLVMTypeRef ret, LLVMTypeRef *ps, unsigned pc);
int is_arm64_triple(const char *triple);
int is_float_mir_type(const MirType *t);
int is_llvm_fp(LLVMTypeKind k);
int is_ptr_like_param(const MirType *t, MirAccessMode mode);
int is_signed_mir_type(const MirType *t);
int is_x86_64_triple(const char *triple);
LLVMValueRef load_path(MirCodegen *cg, const MirFunc *fn, LLVMValueRef *slots,
                              const MirPath *p, LLVMValueRef ll_fn);
LLVMValueRef load_path_ex(MirCodegen *cg, const MirFunc *fn, LLVMValueRef *slots,
                                 const MirPath *p, LLVMValueRef ll_fn, int proved_bounds,
                                 uint32_t line, uint32_t col);
int lower_func_body(MirCodegen *cg, const MirFunc *fn, LLVMValueRef ll_fn,
                           int capture_args, char *err_buf, size_t err_cap);
int main_needs_wrapper(const MirFunc *fn);
LLVMValueRef make_const_cstr(MirCodegen *cg, const char *s, size_t len);
char *make_proven_func_name(Arena *arena, const char *name);
LLVMAtomicOrdering map_llvm_atomic_order(WkyMemOrder o);
LLVMAtomicOrdering map_llvm_cmpxchg_fail_order(WkyMemOrder o);
int mir_func_can_skip_entry_ref(const MirModule *mod, const MirFunc *fn);
int mir_func_needs_checked_entry(Arena *arena, const MirModule *mod, const MirFunc *fn);
int mir_local_const_in_block(const MirBlock *blk, uint32_t cur_ii,
                                    uint32_t lid, int64_t *val_out);
int pass_by_ptr(const MirType *t, MirAccessMode mode);
char *resolve_native_triple(const char *override_triple, char *err_buf, size_t err_cap);
LLVMValueRef resolve_path_addr(MirCodegen *cg, const MirFunc *fn, LLVMValueRef *slots,
                                      const MirPath *p, const MirType **out_type, LLVMValueRef ll_fn);
LLVMValueRef resolve_path_addr_ex(MirCodegen *cg, const MirFunc *fn, LLVMValueRef *slots,
                                         const MirPath *p, const MirType **out_type,
                                         LLVMValueRef ll_fn, int proved_bounds,
                                         uint32_t line, uint32_t col);
void set_err(char *err_buf, size_t err_cap, const char *msg);
void synthesize_std_helpers(MirCodegen *cg);
int wky_llvm_loop_version_module(LLVMModuleRef mod);
uint64_t type_byte_size(MirCodegen *cg, LLVMTypeRef ty);
LLVMTypeRef wky_cg_lower_type(MirCodegen *cg, const MirType *t);
LLVMTypeRef wky_cg_slice_type(MirCodegen *cg);
LLVMTypeRef wky_cg_stride_type(MirCodegen *cg);
MirStructLayout *wky_cg_struct_layout(MirCodegen *cg, const char *name);
uint64_t wky_cg_type_align(MirCodegen *cg, const MirType *t);
uint64_t wky_cg_type_size(MirCodegen *cg, const MirType *t);
LLVMTypeRef wky_cg_vec_type(MirCodegen *cg);
LLVMTypeRef wky_cg_box_lambda_type(MirCodegen *cg);
void zero_if_owning(MirCodegen *cg, LLVMValueRef addr, const MirType *ty);
int lower_simd_inst(MirCodegen *cg, const MirFunc *fn, LLVMValueRef *slots,
                    const MirInst *in, LLVMValueRef ll_fn,
                    char *err_buf, size_t err_cap);
const char *wky_llvm_features_for_simd(const char *triple, const char *feat);
