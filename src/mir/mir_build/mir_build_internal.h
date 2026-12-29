#pragma once
/* Auto-split internal header for src/mir/mir_build.c (verbatim declarations). */


#include "still/mir_build.h"
#include "still/diagnostics.h"
#include "still/lexer.h"
#include "still/members.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct AliasEntry {
    const char *name;
    Type *target;
    struct AliasEntry *next;
} AliasEntry;
typedef struct StructAstEntry {
    const char *name;
    ASTNode *decl;
    struct StructAstEntry *next;
} StructAstEntry;
typedef struct OverloadEntry {
    const char *source_name;
    const char *mir_name;
    MirFunc *fn;
    ASTNode *decl;
    struct OverloadEntry *next;
} OverloadEntry;
typedef struct TorchAliasEntry {
    const char *alias;
    const char *full_path;
    struct TorchAliasEntry *next;
} TorchAliasEntry;
typedef struct TorchModelEntry {
    const char *name;
    ASTNode *decl;
    struct TorchModelEntry *base;
    struct TorchModelEntry *next;
} TorchModelEntry;
typedef struct TorchKernelEntry {
    const char *name;
    const char *fwd_name;
    const char *bwd_name;
    int is_f64;
    int arity;
    struct TorchKernelEntry *next;
} TorchKernelEntry;
typedef struct InferGuardEntry {
    uint32_t prev_grad_local;
    uint32_t model_count;
    uint32_t model_locals[16];
    uint32_t prev_train_locals[16];
    uint32_t scope_depth;
    uint32_t line;
    struct InferGuardEntry *next;
} InferGuardEntry;
typedef struct HookGuardEntry {
    uint32_t group_local;
    uint32_t scope_depth;
    uint32_t line;
    struct HookGuardEntry *next;
} HookGuardEntry;
typedef struct {
    Arena *arena;
    MirModule *mod;
    AliasEntry *aliases;
    StructAstEntry *struct_asts;
    OverloadEntry *overloads;
    struct LocalBind *global_orbits;
    uint32_t overload_seq;
    uint32_t hook_seq;
    TorchAliasEntry *torch_aliases;
    TorchModelEntry *torch_models;
    TorchKernelEntry *torch_kernels;
    const char *torch_default_device;
    const char *torch_default_dtype;
    int torch_has_default;
} BuildMod;
typedef struct LocalBind {
    const char *name;
    uint32_t local_id;
    uint32_t scope_depth;
    ASTNode *orbit;
    struct LocalBind *orbit_scope;
    int evaluating;
    struct LocalBind *next;
} LocalBind;
typedef struct ErrDeferEntry {
    ASTNode *stmt;
    uint32_t scope_depth;
    struct ErrDeferEntry *next;
} ErrDeferEntry;
typedef struct DeferCapture {
    const char *name;
    uint32_t snap_local;
    struct DeferCapture *next;
} DeferCapture;
typedef struct DeferEntry {
    ASTNode *stmt;
    uint32_t scope_depth;
    DeferCapture *captures;
    struct DeferEntry *next;
} DeferEntry;
typedef struct TaskScopeEntry {
    uint32_t scope_local;
    uint32_t scope_depth;
    uint32_t line;
    int is_parallel;
    struct TaskScopeEntry *next;
} TaskScopeEntry;
typedef struct LockGuardEntry {
    uint32_t mu_a_ptr;
    uint32_t mu_b_ptr;
    uint32_t scope_depth;
    uint32_t line;
    struct LockGuardEntry *next;
} LockGuardEntry;
typedef struct {
    Arena *arena;
    BuildMod *bm;
    MirModule *mod;
    MirFunc *fn;
    uint32_t cur_bb;
    uint32_t break_bb;
    uint32_t continue_bb;
    uint32_t loop_scope_depth;
    uint32_t scope_depth;
    int has_loop;
    int has_inline_ret;
    uint32_t inline_ret_local;
    uint32_t inline_ret_bb;
    int in_unsafe;
    int in_unchecked;
    int in_errdefer;
    int in_defer;
    LocalBind *binds;
    const char *module_name;
    const ASTNode *evaluated_place;
    MirPath evaluated_path;
    ErrDeferEntry *errdefers;
    DeferEntry *defers;
    TaskScopeEntry *task_scopes;
    LockGuardEntry *lock_guards;
    InferGuardEntry *infer_guards;
    HookGuardEntry *hook_guards;
    TorchModelEntry *active_model;
    MirDiagList *diags;
    uint32_t temp_seq;
} BuildCtx;

/* Cross-unit internal linkage declarations. */
int append_struct_field_path(BuildCtx *ctx, const MirType *base, const char *field,
                                    MirPath *path_inout, uint32_t depth);
void bind_local(BuildCtx *ctx, const char *name, uint32_t id);
uint32_t borrow_call_argument(BuildCtx *ctx, const MirFunc *target, uint32_t param,
                                    MirPath path, const MirType *actual, uint32_t line);
int call_arity_matches(const MirFunc *fn, uint32_t argc);
void check_opaque_value_type(BuildCtx *ctx, const MirType *t, uint32_t line);
void check_orbit_declaration(BuildCtx *ctx, LocalBind *binding, uint32_t line);
void check_union_access(BuildCtx *ctx, const MirPath *p, uint32_t line);
uint32_t checked_conversion(BuildCtx *ctx, MirPath source, MirType *dst, uint32_t line);
MirType *deduce_ast_type(BuildCtx *ctx, ASTNode *n, uint32_t line);
void emit_defers_down_to(BuildCtx *ctx, uint32_t min_depth);
void emit_errdefers_lifo(BuildCtx *ctx);
void emit_scope_drops_down_to(BuildCtx *ctx, uint32_t min_depth, uint32_t line);
uint32_t ensure_bool(BuildCtx *ctx, uint32_t val_id, uint32_t line);
MirFunc *ensure_runtime_print_fn(MirModule *m, const char *name);
MirFunc *ensure_std_fn(MirModule *m, const char *qual);
MirFunc *ensure_stdc_fn(MirModule *m, const char *name);
MirFact *extract_cond_fact(BuildCtx *ctx, ASTNode *cond, int *negated);
int extract_member_chain(const ASTNode *n, char *buf, size_t cap);
int field_index_of(const MirModule *m, const MirType *base, const char *field);
int find_enum_ctor(const MirModule *m, const char *cname, const MirType *hint_ty,
                          const MirEnum **enum_out, uint32_t *var_idx_out);
ASTNode *find_struct_ast(const BuildMod *bm, const char *name);
int int_rank(const MirType *t);
int signed_integer_type(const MirType *t);
uint32_t lower_comparison(BuildCtx *ctx, MirSubOp cmp, uint32_t lhs, uint32_t rhs, uint32_t line);
int integer_fits(const MirType *t, __int128 value);
int integer_fits_u128(const MirType *t, unsigned __int128 mag, int is_neg);
int is_byte_slice_type(const MirType *t);
int is_float_type(const MirType *t);
int is_int_type(const MirType *t);
__int128 literal_integer_value(const MirType *t, int64_t bits);
uint32_t lookup_local(BuildCtx *ctx, const char *name);
uint32_t lookup_or_bind_global(BuildCtx *ctx, const char *name, uint32_t line);
LocalBind *lookup_orbit(BuildCtx *ctx, const char *name);
uint32_t lower_expr(BuildCtx *ctx, ASTNode *n);
uint32_t lower_expr_as(BuildCtx *ctx, ASTNode *n, MirType *expected_ty);
uint32_t lower_slice_value(BuildCtx *ctx, ASTNode *n, uint64_t exact_length, unsigned flags);
void lower_slice_copy_assignment(BuildCtx *ctx, ASTNode *target, ASTNode *source, uint32_t line);
void lower_slice_split(BuildCtx *ctx, ASTNode *split, uint32_t line);
uint32_t lower_slice_split_value(BuildCtx *ctx, ASTNode *split, uint32_t line);
uint32_t lower_slice_endpoint(BuildCtx *ctx, ASTNode *expr, uint32_t line);
void lower_slice_iteration(BuildCtx *ctx, ASTNode *loop, uint32_t line);
uint32_t lower_from_end_index(BuildCtx *ctx, const MirPath *base, ASTNode *object, ASTNode *offset, uint32_t line);
uint32_t lower_expr_as_impl(BuildCtx *ctx, ASTNode *n, MirType *expected_ty);
void lower_index_assignment(BuildCtx *ctx, ASTNode *target, ASTNode *rhs, uint32_t line);
uint32_t lower_match_common(BuildCtx *ctx, ASTNode *n, MirType *expected_ty, int want_value);
int pipeline_try_lower_call(BuildCtx *ctx, ASTNode *n, MirType *expected_ty,
                            uint32_t line, uint32_t *out_local);
uint32_t lower_orbit(BuildCtx *ctx, LocalBind *binding, uint32_t line);
int lower_path(BuildCtx *ctx, ASTNode *n, MirPath *out_path);
void lower_scoped_stmt(BuildCtx *ctx, ASTNode *stmt);
void lower_stmt(BuildCtx *ctx, ASTNode *n);
void lower_stmt_impl(BuildCtx *ctx, ASTNode *n);
MirSymExpr lower_sym_index(BuildCtx *ctx, ASTNode *idx);
MirType *lower_type(BuildCtx *ctx, const Type *t, uint32_t line);
MirType *lower_type_bm(BuildMod *bm, const Type *t, uint32_t line, const char *fn_name);
int map_named_arguments(const MirFunc *fn, ASTNode *const *args, uint32_t argc,
                               uint32_t *source_indices);
const MirGlobal *mir_find_global(const MirModule *m, const char *name);
MirType *mir_path_type(const BuildCtx *ctx, const MirPath *p);
void mir_record_build_error(MirModule *m, MirDiagCode code, uint32_t line,
                                   const char *fn_name, const char *msg);
uint32_t new_temp(BuildCtx *ctx, MirType *type, uint32_t line);
int node_writes_var(const ASTNode *n, const char *name);
MirType *promote_numeric(MirModule *m, MirType *a, MirType *b);
int requires_checked_conversion(const MirType *src, const MirType *dst);
const MirFunc *resolve_overload(BuildCtx *ctx, const char *source_name,
                                       uint32_t argc, MirType **arg_types, ASTNode *const *named_args,
                                const char *module);
const char *resolve_src_file(Arena *a, int raw_line, const char *fallback);
uint32_t resolve_src_line(int raw_line);
int tok_to_subop(int op, int *is_cmp, int *is_wrap);
int validate_callback_type(const MirModule *m, const MirType *t);
MirFunc *ensure_runtime_extern(BuildCtx *ctx, const char *name, MirType *ret,
                               uint32_t argc, MirType **arg_tys, uint32_t line);
/* simd_build.c */
uint32_t simd_elem_bytes(const MirType *t);
uint32_t simd_resolve_lanes(const MirModule *m, const MirFunc *fn, const MirType *elem,
                            uint64_t lanes, int is_native);
MirType *simd_lower_type(BuildCtx *ctx, const Type *t, uint32_t line);
MirType *simd_lower_type_bm(BuildMod *bm, const Type *t, uint32_t line, const char *fn_name);
uint32_t simd_splat_value(BuildCtx *ctx, uint32_t scalar_id, MirType *vec_ty, uint32_t line);
int simd_try_lower_expr_as(BuildCtx *ctx, ASTNode *n, MirType *expected_ty, uint32_t *out_id);
int simd_try_lower_binop(BuildCtx *ctx, ASTNode *n, int op, uint32_t l, MirType *lt,
                         uint32_t r, MirType *rt, uint32_t line, uint32_t *out_id);
int simd_try_lower_assign(BuildCtx *ctx, ASTNode *target, ASTNode *value, uint32_t line);
void simd_lower_for(BuildCtx *ctx, ASTNode *n, uint32_t line);
int simd_try_lower_call(BuildCtx *ctx, const char *cname, ASTNode *n, MirType *expected_ty,
                        uint32_t line, uint32_t *out_id);
int simd_try_lower_member(BuildCtx *ctx, ASTNode *n, uint32_t line, uint32_t *out_id);
int simd_try_lower_index(BuildCtx *ctx, ASTNode *n, uint32_t line, uint32_t *out_id);
int simd_try_lower_shuffle(BuildCtx *ctx, ASTNode *n, uint32_t line, uint32_t *out_id);
int simd_try_lower_ternary(BuildCtx *ctx, ASTNode *n, uint32_t line, uint32_t *out_id);
/* torch_build.c & torch_kernel.c */
MirType *torch_lower_type_bm(BuildMod *bm, const Type *t);
void torch_register_import(BuildMod *bm, ASTNode *n);
void torch_register_default(BuildMod *bm, ASTNode *n);
void torch_register_model(BuildMod *bm, ASTNode *n);
void torch_emit_default_init(BuildCtx *ctx, uint32_t line);
void torch_emit_infer_restore(BuildCtx *ctx, InferGuardEntry *ig);
void torch_emit_hook_restore(BuildCtx *ctx, HookGuardEntry *hg);
int torch_try_lower_for_module_list(BuildCtx *ctx, ASTNode *n, uint32_t line);
void torch_link_model_bases(BuildMod *bm);
int torch_extract_ns_call(const BuildMod *bm, ASTNode *callee, char *ns_buf, size_t ns_cap, const char **fn_out);
uint32_t torch_lower_ns_call_full(BuildCtx *ctx, const char *ns, const char *fnm,
                                  ASTNode *args, uint32_t line, int *handled);
uint32_t torch_lower_method_full(BuildCtx *ctx, const MirType *ot, uint32_t self,
                                 const char *mem, ASTNode *args, uint32_t line, int *handled);
int torch_try_lower_model_var(BuildCtx *ctx, const char *name, uint32_t line, uint32_t *out_id);
int torch_try_lower_model_assign(BuildCtx *ctx, ASTNode *target, ASTNode *value, uint32_t line);
int torch_try_lower_expr(BuildCtx *ctx, ASTNode *n, MirType *expected_ty, uint32_t *out_id);
int torch_try_lower_stmt(BuildCtx *ctx, ASTNode *n);
int torch_try_lower_binop(BuildCtx *ctx, ASTNode *n, int op, uint32_t l, MirType *lt,
                          uint32_t r, MirType *rt, uint32_t line, uint32_t *out_id);
int torch_try_lower_call(BuildCtx *ctx, ASTNode *n, MirType *expected_ty,
                         uint32_t line, uint32_t *out_id);
int torch_try_lower_member(BuildCtx *ctx, ASTNode *n, uint32_t line, uint32_t *out_id);
MirType *torch_deduce_module_member_type(BuildCtx *ctx, const MirType *ot, const char *mem, uint32_t line);
int torch_try_lower_index(BuildCtx *ctx, ASTNode *n, uint32_t line, uint32_t *out_id);
void torch_check_param_shapes(BuildCtx *ctx);
void torch_check_var_shape(BuildCtx *ctx, uint32_t var_id, const MirType *decl_ty,
                           const char *var_name, uint32_t line);
void torch_synthesize_model_ctor(BuildMod *bm, TorchModelEntry *tm, MirDiagList *diags);
TorchModelEntry *torch_find_model(const BuildMod *bm, const char *name);
const char *torch_resolve_alias(const BuildMod *bm, const char *alias);
void torch_synthesize_kernel(BuildMod *bm, MirFunc *fn, ASTNode *decl, MirDiagList *diags);
TorchKernelEntry *torch_find_kernel(const BuildMod *bm, const char *name);
int torch_try_lower_kernel_scalar_call(BuildCtx *ctx, const char *cname, ASTNode *args,
                                       MirType *expected_ty, uint32_t line, uint32_t *out_id);
void torch_lower_kernel_body(BuildMod *bm, MirFunc *fn, ASTNode *decl, MirDiagList *diags);
MirFunc *torch_ensure_extern(MirModule *m, const char *name, MirType *ret,
                             uint32_t argc, MirType **arg_tys, MirAccessMode *modes);
uint32_t torch_emit_call(BuildCtx *ctx, const char *name, MirType *ret,
                         uint32_t argc, MirType **arg_tys, MirAccessMode *modes,
                         uint32_t *arg_locals, uint32_t line);
