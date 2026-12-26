/* SPDX-License-Identifier: Apache-2.0 */
/* C11 ABI wrapper over LibTorch for Whisky's first-class PyTorch integration. */
#ifndef WKY_TORCH_H
#define WKY_TORCH_H

#include <stdint.h>
#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct WkyTensor WkyTensor;
typedef struct WkyModule WkyModule;
typedef struct WkyOptim WkyOptim;
typedef struct WkyDataLoader WkyDataLoader;
typedef struct WkyHookGroup WkyHookGroup;

typedef WkyTensor *(*WkyForwardFn)(WkyModule *self, WkyTensor *x);
typedef WkyTensor *(*WkyHookBeforeFn)(void *env, int64_t idx, WkyTensor *x);
typedef WkyTensor *(*WkyHookAfterFn)(void *env, int64_t idx, WkyTensor *x, WkyTensor *out);
typedef WkyTensor *(*WkyHookGrad1Fn)(void *env, int64_t idx, WkyTensor *g_out);
typedef WkyTensor *(*WkyHookGrad2Fn)(void *env, int64_t idx, WkyTensor *g_in, WkyTensor *g_out);

typedef enum {
    WKY_DEV_CPU  = 0,
    WKY_DEV_CUDA = 1,
    WKY_DEV_MPS  = 2
} WkyDeviceKind;

typedef enum {
    WKY_DTYPE_F32  = 0,
    WKY_DTYPE_F64  = 1,
    WKY_DTYPE_F16  = 2,
    WKY_DTYPE_BF16 = 3,
    WKY_DTYPE_I64  = 4,
    WKY_DTYPE_I32  = 5,
    WKY_DTYPE_I16  = 6,
    WKY_DTYPE_I8   = 7,
    WKY_DTYPE_U8   = 8,
    WKY_DTYPE_BOOL = 9
} WkyDtypeKind;

typedef void (*WkyKernel1FwdFn)(const float *x, float *out, int64_t n);
typedef void (*WkyKernel1BwdFn)(const float *x, const float *dy, float *dx, int64_t n);
typedef void (*WkyKernel2FwdFn)(const float *a, const float *b, float *out, int64_t n);
typedef void (*WkyKernel2BwdFn)(const float *a, const float *b, const float *dy,
                                float *da, float *db, int64_t n);
typedef void (*WkyKernel1FwdF64Fn)(const double *x, double *out, int64_t n);
typedef void (*WkyKernel1BwdF64Fn)(const double *x, const double *dy, double *dx, int64_t n);

/* Global / scoped defaults (`default device = ..., dtype = ...;`) */
void wky_torch_set_default(int32_t device, int32_t dtype);
int32_t wky_torch_get_default_device(void);
int32_t wky_torch_get_default_dtype(void);
int32_t wky_torch_device_available(int32_t device);
void wky_torch_manual_seed(int64_t seed);
void wky_torch_empty_cache(void);

/* Autograd guard (`infer (net) { ... }`) */
int32_t wky_torch_is_grad_enabled(void);
int32_t wky_torch_set_grad_enabled(int32_t enabled);

/* Refcount / lifetime (wired into Whisky MIR_OP_DROP & handle copies) */
WkyTensor *wky_tensor_retain(WkyTensor *t);
void wky_tensor_free(WkyTensor *t);

/* Creation */
WkyTensor *wky_tensor_zeros(const int64_t *dims, int64_t ndim, int32_t device, int32_t dtype);
WkyTensor *wky_tensor_ones(const int64_t *dims, int64_t ndim, int32_t device, int32_t dtype);
WkyTensor *wky_tensor_randn(const int64_t *dims, int64_t ndim, int32_t device, int32_t dtype);
WkyTensor *wky_tensor_rand(const int64_t *dims, int64_t ndim, int32_t device, int32_t dtype);
WkyTensor *wky_tensor_full(const int64_t *dims, int64_t ndim, double value, int32_t device, int32_t dtype);
WkyTensor *wky_tensor_empty(const int64_t *dims, int64_t ndim, int32_t device, int32_t dtype);
WkyTensor *wky_tensor_eye(int64_t n, int32_t device, int32_t dtype);
WkyTensor *wky_tensor_arange(double start, double end, double step, int32_t device, int32_t dtype);
WkyTensor *wky_tensor_linspace(double start, double end, int64_t steps, int32_t device, int32_t dtype);
WkyTensor *wky_tensor_from_f32(const float *data, const int64_t *dims, int64_t ndim, int32_t device, int32_t dtype);
WkyTensor *wky_tensor_from_f64(const double *data, const int64_t *dims, int64_t ndim, int32_t device, int32_t dtype);
WkyTensor *wky_tensor_from_i64(const int64_t *data, const int64_t *dims, int64_t ndim, int32_t device, int32_t dtype);
WkyTensor *wky_tensor_zeros_like(WkyTensor *t);
WkyTensor *wky_tensor_ones_like(WkyTensor *t);
WkyTensor *wky_tensor_randn_like(WkyTensor *t);

/* Metadata & host extraction */
int64_t wky_tensor_ndim(const WkyTensor *t);
int64_t wky_tensor_shape_dim(const WkyTensor *t, int64_t dim);
int64_t wky_tensor_numel(const WkyTensor *t);
int32_t wky_tensor_device(const WkyTensor *t);
int32_t wky_tensor_dtype(const WkyTensor *t);
int32_t wky_tensor_requires_grad(const WkyTensor *t);
WkyTensor *wky_tensor_set_requires_grad(WkyTensor *t, int32_t req);
WkyTensor *wky_tensor_to(WkyTensor *t, int32_t device, int32_t dtype);
WkyTensor *wky_tensor_clone(WkyTensor *t);
WkyTensor *wky_tensor_detach(WkyTensor *t);
WkyTensor *wky_tensor_contiguous(WkyTensor *t);
double wky_tensor_item_f64(const WkyTensor *t);
int64_t wky_tensor_item_i64(const WkyTensor *t);
int32_t wky_tensor_copy_f32(const WkyTensor *t, float *out, int64_t max_elems);
int32_t wky_tensor_copy_f64(const WkyTensor *t, double *out, int64_t max_elems);
int32_t wky_tensor_allclose(const WkyTensor *a, const WkyTensor *b, double rtol, double atol);
void wky_tensor_print(const WkyTensor *t);
void wky_tensor_check_shape(const WkyTensor *t, const int64_t *dims, int64_t ndim, const char *ctx);
void wky_tensor_check_shared_dim(const WkyTensor *first, int64_t first_axis,
                                 const WkyTensor *other, int64_t other_axis,
                                 const char *symbol, const char *site);

/* Arithmetic, `@` matmul, comparisons, math */
WkyTensor *wky_tensor_add(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_sub(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_mul(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_div(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_matmul(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_matmul_at(WkyTensor *a, WkyTensor *b, const char *site);
WkyTensor *wky_tensor_add_scalar(WkyTensor *a, double s);
WkyTensor *wky_tensor_sub_scalar(WkyTensor *a, double s);
WkyTensor *wky_tensor_rsub_scalar(double s, WkyTensor *a);
WkyTensor *wky_tensor_mul_scalar(WkyTensor *a, double s);
WkyTensor *wky_tensor_div_scalar(WkyTensor *a, double s);
WkyTensor *wky_tensor_rdiv_scalar(double s, WkyTensor *a);
WkyTensor *wky_tensor_pow_scalar(WkyTensor *a, double s);
WkyTensor *wky_tensor_neg(WkyTensor *a);
WkyTensor *wky_tensor_sqrt(WkyTensor *a);
WkyTensor *wky_tensor_exp(WkyTensor *a);
WkyTensor *wky_tensor_log(WkyTensor *a);
WkyTensor *wky_tensor_abs(WkyTensor *a);
WkyTensor *wky_tensor_sin(WkyTensor *a);
WkyTensor *wky_tensor_cos(WkyTensor *a);
WkyTensor *wky_tensor_tanh(WkyTensor *a);
WkyTensor *wky_tensor_clamp(WkyTensor *a, double lo, double hi);
WkyTensor *wky_tensor_eq(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_ne(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_lt(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_le(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_gt(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_ge(WkyTensor *a, WkyTensor *b);

/* Reductions */
WkyTensor *wky_tensor_sum(WkyTensor *a);
WkyTensor *wky_tensor_sum_dim(WkyTensor *a, int64_t dim, int32_t keepdim);
WkyTensor *wky_tensor_sum_dims(WkyTensor *a, const int64_t *dims, int64_t ndim, int32_t keepdim);
WkyTensor *wky_tensor_mean(WkyTensor *a);
WkyTensor *wky_tensor_mean_dim(WkyTensor *a, int64_t dim, int32_t keepdim);
WkyTensor *wky_tensor_mean_dims(WkyTensor *a, const int64_t *dims, int64_t ndim, int32_t keepdim);
WkyTensor *wky_tensor_max(WkyTensor *a);
WkyTensor *wky_tensor_max_dim(WkyTensor *a, int64_t dim, int32_t keepdim);
WkyTensor *wky_tensor_min(WkyTensor *a);
WkyTensor *wky_tensor_min_dim(WkyTensor *a, int64_t dim, int32_t keepdim);
WkyTensor *wky_tensor_argmax(WkyTensor *a, int64_t dim);
WkyTensor *wky_tensor_argmin(WkyTensor *a, int64_t dim);

/* Shape ops & indexing */
WkyTensor *wky_tensor_reshape(WkyTensor *a, const int64_t *dims, int64_t ndim);
WkyTensor *wky_tensor_permute(WkyTensor *a, const int64_t *dims, int64_t ndim);
WkyTensor *wky_tensor_transpose(WkyTensor *a, int64_t dim0, int64_t dim1);
WkyTensor *wky_tensor_squeeze(WkyTensor *a, int64_t dim);
WkyTensor *wky_tensor_unsqueeze(WkyTensor *a, int64_t dim);
WkyTensor *wky_tensor_flatten(WkyTensor *a, int64_t start_dim, int64_t end_dim);
WkyTensor *wky_tensor_cat(WkyTensor *const *tensors, int64_t count, int64_t dim);
WkyTensor *wky_tensor_stack(WkyTensor *const *tensors, int64_t count, int64_t dim);
WkyTensor *wky_tensor_index_int(WkyTensor *a, int64_t idx);
WkyTensor *wky_tensor_index_int_at(WkyTensor *a, int64_t idx, const char *site);
WkyTensor *wky_tensor_index_select(WkyTensor *a, int64_t dim, WkyTensor *index);
WkyTensor *wky_tensor_tril(WkyTensor *a, int64_t diagonal);
WkyTensor *wky_tensor_triu(WkyTensor *a, int64_t diagonal);
WkyTensor *wky_tensor_std(WkyTensor *a);
WkyTensor *wky_tensor_std_dim(WkyTensor *a, int64_t dim, int32_t keepdim);

/* Unified `ein` engine (supports axis contraction, permute, transpose, and `(h,d)` merges/splits) */
WkyTensor *wky_tensor_ein1(const char *equation, WkyTensor *a,
                           const int64_t *split_dims, int64_t split_count);
WkyTensor *wky_tensor_ein2(const char *equation, WkyTensor *a, WkyTensor *b,
                           const int64_t *split_dims, int64_t split_count);

/* Autograd */
void wky_tensor_backward(WkyTensor *loss);
WkyTensor *wky_tensor_grad(const WkyTensor *t);
void wky_tensor_zero_grad(WkyTensor *t);

/* torch.nn.functional (F.*) */
WkyTensor *wky_f_relu(WkyTensor *x);
WkyTensor *wky_f_gelu(WkyTensor *x);
WkyTensor *wky_f_silu(WkyTensor *x);
WkyTensor *wky_f_leaky_relu(WkyTensor *x, double neg_slope);
WkyTensor *wky_f_sigmoid(WkyTensor *x);
WkyTensor *wky_f_softplus(WkyTensor *x);
WkyTensor *wky_f_tanh(WkyTensor *x);
WkyTensor *wky_f_softmax(WkyTensor *x, int64_t dim);
WkyTensor *wky_f_log_softmax(WkyTensor *x, int64_t dim);
WkyTensor *wky_f_cross_entropy(WkyTensor *logits, WkyTensor *targets);
WkyTensor *wky_f_mse_loss(WkyTensor *pred, WkyTensor *target);
WkyTensor *wky_f_l1_loss(WkyTensor *pred, WkyTensor *target);
WkyTensor *wky_f_bce_with_logits(WkyTensor *logits, WkyTensor *target);
WkyTensor *wky_f_dropout(WkyTensor *x, double p, int32_t training);
WkyTensor *wky_f_linear(WkyTensor *x, WkyTensor *weight, WkyTensor *bias);
WkyTensor *wky_f_layer_norm(WkyTensor *x, const int64_t *norm_shape, int64_t ndim,
                            WkyTensor *weight, WkyTensor *bias, double eps);
WkyTensor *wky_f_embedding(WkyTensor *idx, WkyTensor *weight);
WkyTensor *wky_f_conv2d(WkyTensor *x, WkyTensor *weight, WkyTensor *bias,
                        int64_t stride, int64_t padding);
WkyTensor *wky_f_max_pool2d(WkyTensor *x, int64_t kernel, int64_t stride, int64_t padding);
WkyTensor *wky_f_sdpa(WkyTensor *q, WkyTensor *k, WkyTensor *v, int32_t is_causal);

/* Custom fused @kernel dispatch + autograd */
WkyTensor *wky_tensor_apply_kernel1_f32(WkyTensor *x, WkyKernel1FwdFn fwd, WkyKernel1BwdFn bwd, const char *name);
WkyTensor *wky_tensor_apply_kernel1_f64(WkyTensor *x, WkyKernel1FwdF64Fn fwd, WkyKernel1BwdF64Fn bwd, const char *name);
WkyTensor *wky_tensor_apply_kernel2_f32(WkyTensor *a, WkyTensor *b, WkyKernel2FwdFn fwd, WkyKernel2BwdFn bwd, const char *name);

/* torch.nn modules & user `model` registry */
WkyModule *wky_module_new(void);
WkyModule *wky_module_retain(WkyModule *m);
void wky_module_free(WkyModule *m);
void wky_module_register_param(WkyModule *m, const char *name, WkyTensor *p);
void wky_module_register_buffer(WkyModule *m, const char *name, WkyTensor *t);
void wky_module_register_cache(WkyModule *m, const char *name, WkyTensor *t);
void wky_module_register_submodule(WkyModule *m, const char *name, WkyModule *sub);
void wky_module_register_submodule_idx(WkyModule *m, int64_t idx, WkyModule *sub);
void wky_module_train(WkyModule *m);
void wky_module_eval(WkyModule *m);
int32_t wky_module_is_training(const WkyModule *m);
void wky_module_set_training(WkyModule *m, int32_t training);
void wky_module_to(WkyModule *m, int32_t device, int32_t dtype);
void wky_module_zero_grad(WkyModule *m);
WkyTensor *wky_module_forward(WkyModule *m, WkyTensor *x);
WkyTensor *wky_module_call_forward(WkyModule *m, WkyTensor *x);
WkyTensor *wky_module_call_builtin_forward(WkyModule *m, WkyTensor *x);
void wky_module_set_forward_fn(WkyModule *m, WkyForwardFn fn);
int64_t wky_module_child_count(const WkyModule *m);
WkyModule *wky_module_get_child_at(WkyModule *m, int64_t idx);
void wky_module_mark_overridden(WkyModule *m, const char *name);
WkyTensor *wky_module_get_param(WkyModule *m, const char *name);
WkyTensor *wky_module_get_buffer(WkyModule *m, const char *name);
WkyTensor *wky_module_get_cache(WkyModule *m, const char *name);
void wky_module_set_buffer(WkyModule *m, const char *name, WkyTensor *t);
void wky_module_set_cache(WkyModule *m, const char *name, WkyTensor *t);
WkyModule *wky_module_get_submodule(WkyModule *m, const char *name);
void wky_module_set_meta_i64(WkyModule *m, const char *name, int64_t val);
int64_t wky_module_get_meta_i64(const WkyModule *m, const char *name);
void wky_module_set_meta_f64(WkyModule *m, const char *name, double val);
double wky_module_get_meta_f64(const WkyModule *m, const char *name);
void wky_module_set_meta_bool(WkyModule *m, const char *name, int32_t val);
int32_t wky_module_get_meta_bool(const WkyModule *m, const char *name);
void wky_module_set_meta_str(WkyModule *m, const char *name, const char *data, int64_t len);
const char *wky_module_get_meta_str(const WkyModule *m, const char *name);
int64_t wky_module_get_meta_str_len(const WkyModule *m, const char *name);
int64_t wky_module_param_count(const WkyModule *m);
void wky_module_save_safetensors(const WkyModule *m, const char *path);
void wky_module_load_safetensors(WkyModule *m, const char *path);
void wky_module_load_base_safetensors(WkyModule *m, const char *path);

/* Scoped hooks (`hook before|after|grad ... { ... }`) */
WkyHookGroup *wky_hook_group_new(void);
void wky_hook_group_add_module_hook(WkyHookGroup *g, WkyModule *m, int32_t kind, int32_t arity,
                                    int64_t idx, void *fn, void *env);
void wky_hook_group_add_tensor_hook(WkyHookGroup *g, WkyTensor *t, int64_t idx,
                                    WkyHookGrad1Fn fn, void *env);
void wky_hook_group_release(WkyHookGroup *g);

WkyModule *wky_nn_linear(int64_t in_features, int64_t out_features, int32_t bias);
WkyModule *wky_nn_conv2d(int64_t in_ch, int64_t out_ch, int64_t kernel, int64_t stride, int64_t padding, int32_t bias);
WkyModule *wky_nn_embedding(int64_t num_embeddings, int64_t embedding_dim);
WkyModule *wky_nn_layernorm(int64_t normalized_dim, double eps);
WkyModule *wky_nn_rmsnorm(int64_t normalized_dim, double eps);
WkyModule *wky_nn_dropout(double p);
WkyModule *wky_nn_relu(void);
WkyModule *wky_nn_gelu(void);
WkyModule *wky_nn_silu(void);
WkyModule *wky_nn_tanh(void);
WkyModule *wky_nn_sigmoid(void);
WkyModule *wky_nn_identity(void);

/* torch.optim */
WkyOptim *wky_optim_sgd(WkyModule *m, double lr, double momentum, double weight_decay);
WkyOptim *wky_optim_adam(WkyModule *m, double lr, double beta1, double beta2, double eps, double weight_decay);
WkyOptim *wky_optim_adamw(WkyModule *m, double lr, double beta1, double beta2, double eps, double weight_decay);
WkyOptim *wky_optim_retain(WkyOptim *opt);
void wky_optim_free(WkyOptim *opt);
void wky_optim_zero_grad(WkyOptim *opt);
void wky_optim_step(WkyOptim *opt);

/* torch.load_data / DataLoader */
WkyDataLoader *wky_load_data(const char *spec, int64_t batch_size, int32_t shuffle);
WkyDataLoader *wky_dataloader_from_tensors(WkyTensor *x, WkyTensor *y, int64_t batch_size, int32_t shuffle);
WkyDataLoader *wky_dataloader_retain(WkyDataLoader *dl);
void wky_dataloader_free(WkyDataLoader *dl);
void wky_dataloader_reset(WkyDataLoader *dl);
int32_t wky_dataloader_next(WkyDataLoader *dl, WkyTensor **out_x, WkyTensor **out_y);

#ifdef __cplusplus
}
#endif

#include "wky_torch_full.h"

#endif /* WKY_TORCH_H */
