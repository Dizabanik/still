/* SPDX-License-Identifier: Apache-2.0 */
/* Extended LibTorch C11 ABI covering full nn layers, functional ops, linalg, fft, schedulers, AMP. */
#ifndef WKY_TORCH_FULL_H
#define WKY_TORCH_FULL_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct WkyLRScheduler WkyLRScheduler;
typedef struct WkyGradScaler WkyGradScaler;

/* ---- Normalization layers & F.* ---- */
WkyModule *wky_nn_batchnorm1d(int64_t num_features, double eps, double momentum, int32_t affine, int32_t track);
WkyModule *wky_nn_batchnorm2d(int64_t num_features, double eps, double momentum, int32_t affine, int32_t track);
WkyModule *wky_nn_batchnorm3d(int64_t num_features, double eps, double momentum, int32_t affine, int32_t track);
WkyModule *wky_nn_instancenorm1d(int64_t num_features, double eps, double momentum, int32_t affine, int32_t track);
WkyModule *wky_nn_instancenorm2d(int64_t num_features, double eps, double momentum, int32_t affine, int32_t track);
WkyModule *wky_nn_instancenorm3d(int64_t num_features, double eps, double momentum, int32_t affine, int32_t track);
WkyModule *wky_nn_groupnorm(int64_t num_groups, int64_t num_channels, double eps, int32_t affine);

WkyTensor *wky_f_batch_norm(WkyTensor *x, WkyTensor *rm, WkyTensor *rv, WkyTensor *w, WkyTensor *b,
                            int32_t training, double momentum, double eps);
WkyTensor *wky_f_instance_norm(WkyTensor *x, WkyTensor *rm, WkyTensor *rv, WkyTensor *w, WkyTensor *b,
                               int32_t use_input_stats, double momentum, double eps);
WkyTensor *wky_f_group_norm(WkyTensor *x, int64_t groups, WkyTensor *w, WkyTensor *b, double eps);
WkyTensor *wky_f_rms_norm(WkyTensor *x, const int64_t *norm_shape, int64_t ndim, WkyTensor *w, double eps);
WkyTensor *wky_f_normalize(WkyTensor *x, double p, int64_t dim, double eps);

/* ---- Convolutions (1D/2D/3D + Transposed) & F.* ---- */
WkyModule *wky_nn_conv1d(int64_t ic, int64_t oc, int64_t k, int64_t s, int64_t p, int64_t d, int64_t g, int32_t bias);
WkyModule *wky_nn_conv2d_ex(int64_t ic, int64_t oc, int64_t k, int64_t s, int64_t p, int64_t d, int64_t g, int32_t bias);
WkyModule *wky_nn_conv3d(int64_t ic, int64_t oc, int64_t k, int64_t s, int64_t p, int64_t d, int64_t g, int32_t bias);
WkyModule *wky_nn_conv_transpose1d(int64_t ic, int64_t oc, int64_t k, int64_t s, int64_t p, int64_t op, int64_t d, int64_t g, int32_t bias);
WkyModule *wky_nn_conv_transpose2d(int64_t ic, int64_t oc, int64_t k, int64_t s, int64_t p, int64_t op, int64_t d, int64_t g, int32_t bias);
WkyModule *wky_nn_conv_transpose3d(int64_t ic, int64_t oc, int64_t k, int64_t s, int64_t p, int64_t op, int64_t d, int64_t g, int32_t bias);

WkyTensor *wky_f_conv1d(WkyTensor *x, WkyTensor *w, WkyTensor *b, int64_t s, int64_t p, int64_t d, int64_t g);
WkyTensor *wky_f_conv2d_ex(WkyTensor *x, WkyTensor *w, WkyTensor *b, int64_t s, int64_t p, int64_t d, int64_t g);
WkyTensor *wky_f_conv3d(WkyTensor *x, WkyTensor *w, WkyTensor *b, int64_t s, int64_t p, int64_t d, int64_t g);
WkyTensor *wky_f_conv_transpose1d(WkyTensor *x, WkyTensor *w, WkyTensor *b, int64_t s, int64_t p, int64_t op, int64_t d, int64_t g);
WkyTensor *wky_f_conv_transpose2d(WkyTensor *x, WkyTensor *w, WkyTensor *b, int64_t s, int64_t p, int64_t op, int64_t d, int64_t g);
WkyTensor *wky_f_conv_transpose3d(WkyTensor *x, WkyTensor *w, WkyTensor *b, int64_t s, int64_t p, int64_t op, int64_t d, int64_t g);

/* ---- Pooling, Adaptive Pooling, Padding, PixelShuffle, Upsample, Dropout variants ---- */
WkyModule *wky_nn_max_pool1d(int64_t k, int64_t s, int64_t p, int64_t d);
WkyModule *wky_nn_max_pool2d(int64_t k, int64_t s, int64_t p, int64_t d);
WkyModule *wky_nn_max_pool3d(int64_t k, int64_t s, int64_t p, int64_t d);
WkyModule *wky_nn_avg_pool1d(int64_t k, int64_t s, int64_t p);
WkyModule *wky_nn_avg_pool2d(int64_t k, int64_t s, int64_t p);
WkyModule *wky_nn_avg_pool3d(int64_t k, int64_t s, int64_t p);
WkyModule *wky_nn_adaptive_avg_pool1d(int64_t out_sz);
WkyModule *wky_nn_adaptive_avg_pool2d(int64_t h, int64_t w);
WkyModule *wky_nn_adaptive_avg_pool3d(int64_t d, int64_t h, int64_t w);
WkyModule *wky_nn_adaptive_max_pool1d(int64_t out_sz);
WkyModule *wky_nn_adaptive_max_pool2d(int64_t h, int64_t w);
WkyModule *wky_nn_adaptive_max_pool3d(int64_t d, int64_t h, int64_t w);
WkyModule *wky_nn_flatten(int64_t start_dim, int64_t end_dim);
WkyModule *wky_nn_unflatten(int64_t dim, const int64_t *sizes, int64_t ndim);
WkyModule *wky_nn_pixel_shuffle(int64_t upscale);
WkyModule *wky_nn_pixel_unshuffle(int64_t downscale);
WkyModule *wky_nn_upsample(double scale, const char *mode, int32_t align_corners);
WkyModule *wky_nn_zero_pad2d(int64_t l, int64_t r, int64_t t, int64_t b);
WkyModule *wky_nn_constant_pad(const int64_t *pad, int64_t n, double val);
WkyModule *wky_nn_reflection_pad(const int64_t *pad, int64_t n);
WkyModule *wky_nn_replication_pad(const int64_t *pad, int64_t n);
WkyModule *wky_nn_dropout1d(double p);
WkyModule *wky_nn_dropout2d(double p);
WkyModule *wky_nn_dropout3d(double p);
WkyModule *wky_nn_alpha_dropout(double p);
WkyModule *wky_nn_unfold(int64_t k, int64_t d, int64_t p, int64_t s);
WkyModule *wky_nn_fold(int64_t oh, int64_t ow, int64_t k, int64_t d, int64_t p, int64_t s);

WkyTensor *wky_f_max_pool1d(WkyTensor *x, int64_t k, int64_t s, int64_t p, int64_t d);
WkyTensor *wky_f_max_pool3d(WkyTensor *x, int64_t k, int64_t s, int64_t p, int64_t d);
WkyTensor *wky_f_avg_pool1d(WkyTensor *x, int64_t k, int64_t s, int64_t p);
WkyTensor *wky_f_avg_pool2d(WkyTensor *x, int64_t k, int64_t s, int64_t p);
WkyTensor *wky_f_avg_pool3d(WkyTensor *x, int64_t k, int64_t s, int64_t p);
WkyTensor *wky_f_adaptive_avg_pool1d(WkyTensor *x, int64_t out_sz);
WkyTensor *wky_f_adaptive_avg_pool2d(WkyTensor *x, int64_t h, int64_t w);
WkyTensor *wky_f_adaptive_avg_pool3d(WkyTensor *x, int64_t d, int64_t h, int64_t w);
WkyTensor *wky_f_adaptive_max_pool1d(WkyTensor *x, int64_t out_sz);
WkyTensor *wky_f_adaptive_max_pool2d(WkyTensor *x, int64_t h, int64_t w);
WkyTensor *wky_f_adaptive_max_pool3d(WkyTensor *x, int64_t d, int64_t h, int64_t w);
WkyTensor *wky_f_pad(WkyTensor *x, const int64_t *pad, int64_t n, const char *mode, double val);
WkyTensor *wky_f_interpolate(WkyTensor *x, const int64_t *size, int64_t ndim, double scale, const char *mode, int32_t align_corners);
WkyTensor *wky_f_pixel_shuffle(WkyTensor *x, int64_t upscale);
WkyTensor *wky_f_pixel_unshuffle(WkyTensor *x, int64_t downscale);
WkyTensor *wky_f_unfold(WkyTensor *x, int64_t k, int64_t d, int64_t p, int64_t s);
WkyTensor *wky_f_fold(WkyTensor *x, int64_t oh, int64_t ow, int64_t k, int64_t d, int64_t p, int64_t s);
WkyTensor *wky_f_dropout1d(WkyTensor *x, double p, int32_t training);
WkyTensor *wky_f_dropout2d(WkyTensor *x, double p, int32_t training);
WkyTensor *wky_f_dropout3d(WkyTensor *x, double p, int32_t training);
WkyTensor *wky_f_alpha_dropout(WkyTensor *x, double p, int32_t training);

/* ---- Activations (nn + F) ---- */
WkyModule *wky_nn_elu(double alpha);
WkyModule *wky_nn_selu(void);
WkyModule *wky_nn_celu(double alpha);
WkyModule *wky_nn_mish(void);
WkyModule *wky_nn_hardswish(void);
WkyModule *wky_nn_hardsigmoid(void);
WkyModule *wky_nn_hardtanh(double lo, double hi);
WkyModule *wky_nn_leaky_relu(double neg_slope);
WkyModule *wky_nn_prelu(int64_t num_parameters, double init);
WkyModule *wky_nn_softplus(double beta, double threshold);
WkyModule *wky_nn_softsign(void);
WkyModule *wky_nn_log_sigmoid(void);
WkyModule *wky_nn_softmax(int64_t dim);
WkyModule *wky_nn_log_softmax(int64_t dim);
WkyModule *wky_nn_glu(int64_t dim);
WkyModule *wky_nn_relu6(void);

WkyTensor *wky_f_elu(WkyTensor *x, double alpha);
WkyTensor *wky_f_selu(WkyTensor *x);
WkyTensor *wky_f_celu(WkyTensor *x, double alpha);
WkyTensor *wky_f_mish(WkyTensor *x);
WkyTensor *wky_f_hardswish(WkyTensor *x);
WkyTensor *wky_f_hardsigmoid(WkyTensor *x);
WkyTensor *wky_f_hardtanh(WkyTensor *x, double lo, double hi);
WkyTensor *wky_f_prelu(WkyTensor *x, WkyTensor *w);
WkyTensor *wky_f_softsign(WkyTensor *x);
WkyTensor *wky_f_log_sigmoid(WkyTensor *x);
WkyTensor *wky_f_relu6(WkyTensor *x);
WkyTensor *wky_f_glu(WkyTensor *x, int64_t dim);
WkyTensor *wky_f_tanhshrink(WkyTensor *x);
WkyTensor *wky_f_softshrink(WkyTensor *x, double lambd);
WkyTensor *wky_f_hardshrink(WkyTensor *x, double lambd);

/* ---- Losses & Similarity & One-Hot ---- */
WkyTensor *wky_f_smooth_l1_loss(WkyTensor *pred, WkyTensor *target, double beta);
WkyTensor *wky_f_huber_loss(WkyTensor *pred, WkyTensor *target, double delta);
WkyTensor *wky_f_binary_cross_entropy(WkyTensor *pred, WkyTensor *target);
WkyTensor *wky_f_nll_loss(WkyTensor *log_probs, WkyTensor *targets);
WkyTensor *wky_f_kl_div(WkyTensor *input, WkyTensor *target, int32_t log_target);
WkyTensor *wky_f_cosine_embedding_loss(WkyTensor *x1, WkyTensor *x2, WkyTensor *y, double margin);
WkyTensor *wky_f_triplet_margin_loss(WkyTensor *a, WkyTensor *p, WkyTensor *n, double margin, double p_norm);
WkyTensor *wky_f_margin_ranking_loss(WkyTensor *x1, WkyTensor *x2, WkyTensor *y, double margin);
WkyTensor *wky_f_poisson_nll_loss(WkyTensor *inp, WkyTensor *target, int32_t log_input, int32_t full, double eps);
WkyTensor *wky_f_ctc_loss(WkyTensor *log_probs, WkyTensor *targets, WkyTensor *in_lens, WkyTensor *tgt_lens, int64_t blank);
WkyTensor *wky_f_cosine_similarity(WkyTensor *x1, WkyTensor *x2, int64_t dim, double eps);
WkyTensor *wky_f_pairwise_distance(WkyTensor *x1, WkyTensor *x2, double p, double eps);
WkyTensor *wky_f_one_hot(WkyTensor *t, int64_t num_classes);

/* ---- RNN / LSTM / GRU / MHA / Transformer / Bilinear / EmbeddingBag ---- */
WkyModule *wky_nn_rnn(int64_t in_sz, int64_t hid_sz, int64_t layers, int32_t bias, int32_t batch_first, double dropout, int32_t bidir);
WkyModule *wky_nn_lstm(int64_t in_sz, int64_t hid_sz, int64_t layers, int32_t bias, int32_t batch_first, double dropout, int32_t bidir);
WkyModule *wky_nn_gru(int64_t in_sz, int64_t hid_sz, int64_t layers, int32_t bias, int32_t batch_first, double dropout, int32_t bidir);
WkyModule *wky_nn_rnn_cell(int64_t in_sz, int64_t hid_sz, int32_t bias);
WkyModule *wky_nn_lstm_cell(int64_t in_sz, int64_t hid_sz, int32_t bias);
WkyModule *wky_nn_gru_cell(int64_t in_sz, int64_t hid_sz, int32_t bias);
WkyModule *wky_nn_multihead_attention(int64_t embed_dim, int64_t num_heads, double dropout, int32_t bias);
WkyModule *wky_nn_transformer_encoder_layer(int64_t d_model, int64_t nhead, int64_t dim_ff, double dropout);
WkyModule *wky_nn_transformer_decoder_layer(int64_t d_model, int64_t nhead, int64_t dim_ff, double dropout);
WkyModule *wky_nn_transformer_encoder(int64_t d_model, int64_t nhead, int64_t dim_ff, double dropout, int64_t num_layers);
WkyModule *wky_nn_transformer_decoder(int64_t d_model, int64_t nhead, int64_t dim_ff, double dropout, int64_t num_layers);
WkyModule *wky_nn_transformer(int64_t d_model, int64_t nhead, int64_t num_enc, int64_t num_dec, int64_t dim_ff, double dropout);
WkyModule *wky_nn_bilinear(int64_t in1, int64_t in2, int64_t out_f, int32_t bias);
WkyModule *wky_nn_embedding_bag(int64_t num_emb, int64_t emb_dim, const char *mode);
WkyModule *wky_nn_sequential(WkyModule *const *mods, int64_t count);
WkyTensor *wky_nn_mha_forward(WkyModule *m, WkyTensor *q, WkyTensor *k, WkyTensor *v, int32_t need_weights);
WkyTensor *wky_nn_transformer_forward(WkyModule *m, WkyTensor *src, WkyTensor *tgt);
WkyTensor *wky_nn_bilinear_forward(WkyModule *m, WkyTensor *x1, WkyTensor *x2);

/* ---- Grad utils & nn.init.* ---- */
double wky_nn_clip_grad_norm(WkyModule *m, double max_norm, double norm_type);
void wky_nn_clip_grad_value(WkyModule *m, double clip_value);
void wky_init_xavier_uniform(WkyTensor *t, double gain);
void wky_init_xavier_normal(WkyTensor *t, double gain);
void wky_init_kaiming_uniform(WkyTensor *t, double a);
void wky_init_kaiming_normal(WkyTensor *t, double a);
void wky_init_orthogonal(WkyTensor *t, double gain);
void wky_init_normal(WkyTensor *t, double mean, double std);
void wky_init_uniform(WkyTensor *t, double lo, double hi);
void wky_init_constant(WkyTensor *t, double val);
void wky_init_zeros(WkyTensor *t);
void wky_init_ones(WkyTensor *t);

/* ---- Extended tensor ops, slicing, masking, scatter/gather, linalg, fft ---- */
WkyTensor *wky_tensor_slice(WkyTensor *a, int64_t dim, int64_t start, int64_t end, int64_t step);
WkyTensor *wky_tensor_narrow(WkyTensor *a, int64_t dim, int64_t start, int64_t len);
WkyTensor *wky_tensor_where(WkyTensor *cond, WkyTensor *x, WkyTensor *y);
WkyTensor *wky_tensor_masked_fill(WkyTensor *a, WkyTensor *mask, double val);
WkyTensor *wky_tensor_masked_select(WkyTensor *a, WkyTensor *mask);
WkyTensor *wky_tensor_gather(WkyTensor *a, int64_t dim, WkyTensor *idx);
WkyTensor *wky_tensor_scatter(WkyTensor *a, int64_t dim, WkyTensor *idx, WkyTensor *src);
WkyTensor *wky_tensor_scatter_add(WkyTensor *a, int64_t dim, WkyTensor *idx, WkyTensor *src);
WkyTensor *wky_tensor_index_add(WkyTensor *a, int64_t dim, WkyTensor *idx, WkyTensor *src);
WkyTensor *wky_tensor_nonzero(WkyTensor *a);
WkyTensor *wky_tensor_unique(WkyTensor *a, int32_t sorted);
WkyTensor *wky_tensor_sort(WkyTensor *a, int64_t dim, int32_t descending);
WkyTensor *wky_tensor_argsort(WkyTensor *a, int64_t dim, int32_t descending);
WkyTensor *wky_tensor_topk(WkyTensor *a, int64_t k, int64_t dim, int32_t largest);
WkyTensor *wky_tensor_topk_indices(WkyTensor *a, int64_t k, int64_t dim, int32_t largest);
WkyTensor *wky_tensor_kthvalue(WkyTensor *a, int64_t k, int64_t dim);
WkyTensor *wky_tensor_bincount(WkyTensor *a, int64_t minlength);
WkyTensor *wky_tensor_searchsorted(WkyTensor *sorted, WkyTensor *values);
WkyTensor *wky_tensor_flip(WkyTensor *a, const int64_t *dims, int64_t ndim);
WkyTensor *wky_tensor_roll(WkyTensor *a, int64_t shift, int64_t dim);
WkyTensor *wky_tensor_rot90(WkyTensor *a, int64_t k, int64_t d0, int64_t d1);
WkyTensor *wky_tensor_repeat(WkyTensor *a, const int64_t *reps, int64_t ndim);
WkyTensor *wky_tensor_expand(WkyTensor *a, const int64_t *sizes, int64_t ndim);
WkyTensor *wky_tensor_broadcast_to(WkyTensor *a, const int64_t *sizes, int64_t ndim);
WkyTensor *wky_tensor_tile(WkyTensor *a, const int64_t *reps, int64_t ndim);
WkyTensor *wky_tensor_chunk_at(WkyTensor *a, int64_t chunks, int64_t dim, int64_t idx);
WkyTensor *wky_tensor_movedim(WkyTensor *a, int64_t src, int64_t dst);
WkyTensor *wky_tensor_swapdims(WkyTensor *a, int64_t d0, int64_t d1);
WkyTensor *wky_tensor_diag(WkyTensor *a, int64_t diagonal);
WkyTensor *wky_tensor_diagonal(WkyTensor *a, int64_t offset, int64_t d0, int64_t d1);
WkyTensor *wky_tensor_trace(WkyTensor *a);
WkyTensor *wky_tensor_einsum(const char *eq, WkyTensor *const *ts, int64_t count);
WkyTensor *wky_tensor_bmm(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_mm(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_mv(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_dot(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_outer(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_inner(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_cross(WkyTensor *a, WkyTensor *b, int64_t dim);
WkyTensor *wky_tensor_kron(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_addmm(WkyTensor *input, WkyTensor *m1, WkyTensor *m2, double beta, double alpha);
WkyTensor *wky_tensor_baddbmm(WkyTensor *input, WkyTensor *b1, WkyTensor *b2, double beta, double alpha);

/* Elementwise math / reductions / logic / bitwise / complex parts */
WkyTensor *wky_tensor_rsqrt(WkyTensor *a);
WkyTensor *wky_tensor_reciprocal(WkyTensor *a);
WkyTensor *wky_tensor_floor(WkyTensor *a);
WkyTensor *wky_tensor_ceil(WkyTensor *a);
WkyTensor *wky_tensor_round(WkyTensor *a);
WkyTensor *wky_tensor_trunc(WkyTensor *a);
WkyTensor *wky_tensor_frac(WkyTensor *a);
WkyTensor *wky_tensor_sign(WkyTensor *a);
WkyTensor *wky_tensor_lerp(WkyTensor *a, WkyTensor *b, double w);
WkyTensor *wky_tensor_fmod(WkyTensor *a, double s);
WkyTensor *wky_tensor_remainder(WkyTensor *a, double s);
WkyTensor *wky_tensor_log2(WkyTensor *a);
WkyTensor *wky_tensor_log10(WkyTensor *a);
WkyTensor *wky_tensor_log1p(WkyTensor *a);
WkyTensor *wky_tensor_expm1(WkyTensor *a);
WkyTensor *wky_tensor_exp2(WkyTensor *a);
WkyTensor *wky_tensor_asin(WkyTensor *a);
WkyTensor *wky_tensor_acos(WkyTensor *a);
WkyTensor *wky_tensor_atan(WkyTensor *a);
WkyTensor *wky_tensor_atan2(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_sinh(WkyTensor *a);
WkyTensor *wky_tensor_cosh(WkyTensor *a);
WkyTensor *wky_tensor_asinh(WkyTensor *a);
WkyTensor *wky_tensor_acosh(WkyTensor *a);
WkyTensor *wky_tensor_atanh(WkyTensor *a);
WkyTensor *wky_tensor_erf(WkyTensor *a);
WkyTensor *wky_tensor_erfc(WkyTensor *a);
WkyTensor *wky_tensor_erfinv(WkyTensor *a);
WkyTensor *wky_tensor_lgamma(WkyTensor *a);
WkyTensor *wky_tensor_digamma(WkyTensor *a);
WkyTensor *wky_tensor_isnan(WkyTensor *a);
WkyTensor *wky_tensor_isinf(WkyTensor *a);
WkyTensor *wky_tensor_isfinite(WkyTensor *a);
WkyTensor *wky_tensor_nan_to_num(WkyTensor *a, double nan_v, double posinf, double neginf);
WkyTensor *wky_tensor_minimum(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_maximum(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_logical_and(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_logical_or(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_logical_not(WkyTensor *a);
WkyTensor *wky_tensor_logical_xor(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_bitwise_and(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_bitwise_or(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_bitwise_xor(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_bitwise_not(WkyTensor *a);
WkyTensor *wky_tensor_prod(WkyTensor *a);
WkyTensor *wky_tensor_prod_dim(WkyTensor *a, int64_t dim, int32_t kd);
WkyTensor *wky_tensor_cumsum(WkyTensor *a, int64_t dim);
WkyTensor *wky_tensor_cumprod(WkyTensor *a, int64_t dim);
WkyTensor *wky_tensor_diff(WkyTensor *a, int64_t n, int64_t dim);
WkyTensor *wky_tensor_var(WkyTensor *a);
WkyTensor *wky_tensor_var_dim(WkyTensor *a, int64_t dim, int32_t kd);
WkyTensor *wky_tensor_norm(WkyTensor *a, double p);
WkyTensor *wky_tensor_norm_dim(WkyTensor *a, double p, int64_t dim, int32_t kd);
WkyTensor *wky_tensor_any(WkyTensor *a);
WkyTensor *wky_tensor_all(WkyTensor *a);
WkyTensor *wky_tensor_any_dim(WkyTensor *a, int64_t dim, int32_t kd);
WkyTensor *wky_tensor_all_dim(WkyTensor *a, int64_t dim, int32_t kd);
WkyTensor *wky_tensor_count_nonzero(WkyTensor *a);
int32_t wky_tensor_equal(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_real(WkyTensor *a);
WkyTensor *wky_tensor_imag(WkyTensor *a);
WkyTensor *wky_tensor_angle(WkyTensor *a);
WkyTensor *wky_tensor_conj(WkyTensor *a);

/* In-place tensor ops */
WkyTensor *wky_tensor_add_(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_sub_(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_mul_(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_div_(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_tensor_zero_(WkyTensor *a);
WkyTensor *wky_tensor_fill_(WkyTensor *a, double v);
WkyTensor *wky_tensor_copy_(WkyTensor *a, WkyTensor *src);
WkyTensor *wky_tensor_clamp_(WkyTensor *a, double lo, double hi);
WkyTensor *wky_tensor_relu_(WkyTensor *a);
WkyTensor *wky_tensor_normal_(WkyTensor *a, double mean, double std);
WkyTensor *wky_tensor_uniform_(WkyTensor *a, double lo, double hi);

/* Sampling / random / threads / tensor archive save/load */
WkyTensor *wky_tensor_randint(int64_t low, int64_t high, const int64_t *dims, int64_t ndim, int32_t dev, int32_t dt);
WkyTensor *wky_tensor_randperm(int64_t n, int32_t dev, int32_t dt);
WkyTensor *wky_tensor_multinomial(WkyTensor *probs, int64_t num_samples, int32_t replacement);
WkyTensor *wky_tensor_bernoulli(WkyTensor *probs);
WkyTensor *wky_tensor_normal_dist(double mean, double std, const int64_t *dims, int64_t ndim, int32_t dev, int32_t dt);
WkyTensor *wky_tensor_poisson(WkyTensor *rates);
void wky_torch_set_num_threads(int64_t n);
int64_t wky_torch_get_num_threads(void);
void wky_torch_save_tensor(WkyTensor *t, const char *path);
WkyTensor *wky_torch_load_tensor(const char *path);
WkyTensor *wky_autograd_grad(WkyTensor *out, WkyTensor *inp);

/* torch.linalg */
WkyTensor *wky_linalg_norm(WkyTensor *a, double ord);
WkyTensor *wky_linalg_vector_norm(WkyTensor *a, double ord, int64_t dim, int32_t kd);
WkyTensor *wky_linalg_matrix_norm(WkyTensor *a, double ord, int32_t kd);
WkyTensor *wky_linalg_det(WkyTensor *a);
WkyTensor *wky_linalg_slogdet_logabsdet(WkyTensor *a);
WkyTensor *wky_linalg_inv(WkyTensor *a);
WkyTensor *wky_linalg_pinv(WkyTensor *a);
WkyTensor *wky_linalg_solve(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_linalg_lstsq(WkyTensor *a, WkyTensor *b);
WkyTensor *wky_linalg_cholesky(WkyTensor *a);
WkyTensor *wky_linalg_qr_q(WkyTensor *a);
WkyTensor *wky_linalg_qr_r(WkyTensor *a);
WkyTensor *wky_linalg_svd_s(WkyTensor *a);
WkyTensor *wky_linalg_eigvalsh(WkyTensor *a);
WkyTensor *wky_linalg_matrix_power(WkyTensor *a, int64_t n);
WkyTensor *wky_linalg_matrix_rank(WkyTensor *a);
WkyTensor *wky_linalg_cond(WkyTensor *a);

/* torch.fft */
WkyTensor *wky_fft_rfft(WkyTensor *a, int64_t n, int64_t dim);
WkyTensor *wky_fft_irfft(WkyTensor *a, int64_t n, int64_t dim);
WkyTensor *wky_fft_fft(WkyTensor *a, int64_t n, int64_t dim);
WkyTensor *wky_fft_ifft(WkyTensor *a, int64_t n, int64_t dim);
WkyTensor *wky_fft_rfft2(WkyTensor *a);
WkyTensor *wky_fft_irfft2(WkyTensor *a);
WkyTensor *wky_fft_fft2(WkyTensor *a);
WkyTensor *wky_fft_ifft2(WkyTensor *a);
WkyTensor *wky_fft_fftshift(WkyTensor *a, int64_t dim);
WkyTensor *wky_fft_ifftshift(WkyTensor *a, int64_t dim);
WkyTensor *wky_fft_fftfreq(int64_t n, double d, int32_t dev, int32_t dt);
WkyTensor *wky_fft_rfftfreq(int64_t n, double d, int32_t dev, int32_t dt);

/* Extra optimizers & LR controls */
WkyOptim *wky_optim_rmsprop(WkyModule *m, double lr, double alpha, double eps, double wd, double momentum);
WkyOptim *wky_optim_adagrad(WkyModule *m, double lr, double lr_decay, double wd, double eps);
WkyOptim *wky_optim_lbfgs(WkyModule *m, double lr, int64_t max_iter);
double wky_optim_get_lr(const WkyOptim *o);
void wky_optim_set_lr(WkyOptim *o, double lr);

/* LR Schedulers */
WkyLRScheduler *wky_sched_retain(WkyLRScheduler *s);
void wky_sched_free(WkyLRScheduler *s);
WkyLRScheduler *wky_sched_step_lr(WkyOptim *o, int64_t step_size, double gamma);
WkyLRScheduler *wky_sched_multistep_lr(WkyOptim *o, const int64_t *milestones, int64_t count, double gamma);
WkyLRScheduler *wky_sched_exponential_lr(WkyOptim *o, double gamma);
WkyLRScheduler *wky_sched_cosine_annealing_lr(WkyOptim *o, int64_t t_max, double eta_min);
WkyLRScheduler *wky_sched_linear_lr(WkyOptim *o, double start_factor, double end_factor, int64_t total_iters);
WkyLRScheduler *wky_sched_reduce_on_plateau(WkyOptim *o, double factor, int64_t patience, double min_lr);
void wky_sched_step(WkyLRScheduler *s);
void wky_sched_step_metric(WkyLRScheduler *s, double metric);
double wky_sched_get_last_lr(const WkyLRScheduler *s);

/* AMP GradScaler */
WkyGradScaler *wky_scaler_retain(WkyGradScaler *g);
void wky_scaler_free(WkyGradScaler *g);
WkyGradScaler *wky_amp_grad_scaler(double init_scale, double growth_factor, double backoff_factor, int64_t growth_interval);
WkyTensor *wky_scaler_scale(WkyGradScaler *g, WkyTensor *loss);
void wky_scaler_unscale(WkyGradScaler *g, WkyOptim *o);
void wky_scaler_step(WkyGradScaler *g, WkyOptim *o);
void wky_scaler_update(WkyGradScaler *g);
double wky_scaler_get_scale(const WkyGradScaler *g);

#ifdef __cplusplus
}
#endif

#endif /* WKY_TORCH_FULL_H */
