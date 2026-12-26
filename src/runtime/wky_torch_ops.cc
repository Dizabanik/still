/* SPDX-License-Identifier: Apache-2.0 */
/* Extended tensor ops, slicing, scatter/gather, linalg, fft, optimizers, LR schedulers, AMP GradScaler. */
#include "wky_torch_internal.h"

#include <atomic>
#include <cmath>
#include <limits>
#include <string>
#include <vector>

struct WkyLRScheduler {
    std::atomic<int64_t> refs{1};
    enum Kind { STEP, MULTISTEP, EXP, COSINE, LINEAR, PLATEAU };
    Kind kind = STEP;
    WkyOptim *opt = nullptr;
    double base_lr = 1e-3;
    double last_lr = 1e-3;
    double gamma = 0.1;
    double eta_min = 0.0;
    double start_factor = 1.0 / 3.0;
    double end_factor = 1.0;
    double min_lr = 0.0;
    int64_t step_size = 10;
    int64_t t_max = 10;
    int64_t total_iters = 5;
    int64_t patience = 10;
    int64_t bad_epochs = 0;
    int64_t epoch = 0;
    double best = std::numeric_limits<double>::infinity();
    std::vector<int64_t> milestones;

    ~WkyLRScheduler() { if (opt) wky_optim_free(opt); }
    void apply(double lr) {
        last_lr = lr;
        wky_rt::optim_set_lr(opt, lr);
    }
};

struct WkyGradScaler {
    std::atomic<int64_t> refs{1};
    double scale = 65536.0;
    double growth_factor = 2.0;
    double backoff_factor = 0.5;
    int64_t growth_interval = 2000;
    int64_t growth_tracker = 0;
    bool found_inf = false;
    bool unscaled = false;
};

static WkyLRScheduler *make_sched(WkyLRScheduler::Kind k, WkyOptim *o) {
    if (!o) wky_rt::fatal("null optimizer passed to LR scheduler");
    auto *s = new WkyLRScheduler();
    s->kind = k;
    s->opt = wky_optim_retain(o);
    s->base_lr = wky_rt::optim_get_lr(o);
    s->last_lr = s->base_lr;
    return s;
}

extern "C" {

/* ---- Slicing, Masking, Gather/Scatter, Rearrange ---- */
WkyTensor *wky_tensor_slice(WkyTensor *a, int64_t dim, int64_t start, int64_t end, int64_t step) {
    return wky_rt::wrap(wky_rt::tensor(a).slice(dim, start, end, step));
}
WkyTensor *wky_tensor_narrow(WkyTensor *a, int64_t dim, int64_t start, int64_t len) {
    return wky_rt::wrap(wky_rt::tensor(a).narrow(dim, start, len));
}
WkyTensor *wky_tensor_where(WkyTensor *cond, WkyTensor *x, WkyTensor *y) {
    return wky_rt::wrap(torch::where(wky_rt::tensor(cond).to(torch::kBool), wky_rt::tensor(x), wky_rt::tensor(y)));
}
WkyTensor *wky_tensor_masked_fill(WkyTensor *a, WkyTensor *mask, double val) {
    return wky_rt::wrap(wky_rt::tensor(a).masked_fill(wky_rt::tensor(mask).to(torch::kBool), val));
}
WkyTensor *wky_tensor_masked_select(WkyTensor *a, WkyTensor *mask) {
    return wky_rt::wrap(torch::masked_select(wky_rt::tensor(a), wky_rt::tensor(mask).to(torch::kBool)));
}
WkyTensor *wky_tensor_gather(WkyTensor *a, int64_t dim, WkyTensor *idx) {
    return wky_rt::wrap(torch::gather(wky_rt::tensor(a), dim, wky_rt::tensor(idx).to(torch::kInt64)));
}
WkyTensor *wky_tensor_scatter(WkyTensor *a, int64_t dim, WkyTensor *idx, WkyTensor *src) {
    return wky_rt::wrap(torch::scatter(wky_rt::tensor(a), dim, wky_rt::tensor(idx).to(torch::kInt64), wky_rt::tensor(src)));
}
WkyTensor *wky_tensor_scatter_add(WkyTensor *a, int64_t dim, WkyTensor *idx, WkyTensor *src) {
    return wky_rt::wrap(torch::scatter_add(wky_rt::tensor(a), dim, wky_rt::tensor(idx).to(torch::kInt64), wky_rt::tensor(src)));
}
WkyTensor *wky_tensor_index_add(WkyTensor *a, int64_t dim, WkyTensor *idx, WkyTensor *src) {
    return wky_rt::wrap(torch::index_add(wky_rt::tensor(a), dim, wky_rt::tensor(idx).to(torch::kInt64), wky_rt::tensor(src)));
}
WkyTensor *wky_tensor_nonzero(WkyTensor *a) { return wky_rt::wrap(torch::nonzero(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_unique(WkyTensor *a, int32_t sorted) {
    return wky_rt::wrap(std::get<0>(at::_unique(wky_rt::tensor(a), sorted != 0, false)));
}
WkyTensor *wky_tensor_sort(WkyTensor *a, int64_t dim, int32_t desc) {
    return wky_rt::wrap(std::get<0>(torch::sort(wky_rt::tensor(a), dim, desc != 0)));
}
WkyTensor *wky_tensor_argsort(WkyTensor *a, int64_t dim, int32_t desc) {
    return wky_rt::wrap(torch::argsort(wky_rt::tensor(a), dim, desc != 0));
}
WkyTensor *wky_tensor_topk(WkyTensor *a, int64_t k, int64_t dim, int32_t largest) {
    return wky_rt::wrap(std::get<0>(torch::topk(wky_rt::tensor(a), k, dim, largest != 0)));
}
WkyTensor *wky_tensor_topk_indices(WkyTensor *a, int64_t k, int64_t dim, int32_t largest) {
    return wky_rt::wrap(std::get<1>(torch::topk(wky_rt::tensor(a), k, dim, largest != 0)));
}
WkyTensor *wky_tensor_kthvalue(WkyTensor *a, int64_t k, int64_t dim) {
    return wky_rt::wrap(std::get<0>(torch::kthvalue(wky_rt::tensor(a), k, dim)));
}
WkyTensor *wky_tensor_bincount(WkyTensor *a, int64_t minlength) {
    return wky_rt::wrap(torch::bincount(wky_rt::tensor(a).to(torch::kInt64), c10::nullopt, minlength));
}
WkyTensor *wky_tensor_searchsorted(WkyTensor *sorted, WkyTensor *values) {
    return wky_rt::wrap(torch::searchsorted(wky_rt::tensor(sorted), wky_rt::tensor(values)));
}
WkyTensor *wky_tensor_flip(WkyTensor *a, const int64_t *dims, int64_t ndim) {
    return wky_rt::wrap(torch::flip(wky_rt::tensor(a), wky_rt::dims_vec(dims, ndim)));
}
WkyTensor *wky_tensor_roll(WkyTensor *a, int64_t shift, int64_t dim) {
    return wky_rt::wrap(torch::roll(wky_rt::tensor(a), {shift}, {dim}));
}
WkyTensor *wky_tensor_rot90(WkyTensor *a, int64_t k, int64_t d0, int64_t d1) {
    return wky_rt::wrap(torch::rot90(wky_rt::tensor(a), k, {d0, d1}));
}
WkyTensor *wky_tensor_repeat(WkyTensor *a, const int64_t *reps, int64_t ndim) {
    return wky_rt::wrap(wky_rt::tensor(a).repeat(wky_rt::dims_vec(reps, ndim)));
}
WkyTensor *wky_tensor_expand(WkyTensor *a, const int64_t *sizes, int64_t ndim) {
    return wky_rt::wrap(wky_rt::tensor(a).expand(wky_rt::dims_vec(sizes, ndim)));
}
WkyTensor *wky_tensor_broadcast_to(WkyTensor *a, const int64_t *sizes, int64_t ndim) {
    return wky_rt::wrap(torch::broadcast_to(wky_rt::tensor(a), wky_rt::dims_vec(sizes, ndim)));
}
WkyTensor *wky_tensor_tile(WkyTensor *a, const int64_t *reps, int64_t ndim) {
    return wky_rt::wrap(torch::tile(wky_rt::tensor(a), wky_rt::dims_vec(reps, ndim)));
}
WkyTensor *wky_tensor_chunk_at(WkyTensor *a, int64_t chunks, int64_t dim, int64_t idx) {
    auto cs = torch::chunk(wky_rt::tensor(a), chunks, dim);
    if (idx < 0 || static_cast<size_t>(idx) >= cs.size()) wky_rt::fatal("chunk index out of range");
    return wky_rt::wrap(std::move(cs[static_cast<size_t>(idx)]));
}
WkyTensor *wky_tensor_movedim(WkyTensor *a, int64_t src, int64_t dst) {
    return wky_rt::wrap(torch::movedim(wky_rt::tensor(a), src, dst));
}
WkyTensor *wky_tensor_swapdims(WkyTensor *a, int64_t d0, int64_t d1) {
    return wky_rt::wrap(torch::swapdims(wky_rt::tensor(a), d0, d1));
}
WkyTensor *wky_tensor_diag(WkyTensor *a, int64_t d) { return wky_rt::wrap(torch::diag(wky_rt::tensor(a), d)); }
WkyTensor *wky_tensor_diagonal(WkyTensor *a, int64_t off, int64_t d0, int64_t d1) {
    return wky_rt::wrap(torch::diagonal(wky_rt::tensor(a), off, d0, d1));
}
WkyTensor *wky_tensor_trace(WkyTensor *a) { return wky_rt::wrap(torch::trace(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_einsum(const char *eq, WkyTensor *const *ts, int64_t count) {
    std::vector<torch::Tensor> v;
    v.reserve(static_cast<size_t>(count));
    for (int64_t i = 0; i < count; ++i) v.push_back(wky_rt::tensor(ts[i]));
    return wky_rt::wrap(torch::einsum(eq ? eq : "", v));
}
WkyTensor *wky_tensor_bmm(WkyTensor *a, WkyTensor *b) { return wky_rt::wrap(torch::bmm(wky_rt::tensor(a), wky_rt::tensor(b))); }
WkyTensor *wky_tensor_mm(WkyTensor *a, WkyTensor *b)  { return wky_rt::wrap(torch::mm(wky_rt::tensor(a), wky_rt::tensor(b))); }
WkyTensor *wky_tensor_mv(WkyTensor *a, WkyTensor *b)  { return wky_rt::wrap(torch::mv(wky_rt::tensor(a), wky_rt::tensor(b))); }
WkyTensor *wky_tensor_dot(WkyTensor *a, WkyTensor *b) { return wky_rt::wrap(torch::dot(wky_rt::tensor(a), wky_rt::tensor(b))); }
WkyTensor *wky_tensor_outer(WkyTensor *a, WkyTensor *b) { return wky_rt::wrap(torch::outer(wky_rt::tensor(a), wky_rt::tensor(b))); }
WkyTensor *wky_tensor_inner(WkyTensor *a, WkyTensor *b) { return wky_rt::wrap(torch::inner(wky_rt::tensor(a), wky_rt::tensor(b))); }
WkyTensor *wky_tensor_cross(WkyTensor *a, WkyTensor *b, int64_t dim) {
    return wky_rt::wrap(torch::cross(wky_rt::tensor(a), wky_rt::tensor(b), dim));
}
WkyTensor *wky_tensor_kron(WkyTensor *a, WkyTensor *b) { return wky_rt::wrap(torch::kron(wky_rt::tensor(a), wky_rt::tensor(b))); }
WkyTensor *wky_tensor_addmm(WkyTensor *inp, WkyTensor *m1, WkyTensor *m2, double beta, double alpha) {
    return wky_rt::wrap(torch::addmm(wky_rt::tensor(inp), wky_rt::tensor(m1), wky_rt::tensor(m2), beta, alpha));
}
WkyTensor *wky_tensor_baddbmm(WkyTensor *inp, WkyTensor *b1, WkyTensor *b2, double beta, double alpha) {
    return wky_rt::wrap(torch::baddbmm(wky_rt::tensor(inp), wky_rt::tensor(b1), wky_rt::tensor(b2), beta, alpha));
}

/* ---- Elementwise math / reductions / logic / bitwise / complex ---- */
WkyTensor *wky_tensor_rsqrt(WkyTensor *a)      { return wky_rt::wrap(torch::rsqrt(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_reciprocal(WkyTensor *a) { return wky_rt::wrap(torch::reciprocal(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_floor(WkyTensor *a)      { return wky_rt::wrap(torch::floor(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_ceil(WkyTensor *a)       { return wky_rt::wrap(torch::ceil(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_round(WkyTensor *a)      { return wky_rt::wrap(torch::round(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_trunc(WkyTensor *a)      { return wky_rt::wrap(torch::trunc(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_frac(WkyTensor *a)       { return wky_rt::wrap(torch::frac(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_sign(WkyTensor *a)       { return wky_rt::wrap(torch::sign(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_lerp(WkyTensor *a, WkyTensor *b, double w) {
    return wky_rt::wrap(torch::lerp(wky_rt::tensor(a), wky_rt::tensor(b), w));
}
WkyTensor *wky_tensor_fmod(WkyTensor *a, double s)      { return wky_rt::wrap(torch::fmod(wky_rt::tensor(a), s)); }
WkyTensor *wky_tensor_remainder(WkyTensor *a, double s) { return wky_rt::wrap(torch::remainder(wky_rt::tensor(a), s)); }
WkyTensor *wky_tensor_log2(WkyTensor *a)  { return wky_rt::wrap(torch::log2(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_log10(WkyTensor *a) { return wky_rt::wrap(torch::log10(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_log1p(WkyTensor *a) { return wky_rt::wrap(torch::log1p(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_expm1(WkyTensor *a) { return wky_rt::wrap(torch::expm1(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_exp2(WkyTensor *a)  { return wky_rt::wrap(torch::exp2(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_asin(WkyTensor *a)  { return wky_rt::wrap(torch::asin(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_acos(WkyTensor *a)  { return wky_rt::wrap(torch::acos(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_atan(WkyTensor *a)  { return wky_rt::wrap(torch::atan(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_atan2(WkyTensor *a, WkyTensor *b) { return wky_rt::wrap(torch::atan2(wky_rt::tensor(a), wky_rt::tensor(b))); }
WkyTensor *wky_tensor_sinh(WkyTensor *a)  { return wky_rt::wrap(torch::sinh(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_cosh(WkyTensor *a)  { return wky_rt::wrap(torch::cosh(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_asinh(WkyTensor *a) { return wky_rt::wrap(torch::asinh(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_acosh(WkyTensor *a) { return wky_rt::wrap(torch::acosh(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_atanh(WkyTensor *a) { return wky_rt::wrap(torch::atanh(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_erf(WkyTensor *a)   { return wky_rt::wrap(torch::erf(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_erfc(WkyTensor *a)  { return wky_rt::wrap(torch::erfc(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_erfinv(WkyTensor *a){ return wky_rt::wrap(torch::erfinv(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_lgamma(WkyTensor *a){ return wky_rt::wrap(torch::lgamma(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_digamma(WkyTensor *a){ return wky_rt::wrap(torch::digamma(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_isnan(WkyTensor *a) { return wky_rt::wrap(torch::isnan(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_isinf(WkyTensor *a) { return wky_rt::wrap(torch::isinf(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_isfinite(WkyTensor *a) { return wky_rt::wrap(torch::isfinite(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_nan_to_num(WkyTensor *a, double nv, double pi, double ni) {
    return wky_rt::wrap(torch::nan_to_num(wky_rt::tensor(a), nv, pi, ni));
}
WkyTensor *wky_tensor_minimum(WkyTensor *a, WkyTensor *b) { return wky_rt::wrap(torch::minimum(wky_rt::tensor(a), wky_rt::tensor(b))); }
WkyTensor *wky_tensor_maximum(WkyTensor *a, WkyTensor *b) { return wky_rt::wrap(torch::maximum(wky_rt::tensor(a), wky_rt::tensor(b))); }
WkyTensor *wky_tensor_logical_and(WkyTensor *a, WkyTensor *b) { return wky_rt::wrap(torch::logical_and(wky_rt::tensor(a), wky_rt::tensor(b))); }
WkyTensor *wky_tensor_logical_or(WkyTensor *a, WkyTensor *b)  { return wky_rt::wrap(torch::logical_or(wky_rt::tensor(a), wky_rt::tensor(b))); }
WkyTensor *wky_tensor_logical_not(WkyTensor *a) { return wky_rt::wrap(torch::logical_not(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_logical_xor(WkyTensor *a, WkyTensor *b) { return wky_rt::wrap(torch::logical_xor(wky_rt::tensor(a), wky_rt::tensor(b))); }
WkyTensor *wky_tensor_bitwise_and(WkyTensor *a, WkyTensor *b) { return wky_rt::wrap(torch::bitwise_and(wky_rt::tensor(a), wky_rt::tensor(b))); }
WkyTensor *wky_tensor_bitwise_or(WkyTensor *a, WkyTensor *b)  { return wky_rt::wrap(torch::bitwise_or(wky_rt::tensor(a), wky_rt::tensor(b))); }
WkyTensor *wky_tensor_bitwise_xor(WkyTensor *a, WkyTensor *b) { return wky_rt::wrap(torch::bitwise_xor(wky_rt::tensor(a), wky_rt::tensor(b))); }
WkyTensor *wky_tensor_bitwise_not(WkyTensor *a) { return wky_rt::wrap(torch::bitwise_not(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_prod(WkyTensor *a) { return wky_rt::wrap(wky_rt::tensor(a).prod()); }
WkyTensor *wky_tensor_prod_dim(WkyTensor *a, int64_t dim, int32_t kd) { return wky_rt::wrap(wky_rt::tensor(a).prod(dim, kd != 0)); }
WkyTensor *wky_tensor_cumsum(WkyTensor *a, int64_t dim) { return wky_rt::wrap(torch::cumsum(wky_rt::tensor(a), dim)); }
WkyTensor *wky_tensor_cumprod(WkyTensor *a, int64_t dim) { return wky_rt::wrap(torch::cumprod(wky_rt::tensor(a), dim)); }
WkyTensor *wky_tensor_diff(WkyTensor *a, int64_t n, int64_t dim) { return wky_rt::wrap(torch::diff(wky_rt::tensor(a), n, dim)); }
WkyTensor *wky_tensor_var(WkyTensor *a) { return wky_rt::wrap(torch::var(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_var_dim(WkyTensor *a, int64_t dim, int32_t kd) { return wky_rt::wrap(torch::var(wky_rt::tensor(a), {dim}, true, kd != 0)); }
WkyTensor *wky_tensor_norm(WkyTensor *a, double p) { return wky_rt::wrap(torch::norm(wky_rt::tensor(a), p)); }
WkyTensor *wky_tensor_norm_dim(WkyTensor *a, double p, int64_t dim, int32_t kd) { return wky_rt::wrap(torch::norm(wky_rt::tensor(a), p, {dim}, kd != 0)); }
WkyTensor *wky_tensor_any(WkyTensor *a) { return wky_rt::wrap(wky_rt::tensor(a).any()); }
WkyTensor *wky_tensor_all(WkyTensor *a) { return wky_rt::wrap(wky_rt::tensor(a).all()); }
WkyTensor *wky_tensor_any_dim(WkyTensor *a, int64_t dim, int32_t kd) { return wky_rt::wrap(wky_rt::tensor(a).any(dim, kd != 0)); }
WkyTensor *wky_tensor_all_dim(WkyTensor *a, int64_t dim, int32_t kd) { return wky_rt::wrap(wky_rt::tensor(a).all(dim, kd != 0)); }
WkyTensor *wky_tensor_count_nonzero(WkyTensor *a) { return wky_rt::wrap(torch::count_nonzero(wky_rt::tensor(a))); }
int32_t wky_tensor_equal(WkyTensor *a, WkyTensor *b) { return torch::equal(wky_rt::tensor(a), wky_rt::tensor(b)) ? 1 : 0; }
WkyTensor *wky_tensor_real(WkyTensor *a)  { return wky_rt::wrap(torch::real(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_imag(WkyTensor *a)  { return wky_rt::wrap(torch::imag(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_angle(WkyTensor *a) { return wky_rt::wrap(torch::angle(wky_rt::tensor(a))); }
WkyTensor *wky_tensor_conj(WkyTensor *a)  { return wky_rt::wrap(torch::conj(wky_rt::tensor(a))); }

/* ---- In-place ops ---- */
WkyTensor *wky_tensor_add_(WkyTensor *a, WkyTensor *b) { wky_rt::tensor(a).add_(wky_rt::tensor(b)); return wky_tensor_retain(a); }
WkyTensor *wky_tensor_sub_(WkyTensor *a, WkyTensor *b) { wky_rt::tensor(a).sub_(wky_rt::tensor(b)); return wky_tensor_retain(a); }
WkyTensor *wky_tensor_mul_(WkyTensor *a, WkyTensor *b) { wky_rt::tensor(a).mul_(wky_rt::tensor(b)); return wky_tensor_retain(a); }
WkyTensor *wky_tensor_div_(WkyTensor *a, WkyTensor *b) { wky_rt::tensor(a).div_(wky_rt::tensor(b)); return wky_tensor_retain(a); }
WkyTensor *wky_tensor_zero_(WkyTensor *a)              { wky_rt::tensor(a).zero_(); return wky_tensor_retain(a); }
WkyTensor *wky_tensor_fill_(WkyTensor *a, double v)    { wky_rt::tensor(a).fill_(v); return wky_tensor_retain(a); }
WkyTensor *wky_tensor_copy_(WkyTensor *a, WkyTensor *s){ wky_rt::tensor(a).copy_(wky_rt::tensor(s)); return wky_tensor_retain(a); }
WkyTensor *wky_tensor_clamp_(WkyTensor *a, double lo, double hi) { wky_rt::tensor(a).clamp_(lo, hi); return wky_tensor_retain(a); }
WkyTensor *wky_tensor_relu_(WkyTensor *a)              { torch::relu_(wky_rt::tensor(a)); return wky_tensor_retain(a); }
WkyTensor *wky_tensor_normal_(WkyTensor *a, double m, double s) { wky_rt::tensor(a).normal_(m, s); return wky_tensor_retain(a); }
WkyTensor *wky_tensor_uniform_(WkyTensor *a, double lo, double hi) { wky_rt::tensor(a).uniform_(lo, hi); return wky_tensor_retain(a); }

/* ---- Sampling / random / threads / archive I/O ---- */
WkyTensor *wky_tensor_randint(int64_t lo, int64_t hi, const int64_t *dims, int64_t ndim, int32_t dev, int32_t dt) {
    return wky_rt::wrap(torch::randint(lo, hi, wky_rt::dims_vec(dims, ndim), wky_rt::make_opts(dev, dt < 0 ? WKY_DTYPE_I64 : dt)));
}
WkyTensor *wky_tensor_randperm(int64_t n, int32_t dev, int32_t dt) {
    return wky_rt::wrap(torch::randperm(n, wky_rt::make_opts(dev, dt < 0 ? WKY_DTYPE_I64 : dt)));
}
WkyTensor *wky_tensor_multinomial(WkyTensor *probs, int64_t ns, int32_t repl) {
    return wky_rt::wrap(torch::multinomial(wky_rt::tensor(probs), ns, repl != 0));
}
WkyTensor *wky_tensor_bernoulli(WkyTensor *probs) { return wky_rt::wrap(torch::bernoulli(wky_rt::tensor(probs))); }
WkyTensor *wky_tensor_normal_dist(double m, double s, const int64_t *dims, int64_t ndim, int32_t dev, int32_t dt) {
    return wky_rt::wrap(torch::normal(m, s, wky_rt::dims_vec(dims, ndim), c10::nullopt, wky_rt::make_opts(dev, dt)));
}
WkyTensor *wky_tensor_poisson(WkyTensor *rates) { return wky_rt::wrap(torch::poisson(wky_rt::tensor(rates))); }
void wky_torch_set_num_threads(int64_t n) { torch::set_num_threads(static_cast<int>(n)); }
int64_t wky_torch_get_num_threads(void) { return static_cast<int64_t>(torch::get_num_threads()); }
void wky_torch_save_tensor(WkyTensor *t, const char *path) {
    if (!t || !path) wky_rt::fatal("invalid args to torch.save");
    torch::save(wky_rt::tensor(t), path);
}
WkyTensor *wky_torch_load_tensor(const char *path) {
    if (!path) wky_rt::fatal("invalid path to torch.load");
    torch::Tensor t;
    torch::load(t, path);
    return wky_rt::wrap(std::move(t));
}
WkyTensor *wky_autograd_grad(WkyTensor *out, WkyTensor *inp) {
    auto gs = torch::autograd::grad({wky_rt::tensor(out)}, {wky_rt::tensor(inp)}, {}, c10::nullopt, true, false);
    return wky_rt::wrap(std::move(gs[0]));
}

/* ---- torch.linalg ---- */
WkyTensor *wky_linalg_norm(WkyTensor *a, double ord) {
    return wky_rt::wrap(torch::linalg_norm(wky_rt::tensor(a), ord));
}
WkyTensor *wky_linalg_vector_norm(WkyTensor *a, double ord, int64_t dim, int32_t kd) {
    return wky_rt::wrap(torch::linalg_vector_norm(wky_rt::tensor(a), ord, {dim}, kd != 0));
}
WkyTensor *wky_linalg_matrix_norm(WkyTensor *a, double ord, int32_t kd) {
    return wky_rt::wrap(torch::linalg_matrix_norm(wky_rt::tensor(a), ord, {-2, -1}, kd != 0));
}
WkyTensor *wky_linalg_det(WkyTensor *a)               { return wky_rt::wrap(torch::linalg_det(wky_rt::tensor(a))); }
WkyTensor *wky_linalg_slogdet_logabsdet(WkyTensor *a) { return wky_rt::wrap(std::get<1>(torch::linalg_slogdet(wky_rt::tensor(a)))); }
WkyTensor *wky_linalg_inv(WkyTensor *a)               { return wky_rt::wrap(torch::linalg_inv(wky_rt::tensor(a))); }
WkyTensor *wky_linalg_pinv(WkyTensor *a)              { return wky_rt::wrap(torch::linalg_pinv(wky_rt::tensor(a))); }
WkyTensor *wky_linalg_solve(WkyTensor *a, WkyTensor *b) { return wky_rt::wrap(torch::linalg_solve(wky_rt::tensor(a), wky_rt::tensor(b))); }
WkyTensor *wky_linalg_lstsq(WkyTensor *a, WkyTensor *b) { return wky_rt::wrap(std::get<0>(torch::linalg_lstsq(wky_rt::tensor(a), wky_rt::tensor(b)))); }
WkyTensor *wky_linalg_cholesky(WkyTensor *a)          { return wky_rt::wrap(torch::linalg_cholesky(wky_rt::tensor(a))); }
WkyTensor *wky_linalg_qr_q(WkyTensor *a)              { return wky_rt::wrap(std::get<0>(torch::linalg_qr(wky_rt::tensor(a)))); }
WkyTensor *wky_linalg_qr_r(WkyTensor *a)              { return wky_rt::wrap(std::get<1>(torch::linalg_qr(wky_rt::tensor(a)))); }
WkyTensor *wky_linalg_svd_s(WkyTensor *a)             { return wky_rt::wrap(std::get<1>(torch::linalg_svd(wky_rt::tensor(a), false))); }
WkyTensor *wky_linalg_eigvalsh(WkyTensor *a)          { return wky_rt::wrap(torch::linalg_eigvalsh(wky_rt::tensor(a))); }
WkyTensor *wky_linalg_matrix_power(WkyTensor *a, int64_t n) { return wky_rt::wrap(torch::linalg_matrix_power(wky_rt::tensor(a), n)); }
WkyTensor *wky_linalg_matrix_rank(WkyTensor *a)       { return wky_rt::wrap(torch::linalg_matrix_rank(wky_rt::tensor(a))); }
WkyTensor *wky_linalg_cond(WkyTensor *a)              { return wky_rt::wrap(torch::linalg_cond(wky_rt::tensor(a))); }

/* ---- torch.fft ---- */
WkyTensor *wky_fft_rfft(WkyTensor *a, int64_t n, int64_t dim) {
    return wky_rt::wrap(torch::fft_rfft(wky_rt::tensor(a), n > 0 ? c10::optional<int64_t>(n) : c10::nullopt, dim));
}
WkyTensor *wky_fft_irfft(WkyTensor *a, int64_t n, int64_t dim) {
    return wky_rt::wrap(torch::fft_irfft(wky_rt::tensor(a), n > 0 ? c10::optional<int64_t>(n) : c10::nullopt, dim));
}
WkyTensor *wky_fft_fft(WkyTensor *a, int64_t n, int64_t dim) {
    return wky_rt::wrap(torch::fft_fft(wky_rt::tensor(a), n > 0 ? c10::optional<int64_t>(n) : c10::nullopt, dim));
}
WkyTensor *wky_fft_ifft(WkyTensor *a, int64_t n, int64_t dim) {
    return wky_rt::wrap(torch::fft_ifft(wky_rt::tensor(a), n > 0 ? c10::optional<int64_t>(n) : c10::nullopt, dim));
}
WkyTensor *wky_fft_rfft2(WkyTensor *a)  { return wky_rt::wrap(torch::fft_rfft2(wky_rt::tensor(a))); }
WkyTensor *wky_fft_irfft2(WkyTensor *a) { return wky_rt::wrap(torch::fft_irfft2(wky_rt::tensor(a))); }
WkyTensor *wky_fft_fft2(WkyTensor *a)   { return wky_rt::wrap(torch::fft_fft2(wky_rt::tensor(a))); }
WkyTensor *wky_fft_ifft2(WkyTensor *a)  { return wky_rt::wrap(torch::fft_ifft2(wky_rt::tensor(a))); }
WkyTensor *wky_fft_fftshift(WkyTensor *a, int64_t dim) {
    return wky_rt::wrap(dim == INT64_MIN ? torch::fft_fftshift(wky_rt::tensor(a)) : torch::fft_fftshift(wky_rt::tensor(a), {dim}));
}
WkyTensor *wky_fft_ifftshift(WkyTensor *a, int64_t dim) {
    return wky_rt::wrap(dim == INT64_MIN ? torch::fft_ifftshift(wky_rt::tensor(a)) : torch::fft_ifftshift(wky_rt::tensor(a), {dim}));
}
WkyTensor *wky_fft_fftfreq(int64_t n, double d, int32_t dev, int32_t dt) {
    return wky_rt::wrap(torch::fft_fftfreq(n, d, wky_rt::make_opts(dev, dt)));
}
WkyTensor *wky_fft_rfftfreq(int64_t n, double d, int32_t dev, int32_t dt) {
    return wky_rt::wrap(torch::fft_rfftfreq(n, d, wky_rt::make_opts(dev, dt)));
}

/* ---- Extra optimizers & LR controls ---- */
WkyOptim *wky_optim_rmsprop(WkyModule *m, double lr, double alpha, double eps, double wd, double mom) {
    auto ps = wky_rt::gather_opt_params(m);
    auto opt = std::make_unique<torch::optim::RMSprop>(
        ps, torch::optim::RMSpropOptions(lr).alpha(alpha).eps(eps).weight_decay(wd).momentum(mom));
    return wky_rt::make_optim(std::move(ps), std::move(opt));
}
WkyOptim *wky_optim_adagrad(WkyModule *m, double lr, double lr_decay, double wd, double eps) {
    auto ps = wky_rt::gather_opt_params(m);
    auto opt = std::make_unique<torch::optim::Adagrad>(
        ps, torch::optim::AdagradOptions(lr).lr_decay(lr_decay).weight_decay(wd).eps(eps));
    return wky_rt::make_optim(std::move(ps), std::move(opt));
}
WkyOptim *wky_optim_lbfgs(WkyModule *m, double lr, int64_t max_iter) {
    auto ps = wky_rt::gather_opt_params(m);
    auto opt = std::make_unique<torch::optim::LBFGS>(
        ps, torch::optim::LBFGSOptions(lr).max_iter(max_iter));
    return wky_rt::make_optim(std::move(ps), std::move(opt));
}
double wky_optim_get_lr(const WkyOptim *o) { return wky_rt::optim_get_lr(o); }
void wky_optim_set_lr(WkyOptim *o, double lr) { wky_rt::optim_set_lr(o, lr); }

/* ---- LR Schedulers ---- */
WkyLRScheduler *wky_sched_retain(WkyLRScheduler *s) {
    if (s) s->refs.fetch_add(1, std::memory_order_relaxed);
    return s;
}
void wky_sched_free(WkyLRScheduler *s) {
    if (!s) return;
    if (s->refs.fetch_sub(1, std::memory_order_acq_rel) == 1) delete s;
}
WkyLRScheduler *wky_sched_step_lr(WkyOptim *o, int64_t step_size, double gamma) {
    auto *s = make_sched(WkyLRScheduler::STEP, o);
    s->step_size = step_size > 0 ? step_size : 1;
    s->gamma = gamma;
    return s;
}
WkyLRScheduler *wky_sched_multistep_lr(WkyOptim *o, const int64_t *ms, int64_t cnt, double gamma) {
    auto *s = make_sched(WkyLRScheduler::MULTISTEP, o);
    if (ms && cnt > 0) s->milestones.assign(ms, ms + cnt);
    s->gamma = gamma;
    return s;
}
WkyLRScheduler *wky_sched_exponential_lr(WkyOptim *o, double gamma) {
    auto *s = make_sched(WkyLRScheduler::EXP, o);
    s->gamma = gamma;
    return s;
}
WkyLRScheduler *wky_sched_cosine_annealing_lr(WkyOptim *o, int64_t t_max, double eta_min) {
    auto *s = make_sched(WkyLRScheduler::COSINE, o);
    s->t_max = t_max > 0 ? t_max : 1;
    s->eta_min = eta_min;
    return s;
}
WkyLRScheduler *wky_sched_linear_lr(WkyOptim *o, double sf, double ef, int64_t total_iters) {
    auto *s = make_sched(WkyLRScheduler::LINEAR, o);
    s->start_factor = sf;
    s->end_factor = ef;
    s->total_iters = total_iters > 0 ? total_iters : 1;
    s->apply(s->base_lr * sf);
    return s;
}
WkyLRScheduler *wky_sched_reduce_on_plateau(WkyOptim *o, double factor, int64_t patience, double min_lr) {
    auto *s = make_sched(WkyLRScheduler::PLATEAU, o);
    s->gamma = factor;
    s->patience = patience;
    s->min_lr = min_lr;
    return s;
}
void wky_sched_step(WkyLRScheduler *s) {
    if (!s) return;
    s->epoch++;
    switch (s->kind) {
    case WkyLRScheduler::STEP:
        if (s->epoch % s->step_size == 0) s->apply(s->last_lr * s->gamma);
        break;
    case WkyLRScheduler::MULTISTEP: {
        int64_t hits = 0;
        for (int64_t m : s->milestones) if (m == s->epoch) hits++;
        if (hits > 0) s->apply(s->last_lr * std::pow(s->gamma, static_cast<double>(hits)));
        break;
    }
    case WkyLRScheduler::EXP:
        s->apply(s->last_lr * s->gamma);
        break;
    case WkyLRScheduler::COSINE: {
        double pi = 3.14159265358979323846;
        double progress = std::min(static_cast<double>(s->epoch), static_cast<double>(s->t_max)) /
                          static_cast<double>(s->t_max);
        double lr = s->eta_min + 0.5 * (s->base_lr - s->eta_min) * (1.0 + std::cos(pi * progress));
        s->apply(lr);
        break;
    }
    case WkyLRScheduler::LINEAR: {
        double t = std::min(static_cast<double>(s->epoch) / static_cast<double>(s->total_iters), 1.0);
        double f = s->start_factor + (s->end_factor - s->start_factor) * t;
        s->apply(s->base_lr * f);
        break;
    }
    case WkyLRScheduler::PLATEAU:
        break;
    }
}
void wky_sched_step_metric(WkyLRScheduler *s, double metric) {
    if (!s || s->kind != WkyLRScheduler::PLATEAU) return;
    if (metric < s->best * (1.0 - 1e-4)) {
        s->best = metric;
        s->bad_epochs = 0;
    } else {
        s->bad_epochs++;
        if (s->bad_epochs > s->patience) {
            double nlr = std::max(s->last_lr * s->gamma, s->min_lr);
            s->apply(nlr);
            s->bad_epochs = 0;
        }
    }
}
double wky_sched_get_last_lr(const WkyLRScheduler *s) { return s ? s->last_lr : 0.0; }

/* ---- AMP GradScaler ---- */
WkyGradScaler *wky_scaler_retain(WkyGradScaler *g) {
    if (g) g->refs.fetch_add(1, std::memory_order_relaxed);
    return g;
}
void wky_scaler_free(WkyGradScaler *g) {
    if (!g) return;
    if (g->refs.fetch_sub(1, std::memory_order_acq_rel) == 1) delete g;
}
WkyGradScaler *wky_amp_grad_scaler(double init_s, double gf, double bf, int64_t gi) {
    auto *g = new WkyGradScaler();
    g->scale = init_s > 0.0 ? init_s : 65536.0;
    g->growth_factor = gf > 1.0 ? gf : 2.0;
    g->backoff_factor = (bf > 0.0 && bf < 1.0) ? bf : 0.5;
    g->growth_interval = gi > 0 ? gi : 2000;
    return g;
}
WkyTensor *wky_scaler_scale(WkyGradScaler *g, WkyTensor *loss) {
    if (!g) return wky_tensor_retain(loss);
    return wky_rt::wrap(wky_rt::tensor(loss) * g->scale);
}
void wky_scaler_unscale(WkyGradScaler *g, WkyOptim *o) {
    if (!g || !o || g->unscaled) return;
    double inv = 1.0 / g->scale;
    g->found_inf = false;
    for (auto &p : wky_rt::optim_params(o)) {
        if (!p.grad().defined()) continue;
        p.mutable_grad().mul_(inv);
        if (!torch::isfinite(p.grad()).all().item<bool>()) {
            g->found_inf = true;
        }
    }
    g->unscaled = true;
}
void wky_scaler_step(WkyGradScaler *g, WkyOptim *o) {
    if (!g || !o) return;
    if (!g->unscaled) wky_scaler_unscale(g, o);
    if (!g->found_inf) wky_optim_step(o);
}
void wky_scaler_update(WkyGradScaler *g) {
    if (!g) return;
    if (g->found_inf) {
        g->scale *= g->backoff_factor;
        g->growth_tracker = 0;
    } else {
        g->growth_tracker++;
        if (g->growth_tracker >= g->growth_interval) {
            g->scale *= g->growth_factor;
            g->growth_tracker = 0;
        }
    }
    g->found_inf = false;
    g->unscaled = false;
}
double wky_scaler_get_scale(const WkyGradScaler *g) { return g ? g->scale : 1.0; }

} // extern "C"
