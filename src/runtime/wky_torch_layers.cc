/* SPDX-License-Identifier: Apache-2.0 */
/* Extended torch.nn modules, functional ops, init, and grad clipping backed by real LibTorch. */
#include "wky_torch_internal.h"

#include <cmath>
#include <cstring>
#include <string>
#include <vector>

namespace {

/* Generic wrapper around any real torch::nn::Module that mirrors all named_parameters()
 * and named_buffers() into WkyModule::params / WkyModule::buffers so Whisky's optimizer,
 * safetensors checkpointing, param_count(), and `.to()` match PyTorch exactly key-for-key. */
template <typename ModPtr>
void sync_nn_state(WkyModule *m, ModPtr &mod) {
    for (const auto &kv : mod->named_parameters(true)) {
        wky_rt::mod_bind_param(m, kv.key(), kv.value());
    }
    for (const auto &kv : mod->named_buffers(true)) {
        wky_rt::mod_bind_buffer(m, kv.key(), kv.value());
    }
}

template <typename ModPtr, typename FwdFn>
struct NNModExt final : WkyExtMod {
    ModPtr mod;
    FwdFn fn;
    NNModExt(ModPtr m, FwdFn f) : mod(std::move(m)), fn(std::move(f)) {}
    torch::Tensor forward(torch::Tensor x, bool training) override {
        mod->train(training);
        return fn(mod, std::move(x));
    }
    void on_to(WkyModule *self, torch::Device dev, c10::ScalarType dt) override {
        mod->to(dev, dt);
        sync_nn_state(self, mod);
    }
};

template <typename ModPtr, typename FwdFn>
WkyModule *wrap_nn(ModPtr mod, FwdFn fn, bool apply_default_opts = true) {
    if (apply_default_opts) {
        mod->to(wky_rt::to_device(wky_rt::get_default_dev()),
                wky_rt::to_dtype(wky_rt::get_default_dt()));
    }
    auto ext = std::make_shared<NNModExt<ModPtr, FwdFn>>(mod, std::move(fn));
    WkyModule *wm = wky_rt::new_ext_module(ext);
    sync_nn_state(wm, ext->mod);
    return wm;
}

template <typename FwdFn>
struct StatelessExt final : WkyExtMod {
    FwdFn fn;
    explicit StatelessExt(FwdFn f) : fn(std::move(f)) {}
    torch::Tensor forward(torch::Tensor x, bool training) override {
        return fn(std::move(x), training);
    }
};

template <typename FwdFn>
WkyModule *wrap_stateless(FwdFn fn) {
    return wky_rt::new_ext_module(std::make_shared<StatelessExt<FwdFn>>(std::move(fn)));
}

/* Specialized wrappers for multi-input modules (MHA, Transformer, Bilinear). */
struct MhaExt final : WkyExtMod {
    torch::nn::MultiheadAttention mod;
    explicit MhaExt(torch::nn::MultiheadAttention m) : mod(std::move(m)) {}
    torch::Tensor forward(torch::Tensor x, bool training) override {
        mod->train(training);
        return std::get<0>(mod->forward(x, x, x));
    }
    torch::Tensor forward_qkv(torch::Tensor q, torch::Tensor k, torch::Tensor v, bool training) override {
        mod->train(training);
        return std::get<0>(mod->forward(std::move(q), std::move(k), std::move(v)));
    }
    void on_to(WkyModule *self, torch::Device dev, c10::ScalarType dt) override {
        mod->to(dev, dt);
        sync_nn_state(self, mod);
    }
};

struct TransformerExt final : WkyExtMod {
    torch::nn::Transformer mod;
    explicit TransformerExt(torch::nn::Transformer m) : mod(std::move(m)) {}
    torch::Tensor forward(torch::Tensor x, bool training) override {
        mod->train(training);
        return mod->forward(x, x);
    }
    torch::Tensor forward_2(torch::Tensor src, torch::Tensor tgt, bool training) override {
        mod->train(training);
        return mod->forward(std::move(src), std::move(tgt));
    }
    void on_to(WkyModule *self, torch::Device dev, c10::ScalarType dt) override {
        mod->to(dev, dt);
        sync_nn_state(self, mod);
    }
};

struct BilinearExt final : WkyExtMod {
    torch::nn::Bilinear mod;
    explicit BilinearExt(torch::nn::Bilinear m) : mod(std::move(m)) {}
    torch::Tensor forward(torch::Tensor x, bool training) override {
        mod->train(training);
        return mod->forward(x, x);
    }
    torch::Tensor forward_2(torch::Tensor x1, torch::Tensor x2, bool training) override {
        mod->train(training);
        return mod->forward(std::move(x1), std::move(x2));
    }
    void on_to(WkyModule *self, torch::Device dev, c10::ScalarType dt) override {
        mod->to(dev, dt);
        sync_nn_state(self, mod);
    }
};

/* Helper for optional tensor arguments */
c10::optional<torch::Tensor> opt_t(WkyTensor *t) {
    return t ? c10::optional<torch::Tensor>(wky_rt::tensor(t)) : c10::nullopt;
}

template <typename ModPtr>
torch::Tensor rnn_fwd_first(ModPtr &mod, torch::Tensor x) {
    return std::get<0>(mod->forward(std::move(x)));
}

/* Note: for BatchNorm/InstanceNorm, we keep num_batches_tracked as int64 on `.to()`! */
template <typename ModPtr>
struct NormExt final : WkyExtMod {
    ModPtr mod;
    explicit NormExt(ModPtr m) : mod(std::move(m)) {}
    torch::Tensor forward(torch::Tensor x, bool training) override {
        mod->train(training);
        return mod->forward(std::move(x));
    }
    void on_to(WkyModule *self, torch::Device dev, c10::ScalarType dt) override {
        mod->to(dev, dt);
        for (const auto &kv : mod->named_buffers(true)) {
            if (kv.key() == "num_batches_tracked" && kv.value().scalar_type() != torch::kInt64) {
                kv.value().set_data(kv.value().to(torch::TensorOptions().device(dev).dtype(torch::kInt64)));
            }
        }
        sync_nn_state(self, mod);
    }
};

template <typename ModPtr>
WkyModule *wrap_norm(ModPtr mod) {
    auto dev = wky_rt::to_device(wky_rt::get_default_dev());
    mod->to(dev, wky_rt::to_dtype(wky_rt::get_default_dt()));
    for (const auto &kv : mod->named_buffers(true)) {
        if (kv.key() == "num_batches_tracked" && kv.value().scalar_type() != torch::kInt64)
            kv.value().set_data(kv.value().to(torch::TensorOptions().device(dev).dtype(torch::kInt64)));
    }
    auto ext = std::make_shared<NormExt<ModPtr>>(mod);
    WkyModule *wm = wky_rt::new_ext_module(ext);
    sync_nn_state(wm, ext->mod);
    return wm;
}

} // namespace

extern "C" {

/* ---- Normalization ---- */
WkyModule *wky_nn_batchnorm1d(int64_t nf, double eps, double mom, int32_t affine, int32_t track) {
    return wrap_norm(torch::nn::BatchNorm1d(
        torch::nn::BatchNorm1dOptions(nf).eps(eps).momentum(mom).affine(affine != 0).track_running_stats(track != 0)));
}
WkyModule *wky_nn_batchnorm2d(int64_t nf, double eps, double mom, int32_t affine, int32_t track) {
    return wrap_norm(torch::nn::BatchNorm2d(
        torch::nn::BatchNorm2dOptions(nf).eps(eps).momentum(mom).affine(affine != 0).track_running_stats(track != 0)));
}
WkyModule *wky_nn_batchnorm3d(int64_t nf, double eps, double mom, int32_t affine, int32_t track) {
    return wrap_norm(torch::nn::BatchNorm3d(
        torch::nn::BatchNorm3dOptions(nf).eps(eps).momentum(mom).affine(affine != 0).track_running_stats(track != 0)));
}
WkyModule *wky_nn_instancenorm1d(int64_t nf, double eps, double mom, int32_t affine, int32_t track) {
    return wrap_norm(torch::nn::InstanceNorm1d(
        torch::nn::InstanceNorm1dOptions(nf).eps(eps).momentum(mom).affine(affine != 0).track_running_stats(track != 0)));
}
WkyModule *wky_nn_instancenorm2d(int64_t nf, double eps, double mom, int32_t affine, int32_t track) {
    return wrap_norm(torch::nn::InstanceNorm2d(
        torch::nn::InstanceNorm2dOptions(nf).eps(eps).momentum(mom).affine(affine != 0).track_running_stats(track != 0)));
}
WkyModule *wky_nn_instancenorm3d(int64_t nf, double eps, double mom, int32_t affine, int32_t track) {
    return wrap_norm(torch::nn::InstanceNorm3d(
        torch::nn::InstanceNorm3dOptions(nf).eps(eps).momentum(mom).affine(affine != 0).track_running_stats(track != 0)));
}
WkyModule *wky_nn_groupnorm(int64_t ng, int64_t nc, double eps, int32_t affine) {
    return wrap_nn(torch::nn::GroupNorm(torch::nn::GroupNormOptions(ng, nc).eps(eps).affine(affine != 0)),
                   [](torch::nn::GroupNorm &m, torch::Tensor x) { return m->forward(std::move(x)); });
}

WkyTensor *wky_f_batch_norm(WkyTensor *x, WkyTensor *rm, WkyTensor *rv, WkyTensor *w, WkyTensor *b,
                            int32_t training, double momentum, double eps) {
    return wky_rt::wrap(torch::batch_norm(wky_rt::tensor(x), opt_t(w), opt_t(b), opt_t(rm), opt_t(rv),
                                          training != 0, momentum, eps, true));
}
WkyTensor *wky_f_instance_norm(WkyTensor *x, WkyTensor *rm, WkyTensor *rv, WkyTensor *w, WkyTensor *b,
                               int32_t use_input_stats, double momentum, double eps) {
    return wky_rt::wrap(torch::instance_norm(wky_rt::tensor(x), opt_t(w), opt_t(b), opt_t(rm), opt_t(rv),
                                             use_input_stats != 0, momentum, eps, true));
}
WkyTensor *wky_f_group_norm(WkyTensor *x, int64_t groups, WkyTensor *w, WkyTensor *b, double eps) {
    return wky_rt::wrap(torch::group_norm(wky_rt::tensor(x), groups, opt_t(w), opt_t(b), eps, true));
}
WkyTensor *wky_f_rms_norm(WkyTensor *x, const int64_t *ns, int64_t ndim, WkyTensor *w, double eps) {
    return wky_rt::wrap(at::rms_norm(wky_rt::tensor(x), wky_rt::dims_vec(ns, ndim), opt_t(w), eps));
}
WkyTensor *wky_f_normalize(WkyTensor *x, double p, int64_t dim, double eps) {
    namespace F = torch::nn::functional;
    return wky_rt::wrap(F::normalize(wky_rt::tensor(x), F::NormalizeFuncOptions().p(p).dim(dim).eps(eps)));
}

/* ---- Convolutions ---- */
WkyModule *wky_nn_conv1d(int64_t ic, int64_t oc, int64_t k, int64_t s, int64_t p, int64_t d, int64_t g, int32_t bias) {
    return wrap_nn(torch::nn::Conv1d(torch::nn::Conv1dOptions(ic, oc, k).stride(s).padding(p).dilation(d).groups(g).bias(bias != 0)),
                   [](torch::nn::Conv1d &m, torch::Tensor x) { return m->forward(std::move(x)); });
}
WkyModule *wky_nn_conv2d_ex(int64_t ic, int64_t oc, int64_t k, int64_t s, int64_t p, int64_t d, int64_t g, int32_t bias) {
    return wrap_nn(torch::nn::Conv2d(torch::nn::Conv2dOptions(ic, oc, k).stride(s).padding(p).dilation(d).groups(g).bias(bias != 0)),
                   [](torch::nn::Conv2d &m, torch::Tensor x) { return m->forward(std::move(x)); });
}
WkyModule *wky_nn_conv3d(int64_t ic, int64_t oc, int64_t k, int64_t s, int64_t p, int64_t d, int64_t g, int32_t bias) {
    return wrap_nn(torch::nn::Conv3d(torch::nn::Conv3dOptions(ic, oc, k).stride(s).padding(p).dilation(d).groups(g).bias(bias != 0)),
                   [](torch::nn::Conv3d &m, torch::Tensor x) { return m->forward(std::move(x)); });
}
WkyModule *wky_nn_conv_transpose1d(int64_t ic, int64_t oc, int64_t k, int64_t s, int64_t p, int64_t op, int64_t d, int64_t g, int32_t bias) {
    return wrap_nn(torch::nn::ConvTranspose1d(
                       torch::nn::ConvTranspose1dOptions(ic, oc, k).stride(s).padding(p).output_padding(op).dilation(d).groups(g).bias(bias != 0)),
                   [](torch::nn::ConvTranspose1d &m, torch::Tensor x) { return m->forward(std::move(x)); });
}
WkyModule *wky_nn_conv_transpose2d(int64_t ic, int64_t oc, int64_t k, int64_t s, int64_t p, int64_t op, int64_t d, int64_t g, int32_t bias) {
    return wrap_nn(torch::nn::ConvTranspose2d(
                       torch::nn::ConvTranspose2dOptions(ic, oc, k).stride(s).padding(p).output_padding(op).dilation(d).groups(g).bias(bias != 0)),
                   [](torch::nn::ConvTranspose2d &m, torch::Tensor x) { return m->forward(std::move(x)); });
}
WkyModule *wky_nn_conv_transpose3d(int64_t ic, int64_t oc, int64_t k, int64_t s, int64_t p, int64_t op, int64_t d, int64_t g, int32_t bias) {
    return wrap_nn(torch::nn::ConvTranspose3d(
                       torch::nn::ConvTranspose3dOptions(ic, oc, k).stride(s).padding(p).output_padding(op).dilation(d).groups(g).bias(bias != 0)),
                   [](torch::nn::ConvTranspose3d &m, torch::Tensor x) { return m->forward(std::move(x)); });
}

WkyTensor *wky_f_conv1d(WkyTensor *x, WkyTensor *w, WkyTensor *b, int64_t s, int64_t p, int64_t d, int64_t g) {
    return wky_rt::wrap(torch::conv1d(wky_rt::tensor(x), wky_rt::tensor(w), opt_t(b), {s}, {p}, {d}, g));
}
WkyTensor *wky_f_conv2d_ex(WkyTensor *x, WkyTensor *w, WkyTensor *b, int64_t s, int64_t p, int64_t d, int64_t g) {
    return wky_rt::wrap(torch::conv2d(wky_rt::tensor(x), wky_rt::tensor(w), opt_t(b), {s, s}, {p, p}, {d, d}, g));
}
WkyTensor *wky_f_conv3d(WkyTensor *x, WkyTensor *w, WkyTensor *b, int64_t s, int64_t p, int64_t d, int64_t g) {
    return wky_rt::wrap(torch::conv3d(wky_rt::tensor(x), wky_rt::tensor(w), opt_t(b), {s, s, s}, {p, p, p}, {d, d, d}, g));
}
WkyTensor *wky_f_conv_transpose1d(WkyTensor *x, WkyTensor *w, WkyTensor *b, int64_t s, int64_t p, int64_t op, int64_t d, int64_t g) {
    return wky_rt::wrap(torch::conv_transpose1d(wky_rt::tensor(x), wky_rt::tensor(w), opt_t(b), {s}, {p}, {op}, g, {d}));
}
WkyTensor *wky_f_conv_transpose2d(WkyTensor *x, WkyTensor *w, WkyTensor *b, int64_t s, int64_t p, int64_t op, int64_t d, int64_t g) {
    return wky_rt::wrap(torch::conv_transpose2d(wky_rt::tensor(x), wky_rt::tensor(w), opt_t(b), {s, s}, {p, p}, {op, op}, g, {d, d}));
}
WkyTensor *wky_f_conv_transpose3d(WkyTensor *x, WkyTensor *w, WkyTensor *b, int64_t s, int64_t p, int64_t op, int64_t d, int64_t g) {
    return wky_rt::wrap(torch::conv_transpose3d(wky_rt::tensor(x), wky_rt::tensor(w), opt_t(b), {s, s, s}, {p, p, p}, {op, op, op}, g, {d, d, d}));
}

/* ---- Pooling / Adaptive / Padding / Shape / Dropout variants ---- */
WkyModule *wky_nn_max_pool1d(int64_t k, int64_t s, int64_t p, int64_t d) {
    return wrap_stateless([=](torch::Tensor x, bool) { return torch::max_pool1d(x, {k}, {s}, {p}, {d}); });
}
WkyModule *wky_nn_max_pool2d(int64_t k, int64_t s, int64_t p, int64_t d) {
    return wrap_stateless([=](torch::Tensor x, bool) { return torch::max_pool2d(x, {k, k}, {s, s}, {p, p}, {d, d}); });
}
WkyModule *wky_nn_max_pool3d(int64_t k, int64_t s, int64_t p, int64_t d) {
    return wrap_stateless([=](torch::Tensor x, bool) { return torch::max_pool3d(x, {k, k, k}, {s, s, s}, {p, p, p}, {d, d, d}); });
}
WkyModule *wky_nn_avg_pool1d(int64_t k, int64_t s, int64_t p) {
    return wrap_stateless([=](torch::Tensor x, bool) { return torch::avg_pool1d(x, {k}, {s}, {p}); });
}
WkyModule *wky_nn_avg_pool2d(int64_t k, int64_t s, int64_t p) {
    return wrap_stateless([=](torch::Tensor x, bool) { return torch::avg_pool2d(x, {k, k}, {s, s}, {p, p}); });
}
WkyModule *wky_nn_avg_pool3d(int64_t k, int64_t s, int64_t p) {
    return wrap_stateless([=](torch::Tensor x, bool) { return torch::avg_pool3d(x, {k, k, k}, {s, s, s}, {p, p, p}); });
}
WkyModule *wky_nn_adaptive_avg_pool1d(int64_t out_sz) {
    return wrap_stateless([=](torch::Tensor x, bool) { return torch::adaptive_avg_pool1d(x, {out_sz}); });
}
WkyModule *wky_nn_adaptive_avg_pool2d(int64_t h, int64_t w) {
    return wrap_stateless([=](torch::Tensor x, bool) { return torch::adaptive_avg_pool2d(x, {h, w}); });
}
WkyModule *wky_nn_adaptive_avg_pool3d(int64_t d, int64_t h, int64_t w) {
    return wrap_stateless([=](torch::Tensor x, bool) { return torch::adaptive_avg_pool3d(x, {d, h, w}); });
}
WkyModule *wky_nn_adaptive_max_pool1d(int64_t out_sz) {
    return wrap_stateless([=](torch::Tensor x, bool) { return std::get<0>(torch::adaptive_max_pool1d(x, {out_sz})); });
}
WkyModule *wky_nn_adaptive_max_pool2d(int64_t h, int64_t w) {
    return wrap_stateless([=](torch::Tensor x, bool) { return std::get<0>(torch::adaptive_max_pool2d(x, {h, w})); });
}
WkyModule *wky_nn_adaptive_max_pool3d(int64_t d, int64_t h, int64_t w) {
    return wrap_stateless([=](torch::Tensor x, bool) { return std::get<0>(torch::adaptive_max_pool3d(x, {d, h, w})); });
}
WkyModule *wky_nn_flatten(int64_t s, int64_t e) {
    return wrap_stateless([=](torch::Tensor x, bool) { return torch::flatten(x, s, e); });
}
WkyModule *wky_nn_unflatten(int64_t dim, const int64_t *sizes, int64_t ndim) {
    auto sv = wky_rt::dims_vec(sizes, ndim);
    return wrap_stateless([dim, sv](torch::Tensor x, bool) { return x.unflatten(dim, sv); });
}
WkyModule *wky_nn_pixel_shuffle(int64_t u) {
    return wrap_stateless([=](torch::Tensor x, bool) { return torch::pixel_shuffle(x, u); });
}
WkyModule *wky_nn_pixel_unshuffle(int64_t d) {
    return wrap_stateless([=](torch::Tensor x, bool) { return torch::pixel_unshuffle(x, d); });
}
WkyModule *wky_nn_upsample(double scale, const char *mode, int32_t align_corners) {
    std::string md(mode ? mode : "nearest");
    return wrap_stateless([scale, md, align_corners](torch::Tensor x, bool) {
        namespace F = torch::nn::functional;
        auto opts = F::InterpolateFuncOptions();
        int64_t sp = x.dim() - 2;
        if (sp <= 0) sp = 1;
        opts.scale_factor(std::vector<double>(static_cast<size_t>(sp), scale));
        if (md == "linear") { opts.mode(torch::kLinear); opts.align_corners(align_corners != 0); }
        else if (md == "bilinear") { opts.mode(torch::kBilinear); opts.align_corners(align_corners != 0); }
        else if (md == "bicubic") { opts.mode(torch::kBicubic); opts.align_corners(align_corners != 0); }
        else if (md == "trilinear") { opts.mode(torch::kTrilinear); opts.align_corners(align_corners != 0); }
        else { opts.mode(torch::kNearest); }
        return F::interpolate(x, opts);
    });
}
WkyModule *wky_nn_zero_pad2d(int64_t l, int64_t r, int64_t t, int64_t b) {
    return wrap_stateless([=](torch::Tensor x, bool) { return torch::constant_pad_nd(x, {l, r, t, b}, 0.0); });
}
WkyModule *wky_nn_constant_pad(const int64_t *pad, int64_t n, double val) {
    auto pv = wky_rt::dims_vec(pad, n);
    return wrap_stateless([pv, val](torch::Tensor x, bool) { return torch::constant_pad_nd(x, pv, val); });
}
WkyModule *wky_nn_reflection_pad(const int64_t *pad, int64_t n) {
    auto pv = wky_rt::dims_vec(pad, n);
    return wrap_stateless([pv](torch::Tensor x, bool) {
        if (pv.size() == 2) return torch::reflection_pad1d(x, pv);
        if (pv.size() == 4) return torch::reflection_pad2d(x, pv);
        return torch::reflection_pad3d(x, pv);
    });
}
WkyModule *wky_nn_replication_pad(const int64_t *pad, int64_t n) {
    auto pv = wky_rt::dims_vec(pad, n);
    return wrap_stateless([pv](torch::Tensor x, bool) {
        if (pv.size() == 2) return torch::replication_pad1d(x, pv);
        if (pv.size() == 4) return torch::replication_pad2d(x, pv);
        return torch::replication_pad3d(x, pv);
    });
}
WkyModule *wky_nn_dropout1d(double p) {
    return wrap_stateless([=](torch::Tensor x, bool tr) { return torch::feature_dropout(x, p, tr); });
}
WkyModule *wky_nn_dropout2d(double p) {
    return wrap_stateless([=](torch::Tensor x, bool tr) { return torch::feature_dropout(x, p, tr); });
}
WkyModule *wky_nn_dropout3d(double p) {
    return wrap_stateless([=](torch::Tensor x, bool tr) { return torch::feature_dropout(x, p, tr); });
}
WkyModule *wky_nn_alpha_dropout(double p) {
    return wrap_stateless([=](torch::Tensor x, bool tr) { return torch::alpha_dropout(x, p, tr); });
}
WkyModule *wky_nn_unfold(int64_t k, int64_t d, int64_t p, int64_t s) {
    return wrap_stateless([=](torch::Tensor x, bool) {
        namespace F = torch::nn::functional;
        return F::unfold(x, F::UnfoldFuncOptions({k, k}).dilation({d, d}).padding({p, p}).stride({s, s}));
    });
}
WkyModule *wky_nn_fold(int64_t oh, int64_t ow, int64_t k, int64_t d, int64_t p, int64_t s) {
    return wrap_stateless([=](torch::Tensor x, bool) {
        namespace F = torch::nn::functional;
        return F::fold(x, F::FoldFuncOptions({oh, ow}, {k, k}).dilation({d, d}).padding({p, p}).stride({s, s}));
    });
}

WkyTensor *wky_f_max_pool1d(WkyTensor *x, int64_t k, int64_t s, int64_t p, int64_t d) {
    return wky_rt::wrap(torch::max_pool1d(wky_rt::tensor(x), {k}, {s}, {p}, {d}));
}
WkyTensor *wky_f_max_pool3d(WkyTensor *x, int64_t k, int64_t s, int64_t p, int64_t d) {
    return wky_rt::wrap(torch::max_pool3d(wky_rt::tensor(x), {k, k, k}, {s, s, s}, {p, p, p}, {d, d, d}));
}
WkyTensor *wky_f_avg_pool1d(WkyTensor *x, int64_t k, int64_t s, int64_t p) {
    return wky_rt::wrap(torch::avg_pool1d(wky_rt::tensor(x), {k}, {s}, {p}));
}
WkyTensor *wky_f_avg_pool2d(WkyTensor *x, int64_t k, int64_t s, int64_t p) {
    return wky_rt::wrap(torch::avg_pool2d(wky_rt::tensor(x), {k, k}, {s, s}, {p, p}));
}
WkyTensor *wky_f_avg_pool3d(WkyTensor *x, int64_t k, int64_t s, int64_t p) {
    return wky_rt::wrap(torch::avg_pool3d(wky_rt::tensor(x), {k, k, k}, {s, s, s}, {p, p, p}));
}
WkyTensor *wky_f_adaptive_avg_pool1d(WkyTensor *x, int64_t out_sz) {
    return wky_rt::wrap(torch::adaptive_avg_pool1d(wky_rt::tensor(x), {out_sz}));
}
WkyTensor *wky_f_adaptive_avg_pool2d(WkyTensor *x, int64_t h, int64_t w) {
    return wky_rt::wrap(torch::adaptive_avg_pool2d(wky_rt::tensor(x), {h, w}));
}
WkyTensor *wky_f_adaptive_avg_pool3d(WkyTensor *x, int64_t d, int64_t h, int64_t w) {
    return wky_rt::wrap(torch::adaptive_avg_pool3d(wky_rt::tensor(x), {d, h, w}));
}
WkyTensor *wky_f_adaptive_max_pool1d(WkyTensor *x, int64_t out_sz) {
    return wky_rt::wrap(std::get<0>(torch::adaptive_max_pool1d(wky_rt::tensor(x), {out_sz})));
}
WkyTensor *wky_f_adaptive_max_pool2d(WkyTensor *x, int64_t h, int64_t w) {
    return wky_rt::wrap(std::get<0>(torch::adaptive_max_pool2d(wky_rt::tensor(x), {h, w})));
}
WkyTensor *wky_f_adaptive_max_pool3d(WkyTensor *x, int64_t d, int64_t h, int64_t w) {
    return wky_rt::wrap(std::get<0>(torch::adaptive_max_pool3d(wky_rt::tensor(x), {d, h, w})));
}
WkyTensor *wky_f_pad(WkyTensor *x, const int64_t *pad, int64_t n, const char *mode, double val) {
    auto pv = wky_rt::dims_vec(pad, n);
    std::string md(mode ? mode : "constant");
    if (md == "reflect") {
        if (pv.size() == 2) return wky_rt::wrap(torch::reflection_pad1d(wky_rt::tensor(x), pv));
        if (pv.size() == 4) return wky_rt::wrap(torch::reflection_pad2d(wky_rt::tensor(x), pv));
        return wky_rt::wrap(torch::reflection_pad3d(wky_rt::tensor(x), pv));
    }
    if (md == "replicate") {
        if (pv.size() == 2) return wky_rt::wrap(torch::replication_pad1d(wky_rt::tensor(x), pv));
        if (pv.size() == 4) return wky_rt::wrap(torch::replication_pad2d(wky_rt::tensor(x), pv));
        return wky_rt::wrap(torch::replication_pad3d(wky_rt::tensor(x), pv));
    }
    return wky_rt::wrap(torch::constant_pad_nd(wky_rt::tensor(x), pv, val));
}
WkyTensor *wky_f_interpolate(WkyTensor *x, const int64_t *size, int64_t ndim, double scale, const char *mode, int32_t align_corners) {
    namespace F = torch::nn::functional;
    auto opts = F::InterpolateFuncOptions();
    if (size && ndim > 0) opts.size(wky_rt::dims_vec(size, ndim));
    else {
        int64_t sp = wky_rt::tensor(x).dim() - 2;
        if (sp <= 0) sp = 1;
        opts.scale_factor(std::vector<double>(static_cast<size_t>(sp), scale));
    }
    std::string md(mode ? mode : "nearest");
    if (md == "linear") { opts.mode(torch::kLinear); opts.align_corners(align_corners != 0); }
    else if (md == "bilinear") { opts.mode(torch::kBilinear); opts.align_corners(align_corners != 0); }
    else if (md == "bicubic") { opts.mode(torch::kBicubic); opts.align_corners(align_corners != 0); }
    else if (md == "trilinear") { opts.mode(torch::kTrilinear); opts.align_corners(align_corners != 0); }
    else if (md == "area") { opts.mode(torch::kArea); }
    else { opts.mode(torch::kNearest); }
    return wky_rt::wrap(F::interpolate(wky_rt::tensor(x), opts));
}
WkyTensor *wky_f_pixel_shuffle(WkyTensor *x, int64_t u) {
    return wky_rt::wrap(torch::pixel_shuffle(wky_rt::tensor(x), u));
}
WkyTensor *wky_f_pixel_unshuffle(WkyTensor *x, int64_t d) {
    return wky_rt::wrap(torch::pixel_unshuffle(wky_rt::tensor(x), d));
}
WkyTensor *wky_f_unfold(WkyTensor *x, int64_t k, int64_t d, int64_t p, int64_t s) {
    namespace F = torch::nn::functional;
    return wky_rt::wrap(F::unfold(wky_rt::tensor(x), F::UnfoldFuncOptions({k, k}).dilation({d, d}).padding({p, p}).stride({s, s})));
}
WkyTensor *wky_f_fold(WkyTensor *x, int64_t oh, int64_t ow, int64_t k, int64_t d, int64_t p, int64_t s) {
    namespace F = torch::nn::functional;
    return wky_rt::wrap(F::fold(wky_rt::tensor(x), F::FoldFuncOptions({oh, ow}, {k, k}).dilation({d, d}).padding({p, p}).stride({s, s})));
}
WkyTensor *wky_f_dropout1d(WkyTensor *x, double p, int32_t tr) { return wky_rt::wrap(torch::feature_dropout(wky_rt::tensor(x), p, tr != 0)); }
WkyTensor *wky_f_dropout2d(WkyTensor *x, double p, int32_t tr) { return wky_rt::wrap(torch::feature_dropout(wky_rt::tensor(x), p, tr != 0)); }
WkyTensor *wky_f_dropout3d(WkyTensor *x, double p, int32_t tr) { return wky_rt::wrap(torch::feature_dropout(wky_rt::tensor(x), p, tr != 0)); }
WkyTensor *wky_f_alpha_dropout(WkyTensor *x, double p, int32_t tr) { return wky_rt::wrap(torch::alpha_dropout(wky_rt::tensor(x), p, tr != 0)); }

/* ---- Activations ---- */
WkyModule *wky_nn_elu(double a) { return wrap_stateless([=](torch::Tensor x, bool) { return torch::elu(x, a); }); }
WkyModule *wky_nn_selu(void)    { return wrap_stateless([](torch::Tensor x, bool) { return torch::selu(x); }); }
WkyModule *wky_nn_celu(double a){ return wrap_stateless([=](torch::Tensor x, bool) { return torch::celu(x, a); }); }
WkyModule *wky_nn_mish(void)    { return wrap_stateless([](torch::Tensor x, bool) { return torch::mish(x); }); }
WkyModule *wky_nn_hardswish(void)  { return wrap_stateless([](torch::Tensor x, bool) { return torch::hardswish(x); }); }
WkyModule *wky_nn_hardsigmoid(void){ return wrap_stateless([](torch::Tensor x, bool) { return torch::hardsigmoid(x); }); }
WkyModule *wky_nn_hardtanh(double lo, double hi) { return wrap_stateless([=](torch::Tensor x, bool) { return torch::hardtanh(x, lo, hi); }); }
WkyModule *wky_nn_leaky_relu(double ns) { return wrap_stateless([=](torch::Tensor x, bool) { return torch::leaky_relu(x, ns); }); }
WkyModule *wky_nn_prelu(int64_t np, double init) {
    return wrap_nn(torch::nn::PReLU(torch::nn::PReLUOptions().num_parameters(np).init(init)),
                   [](torch::nn::PReLU &m, torch::Tensor x) { return m->forward(std::move(x)); });
}
WkyModule *wky_nn_softplus(double beta, double thr) { return wrap_stateless([=](torch::Tensor x, bool) { return torch::softplus(x, beta, thr); }); }
WkyModule *wky_nn_softsign(void)    { return wrap_stateless([](torch::Tensor x, bool) { return x / (1.0 + torch::abs(x)); }); }
WkyModule *wky_nn_log_sigmoid(void) { return wrap_stateless([](torch::Tensor x, bool) { return torch::log_sigmoid(x); }); }
WkyModule *wky_nn_softmax(int64_t dim) { return wrap_stateless([=](torch::Tensor x, bool) { return torch::softmax(x, dim); }); }
WkyModule *wky_nn_log_softmax(int64_t dim) { return wrap_stateless([=](torch::Tensor x, bool) { return torch::log_softmax(x, dim); }); }
WkyModule *wky_nn_glu(int64_t dim)  { return wrap_stateless([=](torch::Tensor x, bool) { return torch::glu(x, dim); }); }
WkyModule *wky_nn_relu6(void)       { return wrap_stateless([](torch::Tensor x, bool) { return torch::hardtanh(x, 0.0, 6.0); }); }

WkyTensor *wky_f_elu(WkyTensor *x, double a) { return wky_rt::wrap(torch::elu(wky_rt::tensor(x), a)); }
WkyTensor *wky_f_selu(WkyTensor *x)          { return wky_rt::wrap(torch::selu(wky_rt::tensor(x))); }
WkyTensor *wky_f_celu(WkyTensor *x, double a){ return wky_rt::wrap(torch::celu(wky_rt::tensor(x), a)); }
WkyTensor *wky_f_mish(WkyTensor *x)          { return wky_rt::wrap(torch::mish(wky_rt::tensor(x))); }
WkyTensor *wky_f_hardswish(WkyTensor *x)     { return wky_rt::wrap(torch::hardswish(wky_rt::tensor(x))); }
WkyTensor *wky_f_hardsigmoid(WkyTensor *x)   { return wky_rt::wrap(torch::hardsigmoid(wky_rt::tensor(x))); }
WkyTensor *wky_f_hardtanh(WkyTensor *x, double lo, double hi) { return wky_rt::wrap(torch::hardtanh(wky_rt::tensor(x), lo, hi)); }
WkyTensor *wky_f_prelu(WkyTensor *x, WkyTensor *w) { return wky_rt::wrap(torch::prelu(wky_rt::tensor(x), wky_rt::tensor(w))); }
WkyTensor *wky_f_softsign(WkyTensor *x)      { const auto &t = wky_rt::tensor(x); return wky_rt::wrap(t / (1.0 + torch::abs(t))); }
WkyTensor *wky_f_log_sigmoid(WkyTensor *x)   { return wky_rt::wrap(torch::log_sigmoid(wky_rt::tensor(x))); }
WkyTensor *wky_f_relu6(WkyTensor *x)         { return wky_rt::wrap(torch::hardtanh(wky_rt::tensor(x), 0.0, 6.0)); }
WkyTensor *wky_f_glu(WkyTensor *x, int64_t dim) { return wky_rt::wrap(torch::glu(wky_rt::tensor(x), dim)); }
WkyTensor *wky_f_tanhshrink(WkyTensor *x)    { const auto &t = wky_rt::tensor(x); return wky_rt::wrap(t - torch::tanh(t)); }
WkyTensor *wky_f_softshrink(WkyTensor *x, double l) { return wky_rt::wrap(torch::softshrink(wky_rt::tensor(x), l)); }
WkyTensor *wky_f_hardshrink(WkyTensor *x, double l) { return wky_rt::wrap(torch::hardshrink(wky_rt::tensor(x), l)); }

/* ---- Losses & Similarity ---- */
WkyTensor *wky_f_smooth_l1_loss(WkyTensor *p, WkyTensor *t, double beta) {
    return wky_rt::wrap(torch::smooth_l1_loss(wky_rt::tensor(p), wky_rt::tensor(t), at::Reduction::Mean, beta));
}
WkyTensor *wky_f_huber_loss(WkyTensor *p, WkyTensor *t, double delta) {
    return wky_rt::wrap(torch::huber_loss(wky_rt::tensor(p), wky_rt::tensor(t), at::Reduction::Mean, delta));
}
WkyTensor *wky_f_binary_cross_entropy(WkyTensor *p, WkyTensor *t) {
    return wky_rt::wrap(torch::binary_cross_entropy(wky_rt::tensor(p), wky_rt::tensor(t)));
}
WkyTensor *wky_f_nll_loss(WkyTensor *lp, WkyTensor *tgt) {
    return wky_rt::wrap(torch::nll_loss(wky_rt::tensor(lp), wky_rt::tensor(tgt).to(torch::kInt64)));
}
WkyTensor *wky_f_kl_div(WkyTensor *inp, WkyTensor *tgt, int32_t log_target) {
    namespace F = torch::nn::functional;
    return wky_rt::wrap(F::kl_div(wky_rt::tensor(inp), wky_rt::tensor(tgt),
                                  F::KLDivFuncOptions().reduction(torch::kBatchMean).log_target(log_target != 0)));
}
WkyTensor *wky_f_cosine_embedding_loss(WkyTensor *x1, WkyTensor *x2, WkyTensor *y, double margin) {
    return wky_rt::wrap(torch::cosine_embedding_loss(wky_rt::tensor(x1), wky_rt::tensor(x2), wky_rt::tensor(y), margin));
}
WkyTensor *wky_f_triplet_margin_loss(WkyTensor *a, WkyTensor *p, WkyTensor *n, double margin, double p_norm) {
    return wky_rt::wrap(torch::triplet_margin_loss(wky_rt::tensor(a), wky_rt::tensor(p), wky_rt::tensor(n), margin, p_norm));
}
WkyTensor *wky_f_margin_ranking_loss(WkyTensor *x1, WkyTensor *x2, WkyTensor *y, double margin) {
    return wky_rt::wrap(torch::margin_ranking_loss(wky_rt::tensor(x1), wky_rt::tensor(x2), wky_rt::tensor(y), margin));
}
WkyTensor *wky_f_poisson_nll_loss(WkyTensor *inp, WkyTensor *tgt, int32_t log_inp, int32_t full, double eps) {
    return wky_rt::wrap(torch::poisson_nll_loss(wky_rt::tensor(inp), wky_rt::tensor(tgt),
                                                log_inp != 0, full != 0, eps, at::Reduction::Mean));
}
WkyTensor *wky_f_ctc_loss(WkyTensor *lp, WkyTensor *tgt, WkyTensor *il, WkyTensor *tl, int64_t blank) {
    return wky_rt::wrap(torch::ctc_loss(wky_rt::tensor(lp), wky_rt::tensor(tgt),
                                        wky_rt::tensor(il).to(torch::kInt64),
                                        wky_rt::tensor(tl).to(torch::kInt64), blank));
}
WkyTensor *wky_f_cosine_similarity(WkyTensor *x1, WkyTensor *x2, int64_t dim, double eps) {
    return wky_rt::wrap(torch::cosine_similarity(wky_rt::tensor(x1), wky_rt::tensor(x2), dim, eps));
}
WkyTensor *wky_f_pairwise_distance(WkyTensor *x1, WkyTensor *x2, double p, double eps) {
    return wky_rt::wrap(torch::pairwise_distance(wky_rt::tensor(x1), wky_rt::tensor(x2), p, eps));
}
WkyTensor *wky_f_one_hot(WkyTensor *t, int64_t num_classes) {
    return wky_rt::wrap(torch::one_hot(wky_rt::tensor(t).to(torch::kInt64), num_classes));
}

/* ---- RNN / LSTM / GRU / MHA / Transformer / Bilinear / EmbeddingBag / Sequential ---- */
WkyModule *wky_nn_rnn(int64_t in_sz, int64_t hid_sz, int64_t layers, int32_t bias, int32_t bf, double drop, int32_t bidir) {
    return wrap_nn(torch::nn::RNN(torch::nn::RNNOptions(in_sz, hid_sz).num_layers(layers).bias(bias != 0)
                                      .batch_first(bf != 0).dropout(drop).bidirectional(bidir != 0)),
                   [](torch::nn::RNN &m, torch::Tensor x) { return rnn_fwd_first(m, std::move(x)); });
}
WkyModule *wky_nn_lstm(int64_t in_sz, int64_t hid_sz, int64_t layers, int32_t bias, int32_t bf, double drop, int32_t bidir) {
    return wrap_nn(torch::nn::LSTM(torch::nn::LSTMOptions(in_sz, hid_sz).num_layers(layers).bias(bias != 0)
                                       .batch_first(bf != 0).dropout(drop).bidirectional(bidir != 0)),
                   [](torch::nn::LSTM &m, torch::Tensor x) { return rnn_fwd_first(m, std::move(x)); });
}
WkyModule *wky_nn_gru(int64_t in_sz, int64_t hid_sz, int64_t layers, int32_t bias, int32_t bf, double drop, int32_t bidir) {
    return wrap_nn(torch::nn::GRU(torch::nn::GRUOptions(in_sz, hid_sz).num_layers(layers).bias(bias != 0)
                                      .batch_first(bf != 0).dropout(drop).bidirectional(bidir != 0)),
                   [](torch::nn::GRU &m, torch::Tensor x) { return rnn_fwd_first(m, std::move(x)); });
}
WkyModule *wky_nn_rnn_cell(int64_t in_sz, int64_t hid_sz, int32_t bias) {
    return wrap_nn(torch::nn::RNNCell(torch::nn::RNNCellOptions(in_sz, hid_sz).bias(bias != 0)),
                   [](torch::nn::RNNCell &m, torch::Tensor x) { return m->forward(std::move(x)); });
}
WkyModule *wky_nn_lstm_cell(int64_t in_sz, int64_t hid_sz, int32_t bias) {
    return wrap_nn(torch::nn::LSTMCell(torch::nn::LSTMCellOptions(in_sz, hid_sz).bias(bias != 0)),
                   [](torch::nn::LSTMCell &m, torch::Tensor x) { return std::get<0>(m->forward(std::move(x))); });
}
WkyModule *wky_nn_gru_cell(int64_t in_sz, int64_t hid_sz, int32_t bias) {
    return wrap_nn(torch::nn::GRUCell(torch::nn::GRUCellOptions(in_sz, hid_sz).bias(bias != 0)),
                   [](torch::nn::GRUCell &m, torch::Tensor x) { return m->forward(std::move(x)); });
}
WkyModule *wky_nn_multihead_attention(int64_t embed_dim, int64_t num_heads, double drop, int32_t bias) {
    auto mod = torch::nn::MultiheadAttention(
        torch::nn::MultiheadAttentionOptions(embed_dim, num_heads).dropout(drop).bias(bias != 0));
    mod->to(wky_rt::to_device(wky_rt::get_default_dev()), wky_rt::to_dtype(wky_rt::get_default_dt()));
    auto ext = std::make_shared<MhaExt>(mod);
    WkyModule *wm = wky_rt::new_ext_module(ext);
    sync_nn_state(wm, ext->mod);
    return wm;
}
WkyModule *wky_nn_transformer_encoder_layer(int64_t dm, int64_t nh, int64_t dff, double drop) {
    return wrap_nn(torch::nn::TransformerEncoderLayer(
                       torch::nn::TransformerEncoderLayerOptions(dm, nh).dim_feedforward(dff).dropout(drop)),
                   [](torch::nn::TransformerEncoderLayer &m, torch::Tensor x) { return m->forward(std::move(x)); });
}
WkyModule *wky_nn_transformer_decoder_layer(int64_t dm, int64_t nh, int64_t dff, double drop) {
    return wrap_nn(torch::nn::TransformerDecoderLayer(
                       torch::nn::TransformerDecoderLayerOptions(dm, nh).dim_feedforward(dff).dropout(drop)),
                   [](torch::nn::TransformerDecoderLayer &m, torch::Tensor x) { return m->forward(x, x); });
}
WkyModule *wky_nn_transformer_encoder(int64_t dm, int64_t nh, int64_t dff, double drop, int64_t nl) {
    torch::nn::TransformerEncoderLayer layer(
        torch::nn::TransformerEncoderLayerOptions(dm, nh).dim_feedforward(dff).dropout(drop));
    return wrap_nn(torch::nn::TransformerEncoder(layer, nl),
                   [](torch::nn::TransformerEncoder &m, torch::Tensor x) { return m->forward(std::move(x)); });
}
WkyModule *wky_nn_transformer_decoder(int64_t dm, int64_t nh, int64_t dff, double drop, int64_t nl) {
    torch::nn::TransformerDecoderLayer layer(
        torch::nn::TransformerDecoderLayerOptions(dm, nh).dim_feedforward(dff).dropout(drop));
    return wrap_nn(torch::nn::TransformerDecoder(layer, nl),
                   [](torch::nn::TransformerDecoder &m, torch::Tensor x) { return m->forward(x, x); });
}
WkyModule *wky_nn_transformer(int64_t dm, int64_t nh, int64_t ne, int64_t nd, int64_t dff, double drop) {
    auto mod = torch::nn::Transformer(
        torch::nn::TransformerOptions(dm, nh).num_encoder_layers(ne).num_decoder_layers(nd)
            .dim_feedforward(dff).dropout(drop));
    mod->to(wky_rt::to_device(wky_rt::get_default_dev()), wky_rt::to_dtype(wky_rt::get_default_dt()));
    auto ext = std::make_shared<TransformerExt>(mod);
    WkyModule *wm = wky_rt::new_ext_module(ext);
    sync_nn_state(wm, ext->mod);
    return wm;
}
WkyModule *wky_nn_bilinear(int64_t i1, int64_t i2, int64_t out_f, int32_t bias) {
    auto mod = torch::nn::Bilinear(torch::nn::BilinearOptions(i1, i2, out_f).bias(bias != 0));
    mod->to(wky_rt::to_device(wky_rt::get_default_dev()), wky_rt::to_dtype(wky_rt::get_default_dt()));
    auto ext = std::make_shared<BilinearExt>(mod);
    WkyModule *wm = wky_rt::new_ext_module(ext);
    sync_nn_state(wm, ext->mod);
    return wm;
}
WkyModule *wky_nn_embedding_bag(int64_t num_emb, int64_t emb_dim, const char *mode) {
    torch::nn::EmbeddingBagOptions opts(num_emb, emb_dim);
    std::string md(mode ? mode : "mean");
    if (md == "sum") opts.mode(torch::kSum);
    else if (md == "max") opts.mode(torch::kMax);
    else opts.mode(torch::kMean);
    return wrap_nn(torch::nn::EmbeddingBag(opts),
                   [](torch::nn::EmbeddingBag &m, torch::Tensor x) { return m->forward(x.to(torch::kInt64)); });
}
WkyModule *wky_nn_sequential(WkyModule *const *mods, int64_t count) {
    std::vector<WkyModule *> owned;
    owned.reserve(static_cast<size_t>(count > 0 ? count : 0));
    for (int64_t i = 0; i < count; ++i) {
        if (!mods[i]) continue;
        owned.push_back(wky_module_retain(mods[i]));
    }
    struct SeqExt final : WkyExtMod {
        std::vector<WkyModule *> items;
        explicit SeqExt(std::vector<WkyModule *> v) : items(std::move(v)) {}
        ~SeqExt() override { for (auto *m : items) wky_module_free(m); }
        torch::Tensor forward(torch::Tensor x, bool) override {
            WkyTensor *cur = wky_rt::wrap(std::move(x));
            for (auto *m : items) {
                WkyTensor *nxt = wky_module_call_forward(m, cur);
                wky_tensor_free(cur);
                cur = nxt;
            }
            torch::Tensor out = wky_rt::tensor(cur);
            wky_tensor_free(cur);
            return out;
        }
        bool on_to_raw(WkyModule *, int32_t dev, int32_t dt) override {
            for (auto *m : items) wky_module_to(m, dev, dt);
            return true;
        }
    };
    WkyModule *wrap_m = wky_rt::new_ext_module(std::make_shared<SeqExt>(std::move(owned)));
    for (int64_t i = 0; i < count; ++i) {
        if (mods[i]) wky_module_register_submodule_idx(wrap_m, i, mods[i]);
    }
    return wrap_m;
}

WkyTensor *wky_nn_mha_forward(WkyModule *m, WkyTensor *q, WkyTensor *k, WkyTensor *v, int32_t need_weights) {
    (void)need_weights;
    auto ext = wky_rt::mod_get_ext(m);
    if (!ext) wky_rt::fatal("mha_forward called on non-MultiheadAttention module");
    return wky_rt::wrap(ext->forward_qkv(wky_rt::tensor(q), wky_rt::tensor(k), wky_rt::tensor(v),
                                         wky_module_is_training(m) != 0));
}
WkyTensor *wky_nn_transformer_forward(WkyModule *m, WkyTensor *src, WkyTensor *tgt) {
    auto ext = wky_rt::mod_get_ext(m);
    if (!ext) wky_rt::fatal("transformer_forward called on non-Transformer module");
    return wky_rt::wrap(ext->forward_2(wky_rt::tensor(src), wky_rt::tensor(tgt),
                                       wky_module_is_training(m) != 0));
}
WkyTensor *wky_nn_bilinear_forward(WkyModule *m, WkyTensor *x1, WkyTensor *x2) {
    auto ext = wky_rt::mod_get_ext(m);
    if (ext) return wky_rt::wrap(ext->forward_2(wky_rt::tensor(x1), wky_rt::tensor(x2),
                                                wky_module_is_training(m) != 0));
    WkyTensor *wp = wky_module_get_param(m, "weight");
    WkyTensor *bp = wky_module_get_param(m, "bias");
    if (!wp) wky_rt::fatal("bilinear module missing weight parameter");
    auto res = torch::bilinear(wky_rt::tensor(x1), wky_rt::tensor(x2), wky_rt::tensor(wp), opt_t(bp));
    wky_tensor_free(wp);
    if (bp) wky_tensor_free(bp);
    return wky_rt::wrap(std::move(res));
}

/* ---- Grad clipping & nn.init.* ---- */
double wky_nn_clip_grad_norm(WkyModule *m, double max_norm, double norm_type) {
    auto ps = wky_rt::gather_opt_params(m);
    return torch::nn::utils::clip_grad_norm_(ps, max_norm, norm_type);
}
void wky_nn_clip_grad_value(WkyModule *m, double clip_value) {
    auto ps = wky_rt::gather_opt_params(m);
    torch::nn::utils::clip_grad_value_(ps, clip_value);
}
void wky_init_xavier_uniform(WkyTensor *t, double g) { torch::NoGradGuard ng; torch::nn::init::xavier_uniform_(wky_rt::tensor(t), g); }
void wky_init_xavier_normal(WkyTensor *t, double g)  { torch::NoGradGuard ng; torch::nn::init::xavier_normal_(wky_rt::tensor(t), g); }
void wky_init_kaiming_uniform(WkyTensor *t, double a){ torch::NoGradGuard ng; torch::nn::init::kaiming_uniform_(wky_rt::tensor(t), a); }
void wky_init_kaiming_normal(WkyTensor *t, double a) { torch::NoGradGuard ng; torch::nn::init::kaiming_normal_(wky_rt::tensor(t), a); }
void wky_init_orthogonal(WkyTensor *t, double g)     { torch::NoGradGuard ng; torch::nn::init::orthogonal_(wky_rt::tensor(t), g); }
void wky_init_normal(WkyTensor *t, double m, double s) { torch::NoGradGuard ng; torch::nn::init::normal_(wky_rt::tensor(t), m, s); }
void wky_init_uniform(WkyTensor *t, double lo, double hi) { torch::NoGradGuard ng; torch::nn::init::uniform_(wky_rt::tensor(t), lo, hi); }
void wky_init_constant(WkyTensor *t, double v) { torch::NoGradGuard ng; torch::nn::init::constant_(wky_rt::tensor(t), v); }
void wky_init_zeros(WkyTensor *t) { torch::NoGradGuard ng; torch::nn::init::zeros_(wky_rt::tensor(t)); }
void wky_init_ones(WkyTensor *t)  { torch::NoGradGuard ng; torch::nn::init::ones_(wky_rt::tensor(t)); }

} // extern "C"
