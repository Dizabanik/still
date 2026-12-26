/* SPDX-License-Identifier: Apache-2.0 */
/* Internal C++ bridge shared between wky_torch.cc, wky_torch_layers.cc, and wky_torch_ops.cc. */
#ifndef WKY_TORCH_INTERNAL_H
#define WKY_TORCH_INTERNAL_H

#include "wky_torch.h"
#include <torch/torch.h>
#include <string>
#include <utility>
#include <vector>

struct WkyExtMod {
    virtual ~WkyExtMod() = default;
    virtual torch::Tensor forward(torch::Tensor x, bool training) = 0;
    virtual torch::Tensor forward_qkv(torch::Tensor /*q*/, torch::Tensor /*k*/, torch::Tensor /*v*/, bool /*tr*/) {
        throw std::runtime_error("module does not support 3-input q/k/v forward");
    }
    virtual torch::Tensor forward_2(torch::Tensor /*a*/, torch::Tensor /*b*/, bool /*tr*/) {
        throw std::runtime_error("module does not support 2-input forward");
    }
    virtual void on_to(WkyModule * /*self*/, torch::Device /*dev*/, c10::ScalarType /*dt*/) {}
    virtual bool on_to_raw(WkyModule * /*self*/, int32_t /*dev*/, int32_t /*dt*/) { return false; }
};

namespace wky_rt {
[[noreturn]] void fatal(const std::string &msg);
WkyTensor *wrap(torch::Tensor t);
torch::Tensor &tensor(WkyTensor *t);
const torch::Tensor &tensor(const WkyTensor *t);
torch::Dtype to_dtype(int32_t dt);
torch::Device to_device(int32_t dev);
torch::TensorOptions make_opts(int32_t dev, int32_t dt);
std::vector<int64_t> dims_vec(const int64_t *dims, int64_t ndim);
WkyModule *new_ext_module(std::shared_ptr<WkyExtMod> ext);
void mod_bind_param(WkyModule *m, const std::string &name, const torch::Tensor &t);
void mod_bind_buffer(WkyModule *m, const std::string &name, const torch::Tensor &t);
torch::Tensor mod_get_param_tensor(const WkyModule *m, const std::string &name);
torch::Tensor mod_get_buffer_tensor(const WkyModule *m, const std::string &name);
void mod_set_buffer_tensor(WkyModule *m, const std::string &name, torch::Tensor t);
std::vector<torch::Tensor> gather_opt_params(WkyModule *m);
WkyOptim *make_optim(std::vector<torch::Tensor> params, std::unique_ptr<torch::optim::Optimizer> opt);
std::vector<torch::Tensor> &optim_params(WkyOptim *o);
torch::optim::Optimizer *optim_raw(WkyOptim *o);
void optim_set_lr(WkyOptim *o, double lr);
double optim_get_lr(const WkyOptim *o);
std::shared_ptr<WkyExtMod> mod_get_ext(const WkyModule *m);
int32_t get_default_dev();
int32_t get_default_dt();
} // namespace wky_rt

#endif /* WKY_TORCH_INTERNAL_H */
