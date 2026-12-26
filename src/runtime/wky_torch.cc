/* SPDX-License-Identifier: Apache-2.0 */
/* Real LibTorch 2.x C ABI runtime + HuggingFace safetensors I/O for Whisky. */
#include "wky_torch_internal.h"

#include <torch/torch.h>
#include <torch/autograd.h>
#include <algorithm>
#include <atomic>
#include <cctype>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <memory>
#include <mutex>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {

thread_local int32_t g_default_device = WKY_DEV_CPU;
thread_local int32_t g_default_dtype  = WKY_DTYPE_F32;

[[noreturn]] void wky_torch_fatal(const std::string &msg) {
    std::fprintf(stderr, "Whisky torch error: %s\n", msg.c_str());
    std::abort();
}

template <typename Operation>
auto torch_at(const char *site, Operation op) -> decltype(op()) {
    try {
        return op();
    } catch (const c10::Error &error) {
        wky_torch_fatal(std::string(site) + ": " + error.what_without_backtrace());
    } catch (const std::exception &error) {
        wky_torch_fatal(std::string(site) + ": " + error.what());
    }
}

torch::Dtype to_torch_dtype(int32_t dt) {
    switch (dt) {
    case WKY_DTYPE_F32:  return torch::kFloat32;
    case WKY_DTYPE_F64:  return torch::kFloat64;
    case WKY_DTYPE_F16:  return torch::kFloat16;
    case WKY_DTYPE_BF16: return torch::kBFloat16;
    case WKY_DTYPE_I64:  return torch::kInt64;
    case WKY_DTYPE_I32:  return torch::kInt32;
    case WKY_DTYPE_I16:  return torch::kInt16;
    case WKY_DTYPE_I8:   return torch::kInt8;
    case WKY_DTYPE_U8:   return torch::kUInt8;
    case WKY_DTYPE_BOOL: return torch::kBool;
    default: wky_torch_fatal("invalid dtype id " + std::to_string(dt));
    }
}

int32_t from_torch_dtype(c10::ScalarType st) {
    switch (st) {
    case c10::ScalarType::Float:    return WKY_DTYPE_F32;
    case c10::ScalarType::Double:   return WKY_DTYPE_F64;
    case c10::ScalarType::Half:     return WKY_DTYPE_F16;
    case c10::ScalarType::BFloat16: return WKY_DTYPE_BF16;
    case c10::ScalarType::Long:     return WKY_DTYPE_I64;
    case c10::ScalarType::Int:      return WKY_DTYPE_I32;
    case c10::ScalarType::Short:    return WKY_DTYPE_I16;
    case c10::ScalarType::Char:     return WKY_DTYPE_I8;
    case c10::ScalarType::Byte:     return WKY_DTYPE_U8;
    case c10::ScalarType::Bool:     return WKY_DTYPE_BOOL;
    default: return WKY_DTYPE_F32;
    }
}

torch::Device to_torch_device(int32_t dev) {
    switch (dev) {
    case WKY_DEV_CPU:  return torch::Device(torch::kCPU);
    case WKY_DEV_CUDA:
        if (!torch::cuda::is_available())
            wky_torch_fatal("default device = cuda requested, but CUDA is not available on this host");
        return torch::Device(torch::kCUDA);
    case WKY_DEV_MPS:
        if (!torch::mps::is_available())
            wky_torch_fatal("default device = mps requested, but MPS is not available on this host");
        return torch::Device(torch::kMPS);
    default: wky_torch_fatal("invalid device id " + std::to_string(dev));
    }
}

int32_t from_torch_device(torch::Device dev) {
    if (dev.is_cuda()) return WKY_DEV_CUDA;
    if (dev.is_mps())  return WKY_DEV_MPS;
    return WKY_DEV_CPU;
}

torch::TensorOptions make_opts(int32_t device, int32_t dtype) {
    int32_t d = (device < 0) ? g_default_device : device;
    int32_t t = (dtype < 0)  ? g_default_dtype  : dtype;
    return torch::TensorOptions().device(to_torch_device(d)).dtype(to_torch_dtype(t));
}

const char *safetensors_dtype_str(c10::ScalarType st) {
    switch (st) {
    case c10::ScalarType::Float:    return "F32";
    case c10::ScalarType::Double:   return "F64";
    case c10::ScalarType::Half:     return "F16";
    case c10::ScalarType::BFloat16: return "BF16";
    case c10::ScalarType::Long:     return "I64";
    case c10::ScalarType::Int:      return "I32";
    case c10::ScalarType::Short:    return "I16";
    case c10::ScalarType::Char:     return "I8";
    case c10::ScalarType::Byte:     return "U8";
    case c10::ScalarType::Bool:     return "BOOL";
    default: wky_torch_fatal("unsupported dtype for safetensors");
    }
}

c10::ScalarType parse_safetensors_dtype(const std::string &s) {
    if (s == "F32")  return c10::ScalarType::Float;
    if (s == "F64")  return c10::ScalarType::Double;
    if (s == "F16")  return c10::ScalarType::Half;
    if (s == "BF16") return c10::ScalarType::BFloat16;
    if (s == "I64")  return c10::ScalarType::Long;
    if (s == "I32")  return c10::ScalarType::Int;
    if (s == "I16")  return c10::ScalarType::Short;
    if (s == "I8")   return c10::ScalarType::Char;
    if (s == "U8")   return c10::ScalarType::Byte;
    if (s == "BOOL") return c10::ScalarType::Bool;
    wky_torch_fatal("unknown safetensors dtype: " + s);
}

std::string json_escape(const std::string &s) {
    std::string out;
    out.reserve(s.size() + 4);
    for (char c : s) {
        if (c == '"' || c == '\\') { out.push_back('\\'); out.push_back(c); }
        else out.push_back(c);
    }
    return out;
}

/* Minimal strict JSON parser for safetensors headers. */
struct JsonReader {
    const std::string &s;
    size_t i = 0;
    void ws() { while (i < s.size() && std::isspace(static_cast<unsigned char>(s[i]))) ++i; }
    void expect(char c) {
        ws();
        if (i >= s.size() || s[i] != c)
            wky_torch_fatal(std::string("malformed safetensors header: expected '") + c + "'");
        ++i;
    }
    std::string parse_str() {
        expect('"');
        std::string out;
        while (i < s.size() && s[i] != '"') {
            if (s[i] == '\\' && i + 1 < s.size()) {
                ++i;
                out.push_back(s[i++]);
            } else {
                out.push_back(s[i++]);
            }
        }
        expect('"');
        return out;
    }
    int64_t parse_int() {
        ws();
        size_t st = i;
        if (i < s.size() && s[i] == '-') ++i;
        while (i < s.size() && std::isdigit(static_cast<unsigned char>(s[i]))) ++i;
        if (i == st) wky_torch_fatal("malformed safetensors header: expected integer");
        return std::stoll(s.substr(st, i - st));
    }
    void skip_val() {
        ws();
        if (i >= s.size()) return;
        if (s[i] == '"') { (void)parse_str(); }
        else if (s[i] == '{') {
            ++i; ws();
            if (i < s.size() && s[i] == '}') { ++i; return; }
            for (;;) {
                (void)parse_str(); expect(':'); skip_val(); ws();
                if (i < s.size() && s[i] == ',') { ++i; continue; }
                expect('}'); return;
            }
        } else if (s[i] == '[') {
            ++i; ws();
            if (i < s.size() && s[i] == ']') { ++i; return; }
            for (;;) {
                skip_val(); ws();
                if (i < s.size() && s[i] == ',') { ++i; continue; }
                expect(']'); return;
            }
        } else {
            while (i < s.size() && s[i] != ',' && s[i] != '}' && s[i] != ']') ++i;
        }
    }
};

struct SafetensorEntry {
    std::string dtype;
    std::vector<int64_t> shape;
    size_t start = 0;
    size_t end = 0;
};

std::map<std::string, torch::Tensor> load_safetensors_file(const std::string &path) {
    std::ifstream in(path, std::ios::binary);
    if (!in) wky_torch_fatal("failed to open safetensors file: " + path);
    uint64_t hdr_len = 0;
    in.read(reinterpret_cast<char *>(&hdr_len), 8);
    if (!in || hdr_len == 0 || hdr_len > (64ULL << 20))
        wky_torch_fatal("invalid safetensors header length in: " + path);
    std::string hdr(hdr_len, '\0');
    in.read(&hdr[0], static_cast<std::streamsize>(hdr_len));
    if (!in) wky_torch_fatal("truncated safetensors header in: " + path);
    in.seekg(0, std::ios::end);
    size_t total_sz = static_cast<size_t>(in.tellg());
    size_t data_base = 8u + static_cast<size_t>(hdr_len);
    size_t data_sz = total_sz - data_base;
    std::vector<char> blob(data_sz);
    in.seekg(static_cast<std::streamoff>(data_base), std::ios::beg);
    if (data_sz > 0) {
        in.read(blob.data(), static_cast<std::streamsize>(data_sz));
        if (!in) wky_torch_fatal("truncated safetensors data in: " + path);
    }

    JsonReader jr{hdr};
    std::map<std::string, SafetensorEntry> entries;
    jr.expect('{');
    jr.ws();
    if (jr.i < hdr.size() && hdr[jr.i] != '}') {
        for (;;) {
            std::string key = jr.parse_str();
            jr.expect(':');
            if (key == "__metadata__") {
                jr.skip_val();
            } else {
                SafetensorEntry e;
                jr.expect('{');
                jr.ws();
                if (jr.i < hdr.size() && hdr[jr.i] != '}') {
                    for (;;) {
                        std::string fk = jr.parse_str();
                        jr.expect(':');
                        if (fk == "dtype") e.dtype = jr.parse_str();
                        else if (fk == "shape") {
                            jr.expect('[');
                            jr.ws();
                            if (jr.i < hdr.size() && hdr[jr.i] != ']') {
                                for (;;) {
                                    e.shape.push_back(jr.parse_int());
                                    jr.ws();
                                    if (jr.i < hdr.size() && hdr[jr.i] == ',') { ++jr.i; continue; }
                                    break;
                                }
                            }
                            jr.expect(']');
                        } else if (fk == "data_offsets") {
                            jr.expect('[');
                            e.start = static_cast<size_t>(jr.parse_int());
                            jr.expect(',');
                            e.end = static_cast<size_t>(jr.parse_int());
                            jr.expect(']');
                        } else {
                            jr.skip_val();
                        }
                        jr.ws();
                        if (jr.i < hdr.size() && hdr[jr.i] == ',') { ++jr.i; continue; }
                        break;
                    }
                }
                jr.expect('}');
                if (e.end < e.start || e.end > data_sz)
                    wky_torch_fatal("safetensors data offset out of bounds for key: " + key);
                entries[key] = std::move(e);
            }
            jr.ws();
            if (jr.i < hdr.size() && hdr[jr.i] == ',') { ++jr.i; continue; }
            break;
        }
    }
    jr.expect('}');

    std::map<std::string, torch::Tensor> out;
    for (auto &kv : entries) {
        const auto &e = kv.second;
        auto st = parse_safetensors_dtype(e.dtype);
        auto t = torch::empty(e.shape, torch::TensorOptions().dtype(st).device(torch::kCPU));
        size_t nbytes = static_cast<size_t>(t.nbytes());
        if (nbytes != (e.end - e.start))
            wky_torch_fatal("safetensors byte size mismatch for key: " + kv.first);
        if (nbytes > 0) std::memcpy(t.data_ptr(), blob.data() + e.start, nbytes);
        out[kv.first] = std::move(t);
    }
    return out;
}

void save_safetensors_file(const std::string &path,
                           const std::vector<std::pair<std::string, torch::Tensor>> &tensors) {
    struct Rec { std::string name; torch::Tensor cpu; size_t start, end; };
    std::vector<Rec> recs;
    recs.reserve(tensors.size());
    size_t offset = 0;
    for (const auto &kv : tensors) {
        auto c = kv.second.detach().to(torch::kCPU).contiguous();
        size_t nb = static_cast<size_t>(c.nbytes());
        recs.push_back({kv.first, std::move(c), offset, offset + nb});
        offset += nb;
    }
    std::ostringstream hdr;
    hdr << "{";
    for (size_t i = 0; i < recs.size(); ++i) {
        if (i > 0) hdr << ",";
        hdr << "\"" << json_escape(recs[i].name) << "\":{"
            << "\"dtype\":\"" << safetensors_dtype_str(recs[i].cpu.scalar_type()) << "\","
            << "\"shape\":[";
        auto sizes = recs[i].cpu.sizes();
        for (size_t d = 0; d < sizes.size(); ++d) {
            if (d > 0) hdr << ",";
            hdr << sizes[d];
        }
        hdr << "],\"data_offsets\":[" << recs[i].start << "," << recs[i].end << "]}";
    }
    hdr << "}";
    std::string hstr = hdr.str();
    while (hstr.size() % 8 != 0) hstr.push_back(' ');
    uint64_t hlen = static_cast<uint64_t>(hstr.size());
    std::ofstream out(path, std::ios::binary | std::ios::trunc);
    if (!out) wky_torch_fatal("failed to open safetensors file for write: " + path);
    out.write(reinterpret_cast<const char *>(&hlen), 8);
    out.write(hstr.data(), static_cast<std::streamsize>(hstr.size()));
    for (const auto &r : recs) {
        size_t nb = r.end - r.start;
        if (nb > 0) out.write(static_cast<const char *>(r.cpu.data_ptr()), static_cast<std::streamsize>(nb));
    }
    if (!out) wky_torch_fatal("failed writing safetensors file: " + path);
}

/* Autograd wrappers for fused native Whisky @kernel loops. */
class WkyKernel1F32Fn : public torch::autograd::Function<WkyKernel1F32Fn> {
public:
    static torch::Tensor forward(torch::autograd::AutogradContext *ctx,
                                 torch::Tensor x,
                                 int64_t fwd_addr,
                                 int64_t bwd_addr) {
        auto orig_dev = x.device();
        auto orig_dt = x.scalar_type();
        auto xc = x.to(torch::kCPU).to(torch::kFloat32).contiguous();
        auto out = torch::empty_like(xc);
        auto fwd = reinterpret_cast<WkyKernel1FwdFn>(static_cast<uintptr_t>(fwd_addr));
        fwd(xc.data_ptr<float>(), out.data_ptr<float>(), xc.numel());
        ctx->save_for_backward({xc});
        ctx->saved_data["bwd"] = bwd_addr;
        ctx->saved_data["dev_type"] = static_cast<int64_t>(orig_dev.type());
        ctx->saved_data["dt"] = static_cast<int64_t>(orig_dt);
        return out.to(orig_dev, orig_dt);
    }
    static torch::autograd::variable_list backward(torch::autograd::AutogradContext *ctx,
                                                   torch::autograd::variable_list grad_outputs) {
        auto saved = ctx->get_saved_variables();
        auto xc = saved[0];
        auto orig_dev = static_cast<c10::DeviceType>(ctx->saved_data["dev_type"].toInt());
        auto orig_dt = static_cast<c10::ScalarType>(ctx->saved_data["dt"].toInt());
        auto dyc = grad_outputs[0].to(torch::kCPU).to(torch::kFloat32).contiguous();
        auto dx = torch::empty_like(xc);
        auto bwd = reinterpret_cast<WkyKernel1BwdFn>(static_cast<uintptr_t>(ctx->saved_data["bwd"].toInt()));
        bwd(xc.data_ptr<float>(), dyc.data_ptr<float>(), dx.data_ptr<float>(), xc.numel());
        return { dx.to(torch::Device(orig_dev), orig_dt), torch::Tensor(), torch::Tensor() };
    }
};

class WkyKernel1F64Fn : public torch::autograd::Function<WkyKernel1F64Fn> {
public:
    static torch::Tensor forward(torch::autograd::AutogradContext *ctx,
                                 torch::Tensor x, int64_t fwd_addr, int64_t bwd_addr) {
        auto orig_dev = x.device();
        auto orig_dt = x.scalar_type();
        auto xc = x.to(torch::kCPU).to(torch::kFloat64).contiguous();
        auto out = torch::empty_like(xc);
        auto fwd = reinterpret_cast<WkyKernel1FwdF64Fn>(static_cast<uintptr_t>(fwd_addr));
        fwd(xc.data_ptr<double>(), out.data_ptr<double>(), xc.numel());
        ctx->save_for_backward({xc});
        ctx->saved_data["bwd"] = bwd_addr;
        ctx->saved_data["dev_type"] = static_cast<int64_t>(orig_dev.type());
        ctx->saved_data["dt"] = static_cast<int64_t>(orig_dt);
        return out.to(orig_dev, orig_dt);
    }
    static torch::autograd::variable_list backward(torch::autograd::AutogradContext *ctx,
                                                   torch::autograd::variable_list grad_outputs) {
        auto saved = ctx->get_saved_variables();
        auto xc = saved[0];
        auto orig_dev = static_cast<c10::DeviceType>(ctx->saved_data["dev_type"].toInt());
        auto orig_dt = static_cast<c10::ScalarType>(ctx->saved_data["dt"].toInt());
        auto dyc = grad_outputs[0].to(torch::kCPU).to(torch::kFloat64).contiguous();
        auto dx = torch::empty_like(xc);
        auto bwd = reinterpret_cast<WkyKernel1BwdF64Fn>(static_cast<uintptr_t>(ctx->saved_data["bwd"].toInt()));
        bwd(xc.data_ptr<double>(), dyc.data_ptr<double>(), dx.data_ptr<double>(), xc.numel());
        return { dx.to(torch::Device(orig_dev), orig_dt), torch::Tensor(), torch::Tensor() };
    }
};

class WkyKernel2F32Fn : public torch::autograd::Function<WkyKernel2F32Fn> {
public:
    static torch::Tensor forward(torch::autograd::AutogradContext *ctx,
                                 torch::Tensor a, torch::Tensor b,
                                 int64_t fwd_addr, int64_t bwd_addr) {
        auto orig_dev = a.device();
        auto orig_dt = a.scalar_type();
        auto ac = a.to(torch::kCPU).to(torch::kFloat32).contiguous();
        auto bc = b.to(torch::kCPU).to(torch::kFloat32).contiguous();
        auto out = torch::empty_like(ac);
        auto fwd = reinterpret_cast<WkyKernel2FwdFn>(static_cast<uintptr_t>(fwd_addr));
        fwd(ac.data_ptr<float>(), bc.data_ptr<float>(), out.data_ptr<float>(), ac.numel());
        ctx->save_for_backward({ac, bc});
        ctx->saved_data["bwd"] = bwd_addr;
        ctx->saved_data["dev_type"] = static_cast<int64_t>(orig_dev.type());
        ctx->saved_data["dt"] = static_cast<int64_t>(orig_dt);
        return out.to(orig_dev, orig_dt);
    }
    static torch::autograd::variable_list backward(torch::autograd::AutogradContext *ctx,
                                                   torch::autograd::variable_list grad_outputs) {
        auto saved = ctx->get_saved_variables();
        auto ac = saved[0], bc = saved[1];
        auto orig_dev = static_cast<c10::DeviceType>(ctx->saved_data["dev_type"].toInt());
        auto orig_dt = static_cast<c10::ScalarType>(ctx->saved_data["dt"].toInt());
        auto dyc = grad_outputs[0].to(torch::kCPU).to(torch::kFloat32).contiguous();
        auto da = torch::empty_like(ac), db = torch::empty_like(bc);
        auto bwd = reinterpret_cast<WkyKernel2BwdFn>(static_cast<uintptr_t>(ctx->saved_data["bwd"].toInt()));
        bwd(ac.data_ptr<float>(), bc.data_ptr<float>(), dyc.data_ptr<float>(),
            da.data_ptr<float>(), db.data_ptr<float>(), ac.numel());
        return { da.to(torch::Device(orig_dev), orig_dt), db.to(torch::Device(orig_dev), orig_dt),
                 torch::Tensor(), torch::Tensor() };
    }
};

/* Parser for Whisky unified `ein` syntax supporting `(h,d)` axis merges & splits.
 * Canonical format emitted by compiler: "<out_spec>=<rhs1_spec>" or "<out_spec>=<rhs1_spec>*<rhs2_spec>".
 * Each axis group is comma-separated, with `(a,b)` indicating merged axes. */
struct EinTerm {
    struct Axis {
        std::vector<char> subs; /* size 1 normal, >=2 merged `(h,d)` */
    };
    std::vector<Axis> axes;
    std::string flat_eq() const {
        std::string r;
        for (const auto &ax : axes)
            for (char c : ax.subs) r.push_back(c);
        return r;
    }
    bool has_merge() const {
        for (const auto &ax : axes) if (ax.subs.size() > 1) return true;
        return false;
    }
};

EinTerm parse_ein_term(const std::string &spec) {
    EinTerm term;
    size_t i = 0;
    while (i < spec.size()) {
        while (i < spec.size() && (spec[i] == ' ' || spec[i] == ',')) ++i;
        if (i >= spec.size()) break;
        EinTerm::Axis ax;
        if (spec[i] == '(') {
            ++i;
            while (i < spec.size() && spec[i] != ')') {
                while (i < spec.size() && (spec[i] == ' ' || spec[i] == ',')) ++i;
                if (i < spec.size() && spec[i] != ')') ax.subs.push_back(spec[i++]);
            }
            if (i >= spec.size() || spec[i] != ')')
                wky_torch_fatal("unclosed '(' in ein equation: " + spec);
            ++i;
        } else {
            ax.subs.push_back(spec[i++]);
        }
        term.axes.push_back(std::move(ax));
    }
    return term;
}

torch::Tensor unmerge_ein_input(const EinTerm &term, torch::Tensor t,
                                const int64_t *split_dims, int64_t split_count, int64_t &split_pos) {
    if (!term.has_merge()) return t;
    std::vector<int64_t> new_shape;
    if (t.dim() != static_cast<int64_t>(term.axes.size()))
        wky_torch_fatal("ein rank mismatch on input tensor");
    for (size_t ai = 0; ai < term.axes.size(); ++ai) {
        const auto &ax = term.axes[ai];
        if (ax.subs.size() == 1) {
            new_shape.push_back(t.size(static_cast<int64_t>(ai)));
        } else {
            int64_t total = t.size(static_cast<int64_t>(ai));
            int64_t prod = 1;
            int64_t neg_idx = -1;
            size_t base = new_shape.size();
            for (size_t k = 0; k < ax.subs.size(); ++k) {
                int64_t d = (split_dims && split_pos < split_count) ? split_dims[split_pos++] : -1;
                if (d <= 0) {
                    if (neg_idx >= 0) wky_torch_fatal("ein split requires known dims for merged axis");
                    neg_idx = static_cast<int64_t>(base + k);
                    new_shape.push_back(1);
                } else {
                    new_shape.push_back(d);
                    prod *= d;
                }
            }
            if (neg_idx >= 0) {
                if (total % prod != 0) wky_torch_fatal("ein merged axis size not divisible by split dim");
                new_shape[static_cast<size_t>(neg_idx)] = total / prod;
            } else if (prod != total) {
                wky_torch_fatal("ein split product does not match merged axis size");
            }
        }
    }
    return t.reshape(new_shape);
}

torch::Tensor merge_ein_output(const EinTerm &out_term, torch::Tensor t) {
    if (!out_term.has_merge()) return t;
    std::vector<int64_t> out_shape;
    int64_t cur = 0;
    for (const auto &ax : out_term.axes) {
        int64_t prod = 1;
        for (size_t k = 0; k < ax.subs.size(); ++k) {
            prod *= t.size(cur++);
        }
        out_shape.push_back(prod);
    }
    return t.reshape(out_shape);
}

} // namespace

struct WkyTensor {
    std::atomic<int64_t> refs{1};
    torch::Tensor t;
    explicit WkyTensor(torch::Tensor tensor) : t(std::move(tensor)) {}
};

enum WkyModKind {
    WKY_MOD_USER = 0,
    WKY_MOD_LINEAR,
    WKY_MOD_CONV2D,
    WKY_MOD_EMBEDDING,
    WKY_MOD_LAYERNORM,
    WKY_MOD_RMSNORM,
    WKY_MOD_DROPOUT,
    WKY_MOD_RELU,
    WKY_MOD_GELU,
    WKY_MOD_SILU,
    WKY_MOD_TANH,
    WKY_MOD_SIGMOID,
    WKY_MOD_IDENTITY,
    WKY_MOD_EXT
};

struct WkyHookEntry {
    uint64_t id = 0;
    int32_t kind = 0;   /* 0=before, 1=after, 2=grad */
    int32_t arity = 1;  /* for grad: 1=(g_out), 2=(g_in, g_out) */
    int64_t idx = 0;
    void *fn = nullptr;
    void *env = nullptr;
    std::shared_ptr<std::atomic<bool>> active;
};

struct WkyGradHookState {
    std::vector<WkyHookEntry> hooks;
    torch::Tensor g_out;
};

static std::atomic<uint64_t> g_next_hook_id{1};
static std::atomic<int64_t> g_next_grad_state_id{1};
static std::mutex g_grad_state_mu;
static std::unordered_map<int64_t, std::shared_ptr<WkyGradHookState>> g_grad_states;

struct WkyModule {
    std::atomic<int64_t> refs{1};
    WkyModKind kind = WKY_MOD_USER;
    bool training = true;
    int64_t i0 = 0, i1 = 0, i2 = 0, i3 = 0, i4 = 0;
    double d0 = 1e-5;
    WkyForwardFn forward_fn = nullptr;
    std::shared_ptr<WkyExtMod> ext;
    std::vector<std::pair<std::string, WkyTensor *>> params;
    std::vector<std::pair<std::string, WkyTensor *>> buffers;
    std::vector<std::pair<std::string, WkyTensor *>> caches;
    std::vector<std::pair<std::string, WkyModule *>> submodules;
    std::vector<std::string> overridden_names;
    std::vector<WkyHookEntry> hooks;
    std::vector<std::pair<std::string, int64_t>> meta_i64;
    std::vector<std::pair<std::string, double>> meta_f64;
    std::vector<std::pair<std::string, int32_t>> meta_bool;
    std::vector<std::pair<std::string, std::string>> meta_str;

    ~WkyModule() {
        for (auto &kv : params) wky_tensor_free(kv.second);
        for (auto &kv : buffers) wky_tensor_free(kv.second);
        for (auto &kv : caches) wky_tensor_free(kv.second);
        for (auto &kv : submodules) wky_module_free(kv.second);
    }
};

struct WkyHookGroup {
    std::vector<std::pair<WkyModule *, uint64_t>> mod_hooks;
    std::vector<std::shared_ptr<std::atomic<bool>>> tensor_flags;
    std::vector<int64_t> grad_state_ids;
    void release_all() {
        for (auto &f : tensor_flags) f->store(false, std::memory_order_release);
        tensor_flags.clear();
        for (auto &mh : mod_hooks) {
            WkyModule *m = mh.first;
            uint64_t id = mh.second;
            m->hooks.erase(std::remove_if(m->hooks.begin(), m->hooks.end(),
                                          [id](const WkyHookEntry &e) { return e.id == id; }),
                           m->hooks.end());
            wky_module_free(m);
        }
        mod_hooks.clear();
        if (!grad_state_ids.empty()) {
            std::lock_guard<std::mutex> lk(g_grad_state_mu);
            for (int64_t sid : grad_state_ids) g_grad_states.erase(sid);
            grad_state_ids.clear();
        }
    }
    ~WkyHookGroup() { release_all(); }
};

static void collect_module_params(const WkyModule *m, const std::string &prefix,
                                  std::vector<std::pair<std::string, torch::Tensor>> &out) {
    if (!m) return;
    for (const auto &kv : m->params) {
        if (!kv.second) continue;
        std::string nm = prefix.empty() ? kv.first : (prefix + "." + kv.first);
        out.emplace_back(std::move(nm), kv.second->t);
    }
    for (const auto &kv : m->submodules) {
        if (!kv.second) continue;
        std::string pfx = prefix.empty() ? kv.first : (prefix + "." + kv.first);
        collect_module_params(kv.second, pfx, out);
    }
}

static void collect_module_state(const WkyModule *m, const std::string &prefix,
                                 std::vector<std::pair<std::string, torch::Tensor>> &out) {
    if (!m) return;
    for (const auto &kv : m->params) {
        if (!kv.second) continue;
        std::string nm = prefix.empty() ? kv.first : (prefix + "." + kv.first);
        out.emplace_back(std::move(nm), kv.second->t);
    }
    for (const auto &kv : m->buffers) {
        if (!kv.second) continue;
        std::string nm = prefix.empty() ? kv.first : (prefix + "." + kv.first);
        out.emplace_back(std::move(nm), kv.second->t);
    }
    for (const auto &kv : m->submodules) {
        if (!kv.second) continue;
        std::string pfx = prefix.empty() ? kv.first : (prefix + "." + kv.first);
        collect_module_state(kv.second, pfx, out);
    }
}

static bool is_overridden_name(const WkyModule *m, const std::string &name) {
    for (const auto &s : m->overridden_names) if (s == name) return true;
    return false;
}

static void collect_module_base_state(const WkyModule *m, const std::string &prefix,
                                      std::vector<std::pair<std::string, torch::Tensor>> &out) {
    if (!m) return;
    for (const auto &kv : m->params) {
        if (!kv.second || is_overridden_name(m, kv.first)) continue;
        std::string nm = prefix.empty() ? kv.first : (prefix + "." + kv.first);
        out.emplace_back(std::move(nm), kv.second->t);
    }
    for (const auto &kv : m->buffers) {
        if (!kv.second || is_overridden_name(m, kv.first)) continue;
        std::string nm = prefix.empty() ? kv.first : (prefix + "." + kv.first);
        out.emplace_back(std::move(nm), kv.second->t);
    }
    for (const auto &kv : m->submodules) {
        if (!kv.second || is_overridden_name(m, kv.first)) continue;
        std::string pfx = prefix.empty() ? kv.first : (prefix + "." + kv.first);
        collect_module_base_state(kv.second, pfx, out);
    }
}

static torch::Tensor run_grad1_hooks_on_tensor(const std::vector<WkyHookEntry> &hooks,
                                               torch::Tensor g_out) {
    torch::Tensor cur = std::move(g_out);
    for (const auto &h : hooks) {
        if (h.kind != 2 || h.arity != 1 || !h.fn) continue;
        if (h.active && !h.active->load(std::memory_order_acquire)) continue;
        WkyTensor *gt = new WkyTensor(cur);
        WkyTensor *rep = reinterpret_cast<WkyHookGrad1Fn>(h.fn)(h.env, h.idx, gt);
        if (rep) {
            cur = rep->t;
            wky_tensor_free(rep);
        }
        wky_tensor_free(gt);
    }
    return cur;
}

class WkyGradOutHookFn : public torch::autograd::Function<WkyGradOutHookFn> {
public:
    static torch::Tensor forward(torch::autograd::AutogradContext *ctx,
                                 torch::Tensor out, int64_t state_id, int64_t has_in) {
        ctx->saved_data["sid"] = state_id;
        ctx->saved_data["has_in"] = has_in;
        return out;
    }
    static torch::autograd::variable_list backward(torch::autograd::AutogradContext *ctx,
                                                   torch::autograd::variable_list grad_outputs) {
        int64_t sid = ctx->saved_data["sid"].toInt();
        bool has_in = ctx->saved_data["has_in"].toInt() != 0;
        std::shared_ptr<WkyGradHookState> st;
        {
            std::lock_guard<std::mutex> lk(g_grad_state_mu);
            auto it = g_grad_states.find(sid);
            if (it != g_grad_states.end()) {
                st = it->second;
                if (!has_in) g_grad_states.erase(it);
            }
        }
        torch::Tensor g = grad_outputs[0];
        if (st) {
            g = run_grad1_hooks_on_tensor(st->hooks, g);
            if (has_in) st->g_out = g.detach();
        }
        return { g, torch::Tensor(), torch::Tensor() };
    }
};

class WkyGradInHookFn : public torch::autograd::Function<WkyGradInHookFn> {
public:
    static torch::Tensor forward(torch::autograd::AutogradContext *ctx,
                                 torch::Tensor x, int64_t state_id) {
        ctx->saved_data["sid"] = state_id;
        return x;
    }
    static torch::autograd::variable_list backward(torch::autograd::AutogradContext *ctx,
                                                   torch::autograd::variable_list grad_outputs) {
        int64_t sid = ctx->saved_data["sid"].toInt();
        std::shared_ptr<WkyGradHookState> st;
        {
            std::lock_guard<std::mutex> lk(g_grad_state_mu);
            auto it = g_grad_states.find(sid);
            if (it != g_grad_states.end()) {
                st = it->second;
                g_grad_states.erase(it);
            }
        }
        torch::Tensor g_in = grad_outputs[0];
        if (st && st->g_out.defined()) {
            for (const auto &h : st->hooks) {
                if (h.kind != 2 || h.arity != 2 || !h.fn) continue;
                if (h.active && !h.active->load(std::memory_order_acquire)) continue;
                WkyTensor *it_w = new WkyTensor(g_in);
                WkyTensor *ot_w = new WkyTensor(st->g_out);
                WkyTensor *rep = reinterpret_cast<WkyHookGrad2Fn>(h.fn)(h.env, h.idx, it_w, ot_w);
                if (rep) {
                    g_in = rep->t;
                    wky_tensor_free(rep);
                }
                wky_tensor_free(it_w);
                wky_tensor_free(ot_w);
            }
        }
        return { g_in, torch::Tensor() };
    }
};

struct WkyOptim {
    std::atomic<int64_t> refs{1};
    std::vector<torch::Tensor> param_vec;
    std::unique_ptr<torch::optim::Optimizer> opt;
};

struct WkyDataLoader {
    std::atomic<int64_t> refs{1};
    torch::Tensor x_all;
    torch::Tensor y_all;
    int64_t batch_size = 1;
    bool shuffle = false;
    int64_t pos = 0;
    torch::Tensor order;
};

static WkyTensor *wrap_t(torch::Tensor t) {
    return new WkyTensor(std::move(t));
}

extern "C" {

void wky_torch_set_default(int32_t device, int32_t dtype) {
    if (device >= 0) g_default_device = device;
    if (dtype >= 0)  g_default_dtype = dtype;
}
int32_t wky_torch_get_default_device(void) { return g_default_device; }
int32_t wky_torch_get_default_dtype(void)  { return g_default_dtype; }
int32_t wky_torch_device_available(int32_t device) {
    if (device == WKY_DEV_CPU) return 1;
    if (device == WKY_DEV_CUDA) return torch::cuda::is_available() ? 1 : 0;
    if (device == WKY_DEV_MPS) return torch::mps::is_available() ? 1 : 0;
    return 0;
}
void wky_torch_manual_seed(int64_t seed) { torch::manual_seed(static_cast<uint64_t>(seed)); }
void wky_torch_empty_cache(void) {}
int32_t wky_torch_is_grad_enabled(void) { return torch::GradMode::is_enabled() ? 1 : 0; }
int32_t wky_torch_set_grad_enabled(int32_t enabled) {
    int32_t prev = torch::GradMode::is_enabled() ? 1 : 0;
    torch::GradMode::set_enabled(enabled != 0);
    return prev;
}

WkyTensor *wky_tensor_retain(WkyTensor *t) {
    if (t) t->refs.fetch_add(1, std::memory_order_relaxed);
    return t;
}
void wky_tensor_free(WkyTensor *t) {
    if (!t) return;
    if (t->refs.fetch_sub(1, std::memory_order_acq_rel) == 1) delete t;
}

static std::vector<int64_t> dims_vec(const int64_t *dims, int64_t ndim) {
    return (ndim > 0 && dims) ? std::vector<int64_t>(dims, dims + ndim) : std::vector<int64_t>{};
}

WkyTensor *wky_tensor_zeros(const int64_t *dims, int64_t ndim, int32_t dev, int32_t dt) {
    return wrap_t(torch::zeros(dims_vec(dims, ndim), make_opts(dev, dt)));
}
WkyTensor *wky_tensor_ones(const int64_t *dims, int64_t ndim, int32_t dev, int32_t dt) {
    return wrap_t(torch::ones(dims_vec(dims, ndim), make_opts(dev, dt)));
}
WkyTensor *wky_tensor_randn(const int64_t *dims, int64_t ndim, int32_t dev, int32_t dt) {
    return wrap_t(torch::randn(dims_vec(dims, ndim), make_opts(dev, dt)));
}
WkyTensor *wky_tensor_rand(const int64_t *dims, int64_t ndim, int32_t dev, int32_t dt) {
    return wrap_t(torch::rand(dims_vec(dims, ndim), make_opts(dev, dt)));
}
WkyTensor *wky_tensor_full(const int64_t *dims, int64_t ndim, double v, int32_t dev, int32_t dt) {
    return wrap_t(torch::full(dims_vec(dims, ndim), v, make_opts(dev, dt)));
}
WkyTensor *wky_tensor_empty(const int64_t *dims, int64_t ndim, int32_t dev, int32_t dt) {
    return wrap_t(torch::empty(dims_vec(dims, ndim), make_opts(dev, dt)));
}
WkyTensor *wky_tensor_eye(int64_t n, int32_t dev, int32_t dt) {
    return wrap_t(torch::eye(n, make_opts(dev, dt)));
}
WkyTensor *wky_tensor_arange(double start, double end, double step, int32_t dev, int32_t dt) {
    return wrap_t(torch::arange(start, end, step, make_opts(dev, dt)));
}
WkyTensor *wky_tensor_linspace(double start, double end, int64_t steps, int32_t dev, int32_t dt) {
    return wrap_t(torch::linspace(start, end, steps, make_opts(dev, dt)));
}
WkyTensor *wky_tensor_from_f32(const float *data, const int64_t *dims, int64_t ndim, int32_t dev, int32_t dt) {
    auto cpu = torch::from_blob(const_cast<float *>(data), dims_vec(dims, ndim),
                                torch::TensorOptions().dtype(torch::kFloat32).device(torch::kCPU)).clone();
    return wrap_t(cpu.to(make_opts(dev, dt)));
}
WkyTensor *wky_tensor_from_f64(const double *data, const int64_t *dims, int64_t ndim, int32_t dev, int32_t dt) {
    auto cpu = torch::from_blob(const_cast<double *>(data), dims_vec(dims, ndim),
                                torch::TensorOptions().dtype(torch::kFloat64).device(torch::kCPU)).clone();
    return wrap_t(cpu.to(make_opts(dev, dt)));
}
WkyTensor *wky_tensor_from_i64(const int64_t *data, const int64_t *dims, int64_t ndim, int32_t dev, int32_t dt) {
    int32_t target_dt = (dt < 0) ? WKY_DTYPE_I64 : dt;
    auto cpu = torch::from_blob(const_cast<int64_t *>(data), dims_vec(dims, ndim),
                                torch::TensorOptions().dtype(torch::kInt64).device(torch::kCPU)).clone();
    return wrap_t(cpu.to(make_opts(dev, target_dt)));
}
WkyTensor *wky_tensor_zeros_like(WkyTensor *t) { return wrap_t(torch::zeros_like(t->t)); }
WkyTensor *wky_tensor_ones_like(WkyTensor *t)  { return wrap_t(torch::ones_like(t->t)); }
WkyTensor *wky_tensor_randn_like(WkyTensor *t) { return wrap_t(torch::randn_like(t->t)); }

int64_t wky_tensor_ndim(const WkyTensor *t) { return t ? t->t.dim() : 0; }
int64_t wky_tensor_shape_dim(const WkyTensor *t, int64_t dim) {
    if (!t) return 0;
    int64_t nd = t->t.dim();
    if (dim < 0) dim += nd;
    if (dim < 0 || dim >= nd) wky_torch_fatal("shape dim out of range");
    return t->t.size(dim);
}
int64_t wky_tensor_numel(const WkyTensor *t) { return t ? t->t.numel() : 0; }
int32_t wky_tensor_device(const WkyTensor *t) { return t ? from_torch_device(t->t.device()) : WKY_DEV_CPU; }
int32_t wky_tensor_dtype(const WkyTensor *t)  { return t ? from_torch_dtype(t->t.scalar_type()) : WKY_DTYPE_F32; }
int32_t wky_tensor_requires_grad(const WkyTensor *t) { return (t && t->t.requires_grad()) ? 1 : 0; }
WkyTensor *wky_tensor_set_requires_grad(WkyTensor *t, int32_t req) {
    t->t.set_requires_grad(req != 0);
    return wky_tensor_retain(t);
}
WkyTensor *wky_tensor_to(WkyTensor *t, int32_t dev, int32_t dt) {
    auto opts = make_opts(dev < 0 ? from_torch_device(t->t.device()) : dev,
                          dt < 0 ? from_torch_dtype(t->t.scalar_type()) : dt);
    return wrap_t(t->t.to(opts));
}
WkyTensor *wky_tensor_clone(WkyTensor *t)      { return wrap_t(t->t.clone()); }
WkyTensor *wky_tensor_detach(WkyTensor *t)     { return wrap_t(t->t.detach()); }
WkyTensor *wky_tensor_contiguous(WkyTensor *t) { return wrap_t(t->t.contiguous()); }
double wky_tensor_item_f64(const WkyTensor *t) { return t->t.to(torch::kCPU).to(torch::kFloat64).item<double>(); }
int64_t wky_tensor_item_i64(const WkyTensor *t) { return t->t.to(torch::kCPU).to(torch::kInt64).item<int64_t>(); }
int32_t wky_tensor_copy_f32(const WkyTensor *t, float *out, int64_t max_elems) {
    auto c = t->t.detach().to(torch::kCPU).to(torch::kFloat32).contiguous();
    int64_t n = c.numel();
    if (n > max_elems) return 0;
    if (n > 0) std::memcpy(out, c.data_ptr<float>(), static_cast<size_t>(n) * sizeof(float));
    return 1;
}
int32_t wky_tensor_copy_f64(const WkyTensor *t, double *out, int64_t max_elems) {
    auto c = t->t.detach().to(torch::kCPU).to(torch::kFloat64).contiguous();
    int64_t n = c.numel();
    if (n > max_elems) return 0;
    if (n > 0) std::memcpy(out, c.data_ptr<double>(), static_cast<size_t>(n) * sizeof(double));
    return 1;
}
int32_t wky_tensor_allclose(const WkyTensor *a, const WkyTensor *b, double rtol, double atol) {
    return torch::allclose(a->t.to(torch::kCPU).to(torch::kFloat64),
                           b->t.to(torch::kCPU).to(torch::kFloat64), rtol, atol) ? 1 : 0;
}
void wky_tensor_print(const WkyTensor *t) {
    if (!t) { std::puts("<null tensor>"); return; }
    std::ostringstream oss;
    oss << t->t;
    std::puts(oss.str().c_str());
}
void wky_tensor_check_shape(const WkyTensor *t, const int64_t *dims, int64_t ndim, const char *ctx) {
    if (!t || t->t.dim() != ndim)
        wky_torch_fatal(std::string("tensor rank mismatch in ") + (ctx ? ctx : "shape check"));
    for (int64_t i = 0; i < ndim; ++i) {
        if (dims[i] >= 0 && t->t.size(i) != dims[i]) {
            wky_torch_fatal(std::string("tensor shape mismatch in ") + (ctx ? ctx : "shape check") +
                            " at axis " + std::to_string(i) + ": expected " + std::to_string(dims[i]) +
                            ", got " + std::to_string(t->t.size(i)));
        }
    }
}

void wky_tensor_check_shared_dim(const WkyTensor *first, int64_t first_axis,
                                 const WkyTensor *other, int64_t other_axis,
                                 const char *symbol, const char *site) {
    int64_t expected = first->t.size(first_axis);
    int64_t actual = other->t.size(other_axis);
    if (expected != actual)
        wky_torch_fatal(std::string(site) + ": tensor shape mismatch for dimension '" + symbol +
                        "': expected " + std::to_string(expected) + ", got " + std::to_string(actual));
}

/* Arithmetic & `@` matmul */
WkyTensor *wky_tensor_add(WkyTensor *a, WkyTensor *b)    { return wrap_t(torch::add(a->t, b->t)); }
WkyTensor *wky_tensor_sub(WkyTensor *a, WkyTensor *b)    { return wrap_t(torch::sub(a->t, b->t)); }
WkyTensor *wky_tensor_mul(WkyTensor *a, WkyTensor *b)    { return wrap_t(torch::mul(a->t, b->t)); }
WkyTensor *wky_tensor_div(WkyTensor *a, WkyTensor *b)    { return wrap_t(torch::div(a->t, b->t)); }
WkyTensor *wky_tensor_matmul(WkyTensor *a, WkyTensor *b) { return wrap_t(torch::matmul(a->t, b->t)); }
WkyTensor *wky_tensor_matmul_at(WkyTensor *a, WkyTensor *b, const char *site) {
    return torch_at(site, [&] { return wky_tensor_matmul(a, b); });
}
WkyTensor *wky_tensor_add_scalar(WkyTensor *a, double s) { return wrap_t(a->t + s); }
WkyTensor *wky_tensor_sub_scalar(WkyTensor *a, double s) { return wrap_t(a->t - s); }
WkyTensor *wky_tensor_rsub_scalar(double s, WkyTensor *a){ return wrap_t(s - a->t); }
WkyTensor *wky_tensor_mul_scalar(WkyTensor *a, double s) { return wrap_t(a->t * s); }
WkyTensor *wky_tensor_div_scalar(WkyTensor *a, double s) { return wrap_t(a->t / s); }
WkyTensor *wky_tensor_rdiv_scalar(double s, WkyTensor *a){ return wrap_t(s / a->t); }
WkyTensor *wky_tensor_pow_scalar(WkyTensor *a, double s) { return wrap_t(torch::pow(a->t, s)); }
WkyTensor *wky_tensor_neg(WkyTensor *a)                  { return wrap_t(torch::neg(a->t)); }
WkyTensor *wky_tensor_sqrt(WkyTensor *a)                 { return wrap_t(torch::sqrt(a->t)); }
WkyTensor *wky_tensor_exp(WkyTensor *a)                  { return wrap_t(torch::exp(a->t)); }
WkyTensor *wky_tensor_log(WkyTensor *a)                  { return wrap_t(torch::log(a->t)); }
WkyTensor *wky_tensor_abs(WkyTensor *a)                  { return wrap_t(torch::abs(a->t)); }
WkyTensor *wky_tensor_sin(WkyTensor *a)                  { return wrap_t(torch::sin(a->t)); }
WkyTensor *wky_tensor_cos(WkyTensor *a)                  { return wrap_t(torch::cos(a->t)); }
WkyTensor *wky_tensor_tanh(WkyTensor *a)                 { return wrap_t(torch::tanh(a->t)); }
WkyTensor *wky_tensor_clamp(WkyTensor *a, double lo, double hi) { return wrap_t(torch::clamp(a->t, lo, hi)); }
WkyTensor *wky_tensor_eq(WkyTensor *a, WkyTensor *b)     { return wrap_t(torch::eq(a->t, b->t)); }
WkyTensor *wky_tensor_ne(WkyTensor *a, WkyTensor *b)     { return wrap_t(torch::ne(a->t, b->t)); }
WkyTensor *wky_tensor_lt(WkyTensor *a, WkyTensor *b)     { return wrap_t(torch::lt(a->t, b->t)); }
WkyTensor *wky_tensor_le(WkyTensor *a, WkyTensor *b)     { return wrap_t(torch::le(a->t, b->t)); }
WkyTensor *wky_tensor_gt(WkyTensor *a, WkyTensor *b)     { return wrap_t(torch::gt(a->t, b->t)); }
WkyTensor *wky_tensor_ge(WkyTensor *a, WkyTensor *b)     { return wrap_t(torch::ge(a->t, b->t)); }

/* Reductions */
WkyTensor *wky_tensor_sum(WkyTensor *a)  { return wrap_t(a->t.sum()); }
WkyTensor *wky_tensor_sum_dim(WkyTensor *a, int64_t dim, int32_t kd) { return wrap_t(a->t.sum(dim, kd != 0)); }
WkyTensor *wky_tensor_sum_dims(WkyTensor *a, const int64_t *dims, int64_t ndim, int32_t kd) {
    return wrap_t(a->t.sum(dims_vec(dims, ndim), kd != 0));
}
WkyTensor *wky_tensor_mean(WkyTensor *a) { return wrap_t(a->t.mean()); }
WkyTensor *wky_tensor_mean_dim(WkyTensor *a, int64_t dim, int32_t kd) { return wrap_t(a->t.mean(dim, kd != 0)); }
WkyTensor *wky_tensor_mean_dims(WkyTensor *a, const int64_t *dims, int64_t ndim, int32_t kd) {
    return wrap_t(a->t.mean(dims_vec(dims, ndim), kd != 0));
}
WkyTensor *wky_tensor_max(WkyTensor *a)  { return wrap_t(a->t.max()); }
WkyTensor *wky_tensor_max_dim(WkyTensor *a, int64_t dim, int32_t kd) { return wrap_t(std::get<0>(a->t.max(dim, kd != 0))); }
WkyTensor *wky_tensor_min(WkyTensor *a)  { return wrap_t(a->t.min()); }
WkyTensor *wky_tensor_min_dim(WkyTensor *a, int64_t dim, int32_t kd) { return wrap_t(std::get<0>(a->t.min(dim, kd != 0))); }
WkyTensor *wky_tensor_argmax(WkyTensor *a, int64_t dim) { return wrap_t(a->t.argmax(dim)); }
WkyTensor *wky_tensor_argmin(WkyTensor *a, int64_t dim) { return wrap_t(a->t.argmin(dim)); }

/* Shape & indexing */
WkyTensor *wky_tensor_reshape(WkyTensor *a, const int64_t *dims, int64_t ndim) {
    return wrap_t(a->t.reshape(dims_vec(dims, ndim)));
}
WkyTensor *wky_tensor_permute(WkyTensor *a, const int64_t *dims, int64_t ndim) {
    return wrap_t(a->t.permute(dims_vec(dims, ndim)));
}
WkyTensor *wky_tensor_transpose(WkyTensor *a, int64_t d0, int64_t d1) { return wrap_t(a->t.transpose(d0, d1)); }
WkyTensor *wky_tensor_squeeze(WkyTensor *a, int64_t dim)   { return wrap_t(dim < 0 ? a->t.squeeze() : a->t.squeeze(dim)); }
WkyTensor *wky_tensor_unsqueeze(WkyTensor *a, int64_t dim) { return wrap_t(a->t.unsqueeze(dim)); }
WkyTensor *wky_tensor_flatten(WkyTensor *a, int64_t s, int64_t e) { return wrap_t(torch::flatten(a->t, s, e)); }
WkyTensor *wky_tensor_cat(WkyTensor *const *ts, int64_t count, int64_t dim) {
    std::vector<torch::Tensor> v;
    v.reserve(static_cast<size_t>(count));
    for (int64_t i = 0; i < count; ++i) v.push_back(ts[i]->t);
    return wrap_t(torch::cat(v, dim));
}
WkyTensor *wky_tensor_stack(WkyTensor *const *ts, int64_t count, int64_t dim) {
    std::vector<torch::Tensor> v;
    v.reserve(static_cast<size_t>(count));
    for (int64_t i = 0; i < count; ++i) v.push_back(ts[i]->t);
    return wrap_t(torch::stack(v, dim));
}
WkyTensor *wky_tensor_index_int(WkyTensor *a, int64_t idx) { return wrap_t(a->t.select(0, idx)); }
WkyTensor *wky_tensor_index_int_at(WkyTensor *a, int64_t idx, const char *site) {
    return torch_at(site, [&] { return wky_tensor_index_int(a, idx); });
}
WkyTensor *wky_tensor_index_select(WkyTensor *a, int64_t dim, WkyTensor *idx) {
    return wrap_t(torch::index_select(a->t, dim, idx->t.to(torch::kInt64)));
}
WkyTensor *wky_tensor_tril(WkyTensor *a, int64_t diagonal) { return wrap_t(torch::tril(a->t, diagonal)); }
WkyTensor *wky_tensor_triu(WkyTensor *a, int64_t diagonal) { return wrap_t(torch::triu(a->t, diagonal)); }
WkyTensor *wky_tensor_std(WkyTensor *a) { return wrap_t(torch::std(a->t)); }
WkyTensor *wky_tensor_std_dim(WkyTensor *a, int64_t dim, int32_t kd) {
    return wrap_t(torch::std(a->t, {dim}, true, kd != 0));
}

/* Unified `ein` engine */
WkyTensor *wky_tensor_ein1(const char *equation, WkyTensor *a,
                           const int64_t *split_dims, int64_t split_count) {
    std::string eq(equation ? equation : "");
    auto pos = eq.find('=');
    if (pos == std::string::npos) wky_torch_fatal("invalid ein equation: " + eq);
    EinTerm lhs = parse_ein_term(eq.substr(0, pos));
    EinTerm rhs = parse_ein_term(eq.substr(pos + 1));
    int64_t sp = 0;
    auto ta = unmerge_ein_input(rhs, a->t, split_dims, split_count, sp);
    std::string feq = rhs.flat_eq() + "->" + lhs.flat_eq();
    auto res = torch::einsum(feq, {ta});
    return wrap_t(merge_ein_output(lhs, res));
}

WkyTensor *wky_tensor_ein2(const char *equation, WkyTensor *a, WkyTensor *b,
                           const int64_t *split_dims, int64_t split_count) {
    std::string eq(equation ? equation : "");
    auto pos = eq.find('=');
    auto mul = eq.find('*', pos == std::string::npos ? 0 : pos + 1);
    if (pos == std::string::npos || mul == std::string::npos)
        wky_torch_fatal("invalid binary ein equation: " + eq);
    EinTerm lhs = parse_ein_term(eq.substr(0, pos));
    EinTerm r1 = parse_ein_term(eq.substr(pos + 1, mul - (pos + 1)));
    EinTerm r2 = parse_ein_term(eq.substr(mul + 1));
    int64_t sp = 0;
    auto ta = unmerge_ein_input(r1, a->t, split_dims, split_count, sp);
    auto tb = unmerge_ein_input(r2, b->t, split_dims, split_count, sp);
    std::string feq = r1.flat_eq() + "," + r2.flat_eq() + "->" + lhs.flat_eq();
    auto res = torch::einsum(feq, {ta, tb});
    return wrap_t(merge_ein_output(lhs, res));
}

/* Autograd */
void wky_tensor_backward(WkyTensor *loss) {
    if (!loss) return;
    if (loss->t.numel() == 1 && loss->t.dim() == 0) loss->t.backward();
    else loss->t.sum().backward();
}
WkyTensor *wky_tensor_grad(const WkyTensor *t) {
    if (!t || !t->t.grad().defined()) return nullptr;
    return wrap_t(t->t.grad());
}
void wky_tensor_zero_grad(WkyTensor *t) {
    if (t && t->t.grad().defined()) t->t.mutable_grad().zero_();
}

/* torch.nn.functional */
WkyTensor *wky_f_relu(WkyTensor *x) { return wrap_t(torch::relu(x->t)); }
WkyTensor *wky_f_gelu(WkyTensor *x) { return wrap_t(torch::gelu(x->t)); }
WkyTensor *wky_f_silu(WkyTensor *x) { return wrap_t(torch::silu(x->t)); }
WkyTensor *wky_f_leaky_relu(WkyTensor *x, double ns) { return wrap_t(torch::leaky_relu(x->t, ns)); }
WkyTensor *wky_f_sigmoid(WkyTensor *x)  { return wrap_t(torch::sigmoid(x->t)); }
WkyTensor *wky_f_softplus(WkyTensor *x) { return wrap_t(torch::softplus(x->t)); }
WkyTensor *wky_f_tanh(WkyTensor *x)     { return wrap_t(torch::tanh(x->t)); }
WkyTensor *wky_f_softmax(WkyTensor *x, int64_t dim) { return wrap_t(torch::softmax(x->t, dim)); }
WkyTensor *wky_f_log_softmax(WkyTensor *x, int64_t dim) { return wrap_t(torch::log_softmax(x->t, dim)); }
WkyTensor *wky_f_cross_entropy(WkyTensor *logits, WkyTensor *targets) {
    return wrap_t(torch::cross_entropy_loss(logits->t, targets->t.to(torch::kInt64)));
}
WkyTensor *wky_f_mse_loss(WkyTensor *pred, WkyTensor *target) {
    return wrap_t(torch::mse_loss(pred->t, target->t));
}
WkyTensor *wky_f_l1_loss(WkyTensor *pred, WkyTensor *target) {
    return wrap_t(torch::l1_loss(pred->t, target->t));
}
WkyTensor *wky_f_bce_with_logits(WkyTensor *logits, WkyTensor *target) {
    return wrap_t(torch::binary_cross_entropy_with_logits(logits->t, target->t));
}
WkyTensor *wky_f_dropout(WkyTensor *x, double p, int32_t training) {
    return wrap_t(torch::dropout(x->t, p, training != 0));
}
WkyTensor *wky_f_linear(WkyTensor *x, WkyTensor *w, WkyTensor *b) {
    return wrap_t(torch::linear(x->t, w->t, b ? c10::optional<torch::Tensor>(b->t) : c10::nullopt));
}
WkyTensor *wky_f_layer_norm(WkyTensor *x, const int64_t *ns, int64_t nd,
                            WkyTensor *w, WkyTensor *b, double eps) {
    return wrap_t(torch::layer_norm(x->t, dims_vec(ns, nd),
                                    w ? c10::optional<torch::Tensor>(w->t) : c10::nullopt,
                                    b ? c10::optional<torch::Tensor>(b->t) : c10::nullopt, eps));
}
WkyTensor *wky_f_embedding(WkyTensor *idx, WkyTensor *w) {
    return wrap_t(torch::embedding(w->t, idx->t.to(torch::kInt64)));
}
WkyTensor *wky_f_conv2d(WkyTensor *x, WkyTensor *w, WkyTensor *b, int64_t stride, int64_t pad) {
    return wrap_t(torch::conv2d(x->t, w->t,
                                b ? c10::optional<torch::Tensor>(b->t) : c10::nullopt,
                                {stride, stride}, {pad, pad}));
}
WkyTensor *wky_f_max_pool2d(WkyTensor *x, int64_t k, int64_t s, int64_t p) {
    return wrap_t(torch::max_pool2d(x->t, {k, k}, {s, s}, {p, p}));
}
WkyTensor *wky_f_sdpa(WkyTensor *q, WkyTensor *k, WkyTensor *v, int32_t is_causal) {
    return wrap_t(at::scaled_dot_product_attention(q->t, k->t, v->t, c10::nullopt, 0.0, is_causal != 0));
}

/* Custom fused @kernel dispatch */
WkyTensor *wky_tensor_apply_kernel1_f32(WkyTensor *x, WkyKernel1FwdFn fwd, WkyKernel1BwdFn bwd, const char *) {
    if (!x || !fwd || !bwd) wky_torch_fatal("null argument to apply_kernel1_f32");
    return wrap_t(WkyKernel1F32Fn::apply(x->t,
                                         static_cast<int64_t>(reinterpret_cast<uintptr_t>(fwd)),
                                         static_cast<int64_t>(reinterpret_cast<uintptr_t>(bwd))));
}
WkyTensor *wky_tensor_apply_kernel1_f64(WkyTensor *x, WkyKernel1FwdF64Fn fwd, WkyKernel1BwdF64Fn bwd, const char *) {
    if (!x || !fwd || !bwd) wky_torch_fatal("null argument to apply_kernel1_f64");
    return wrap_t(WkyKernel1F64Fn::apply(x->t,
                                         static_cast<int64_t>(reinterpret_cast<uintptr_t>(fwd)),
                                         static_cast<int64_t>(reinterpret_cast<uintptr_t>(bwd))));
}
WkyTensor *wky_tensor_apply_kernel2_f32(WkyTensor *a, WkyTensor *b, WkyKernel2FwdFn fwd, WkyKernel2BwdFn bwd, const char *) {
    if (!a || !b || !fwd || !bwd) wky_torch_fatal("null argument to apply_kernel2_f32");
    return wrap_t(WkyKernel2F32Fn::apply(a->t, b->t,
                                         static_cast<int64_t>(reinterpret_cast<uintptr_t>(fwd)),
                                         static_cast<int64_t>(reinterpret_cast<uintptr_t>(bwd))));
}

/* Modules */
WkyModule *wky_module_new(void) { return new WkyModule(); }
WkyModule *wky_module_retain(WkyModule *m) {
    if (m) m->refs.fetch_add(1, std::memory_order_relaxed);
    return m;
}
void wky_module_free(WkyModule *m) {
    if (!m) return;
    if (m->refs.fetch_sub(1, std::memory_order_acq_rel) == 1) delete m;
}
static WkyTensor *make_detached_buffer_copy(WkyTensor *t) {
    torch::NoGradGuard ng;
    auto nt = t->t.detach().clone();
    nt.set_requires_grad(false);
    return wrap_t(std::move(nt));
}
void wky_module_register_param(WkyModule *m, const char *name, WkyTensor *p) {
    if (!m || !p) return;
    if (p->t.is_floating_point() || p->t.is_complex()) p->t.set_requires_grad(true);
    std::string nm = name ? name : "p";
    for (auto &kv : m->params) {
        if (kv.first == nm) {
            wky_tensor_free(kv.second);
            kv.second = wky_tensor_retain(p);
            return;
        }
    }
    m->params.emplace_back(std::move(nm), wky_tensor_retain(p));
}
void wky_module_register_buffer(WkyModule *m, const char *name, WkyTensor *t) {
    if (!m || !t) return;
    std::string nm = name ? name : "b";
    WkyTensor *copy = make_detached_buffer_copy(t);
    for (auto &kv : m->buffers) {
        if (kv.first == nm) {
            wky_tensor_free(kv.second);
            kv.second = copy;
            return;
        }
    }
    m->buffers.emplace_back(std::move(nm), copy);
}
void wky_module_register_cache(WkyModule *m, const char *name, WkyTensor *t) {
    if (!m || !t) return;
    std::string nm = name ? name : "c";
    WkyTensor *copy = make_detached_buffer_copy(t);
    for (auto &kv : m->caches) {
        if (kv.first == nm) {
            wky_tensor_free(kv.second);
            kv.second = copy;
            return;
        }
    }
    m->caches.emplace_back(std::move(nm), copy);
}
void wky_module_register_submodule(WkyModule *m, const char *name, WkyModule *sub) {
    if (!m || !sub) return;
    std::string nm = name ? name : "sub";
    for (auto &kv : m->submodules) {
        if (kv.first == nm) {
            wky_module_free(kv.second);
            kv.second = wky_module_retain(sub);
            return;
        }
    }
    m->submodules.emplace_back(std::move(nm), wky_module_retain(sub));
}
void wky_module_register_submodule_idx(WkyModule *m, int64_t idx, WkyModule *sub) {
    std::string nm = std::to_string(idx);
    wky_module_register_submodule(m, nm.c_str(), sub);
}
void wky_module_train(WkyModule *m) { wky_module_set_training(m, 1); }
void wky_module_eval(WkyModule *m)  { wky_module_set_training(m, 0); }
int32_t wky_module_is_training(const WkyModule *m) { return (m && m->training) ? 1 : 0; }
void wky_module_set_training(WkyModule *m, int32_t tr) {
    if (!m) return;
    m->training = (tr != 0);
    for (auto &kv : m->submodules) wky_module_set_training(kv.second, tr);
}
void wky_module_to(WkyModule *m, int32_t dev, int32_t dt) {
    if (!m) return;
    if (m->ext) {
        if (m->ext->on_to_raw(m, dev, dt)) return;
        if (dev >= 0 || dt >= 0) {
            const torch::Tensor *ref = !m->params.empty() ? &m->params[0].second->t
                                     : (!m->buffers.empty() ? &m->buffers[0].second->t : nullptr);
            auto cur_dev = dev >= 0 ? to_torch_device(dev) : (ref ? ref->device() : torch::Device(torch::kCPU));
            auto cur_dt  = dt  >= 0 ? to_torch_dtype(dt)   : (ref ? ref->scalar_type() : torch::kFloat32);
            m->ext->on_to(m, cur_dev, cur_dt);
        }
        return;
    }
    torch::NoGradGuard ng;
    auto convert_t = [&](const torch::Tensor &t) {
        auto target_dev = (dev < 0) ? t.device() : to_torch_device(dev);
        auto target_dt  = (dt < 0)  ? t.scalar_type() : to_torch_dtype(dt);
        return t.detach().to(torch::TensorOptions().device(target_dev).dtype(target_dt));
    };
    for (auto &kv : m->params) {
        bool rg = kv.second->t.requires_grad();
        auto nt = convert_t(kv.second->t);
        nt.set_requires_grad(rg);
        kv.second->t = std::move(nt);
    }
    for (auto &kv : m->buffers) {
        auto nt = convert_t(kv.second->t);
        nt.set_requires_grad(false);
        wky_tensor_free(kv.second);
        kv.second = wrap_t(std::move(nt));
    }
    for (auto &kv : m->caches) {
        auto nt = convert_t(kv.second->t);
        nt.set_requires_grad(false);
        wky_tensor_free(kv.second);
        kv.second = wrap_t(std::move(nt));
    }
    for (auto &kv : m->submodules) wky_module_to(kv.second, dev, dt);
}
void wky_module_zero_grad(WkyModule *m) {
    if (!m) return;
    for (auto &kv : m->params) wky_tensor_zero_grad(kv.second);
    for (auto &kv : m->submodules) wky_module_zero_grad(kv.second);
}
WkyTensor *wky_module_get_param(WkyModule *m, const char *name) {
    if (!m || !name) return nullptr;
    for (auto &kv : m->params) if (kv.first == name) return wky_tensor_retain(kv.second);
    return nullptr;
}
WkyTensor *wky_module_get_buffer(WkyModule *m, const char *name) {
    if (!m || !name) return nullptr;
    for (auto &kv : m->buffers) if (kv.first == name) return wky_tensor_retain(kv.second);
    return nullptr;
}
WkyTensor *wky_module_get_cache(WkyModule *m, const char *name) {
    if (!m || !name) return nullptr;
    for (auto &kv : m->caches) if (kv.first == name) return wky_tensor_retain(kv.second);
    return nullptr;
}
void wky_module_set_buffer(WkyModule *m, const char *name, WkyTensor *t) {
    if (!m || !name || !t) return;
    torch::NoGradGuard ng;
    for (auto &kv : m->buffers) {
        if (kv.first == name) {
            auto nt = t->t.detach().clone();
            nt.set_requires_grad(false);
            wky_tensor_free(kv.second);
            kv.second = wrap_t(std::move(nt));
            return;
        }
    }
    wky_module_register_buffer(m, name, t);
}
void wky_module_set_cache(WkyModule *m, const char *name, WkyTensor *t) {
    if (!m || !name || !t) return;
    torch::NoGradGuard ng;
    for (auto &kv : m->caches) {
        if (kv.first == name) {
            auto nt = t->t.detach().clone();
            nt.set_requires_grad(false);
            wky_tensor_free(kv.second);
            kv.second = wrap_t(std::move(nt));
            return;
        }
    }
    wky_module_register_cache(m, name, t);
}
WkyModule *wky_module_get_submodule(WkyModule *m, const char *name) {
    if (!m || !name) return nullptr;
    for (auto &kv : m->submodules) if (kv.first == name) return wky_module_retain(kv.second);
    return nullptr;
}
void wky_module_set_meta_i64(WkyModule *m, const char *name, int64_t val) {
    if (!m || !name) return;
    for (auto &kv : m->meta_i64) if (kv.first == name) { kv.second = val; return; }
    m->meta_i64.emplace_back(name, val);
}
int64_t wky_module_get_meta_i64(const WkyModule *m, const char *name) {
    if (!m || !name) return 0;
    for (const auto &kv : m->meta_i64) if (kv.first == name) return kv.second;
    return 0;
}
void wky_module_set_meta_f64(WkyModule *m, const char *name, double val) {
    if (!m || !name) return;
    for (auto &kv : m->meta_f64) if (kv.first == name) { kv.second = val; return; }
    m->meta_f64.emplace_back(name, val);
}
double wky_module_get_meta_f64(const WkyModule *m, const char *name) {
    if (!m || !name) return 0.0;
    for (const auto &kv : m->meta_f64) if (kv.first == name) return kv.second;
    return 0.0;
}
void wky_module_set_meta_bool(WkyModule *m, const char *name, int32_t val) {
    if (!m || !name) return;
    int32_t b = val ? 1 : 0;
    for (auto &kv : m->meta_bool) if (kv.first == name) { kv.second = b; return; }
    m->meta_bool.emplace_back(name, b);
}
int32_t wky_module_get_meta_bool(const WkyModule *m, const char *name) {
    if (!m || !name) return 0;
    for (const auto &kv : m->meta_bool) if (kv.first == name) return kv.second;
    return 0;
}
void wky_module_set_meta_str(WkyModule *m, const char *name, const char *data, int64_t len) {
    if (!m || !name) return;
    std::string val = (data && len > 0) ? std::string(data, static_cast<size_t>(len)) : std::string();
    for (auto &kv : m->meta_str) if (kv.first == name) { kv.second = std::move(val); return; }
    m->meta_str.emplace_back(name, std::move(val));
}
const char *wky_module_get_meta_str(const WkyModule *m, const char *name) {
    if (!m || !name) return "";
    for (const auto &kv : m->meta_str) if (kv.first == name) return kv.second.c_str();
    return "";
}
int64_t wky_module_get_meta_str_len(const WkyModule *m, const char *name) {
    if (!m || !name) return 0;
    for (const auto &kv : m->meta_str) if (kv.first == name) return static_cast<int64_t>(kv.second.size());
    return 0;
}
int64_t wky_module_param_count(const WkyModule *m) {
    std::vector<std::pair<std::string, torch::Tensor>> all;
    collect_module_params(m, "", all);
    int64_t total = 0;
    for (auto &kv : all) total += kv.second.numel();
    return total;
}
static WkyTensor *module_builtin_forward(WkyModule *m, WkyTensor *x) {
    if (!m || !x) wky_torch_fatal("null module or input in forward");
    switch (m->kind) {
    case WKY_MOD_LINEAR: {
        torch::Tensor w = m->params[0].second->t;
        c10::optional<torch::Tensor> b = (m->params.size() > 1) ? c10::optional<torch::Tensor>(m->params[1].second->t) : c10::nullopt;
        return wrap_t(torch::linear(x->t, w, b));
    }
    case WKY_MOD_CONV2D: {
        torch::Tensor w = m->params[0].second->t;
        c10::optional<torch::Tensor> b = (m->params.size() > 1) ? c10::optional<torch::Tensor>(m->params[1].second->t) : c10::nullopt;
        return wrap_t(torch::conv2d(x->t, w, b, {m->i3, m->i3}, {m->i4, m->i4}));
    }
    case WKY_MOD_EMBEDDING:
        return wrap_t(torch::embedding(m->params[0].second->t, x->t.to(torch::kInt64)));
    case WKY_MOD_LAYERNORM: {
        torch::Tensor w = m->params[0].second->t, b = m->params[1].second->t;
        return wrap_t(torch::layer_norm(x->t, {m->i0}, w, b, m->d0));
    }
    case WKY_MOD_RMSNORM: {
        torch::Tensor w = m->params[0].second->t;
        auto xf = x->t.to(torch::kFloat32);
        auto rms = torch::rsqrt(xf.pow(2).mean(-1, true) + m->d0);
        return wrap_t((xf * rms).to(x->t.scalar_type()) * w);
    }
    case WKY_MOD_DROPOUT:
        return wrap_t(torch::dropout(x->t, m->d0, m->training));
    case WKY_MOD_RELU:
        return wrap_t(torch::relu(x->t));
    case WKY_MOD_GELU:
        return wrap_t(torch::gelu(x->t));
    case WKY_MOD_SILU:
        return wrap_t(torch::silu(x->t));
    case WKY_MOD_TANH:
        return wrap_t(torch::tanh(x->t));
    case WKY_MOD_SIGMOID:
        return wrap_t(torch::sigmoid(x->t));
    case WKY_MOD_IDENTITY:
        return wrap_t(x->t);
    case WKY_MOD_EXT:
        if (!m->ext) wky_torch_fatal("extended module missing implementation");
        return wrap_t(m->ext->forward(x->t, m->training));
    default:
        wky_torch_fatal("cannot call generic forward() on composite module without user forward");
    }
}

WkyTensor *wky_module_call_builtin_forward(WkyModule *m, WkyTensor *x) {
    return module_builtin_forward(m, x);
}

void wky_module_set_forward_fn(WkyModule *m, WkyForwardFn fn) {
    if (m) m->forward_fn = fn;
}

int64_t wky_module_child_count(const WkyModule *m) {
    return m ? static_cast<int64_t>(m->submodules.size()) : 0;
}

WkyModule *wky_module_get_child_at(WkyModule *m, int64_t idx) {
    if (!m || idx < 0 || static_cast<size_t>(idx) >= m->submodules.size())
        wky_torch_fatal("module list index out of bounds");
    return wky_module_retain(m->submodules[static_cast<size_t>(idx)].second);
}

void wky_module_mark_overridden(WkyModule *m, const char *name) {
    if (!m || !name) return;
    std::string nm(name);
    if (!is_overridden_name(m, nm)) m->overridden_names.push_back(std::move(nm));
}

WkyTensor *wky_module_forward(WkyModule *m, WkyTensor *x) {
    return wky_module_call_forward(m, x);
}

WkyTensor *wky_module_call_forward(WkyModule *m, WkyTensor *x) {
    if (!m || !x) wky_torch_fatal("null module or input in forward");
    WkyTensor *cur_x = wky_tensor_retain(x);
    std::vector<WkyHookEntry> grad_hooks;
    bool need_grad2 = false;
    if (!m->hooks.empty()) {
        std::vector<WkyHookEntry> snapshot = m->hooks;
        for (const auto &h : snapshot) {
            if (h.active && !h.active->load(std::memory_order_acquire)) continue;
            if (h.kind == 0 && h.fn) {
                WkyTensor *rep = reinterpret_cast<WkyHookBeforeFn>(h.fn)(h.env, h.idx, cur_x);
                if (rep) {
                    wky_tensor_free(cur_x);
                    cur_x = rep;
                }
            } else if (h.kind == 2 && h.fn) {
                grad_hooks.push_back(h);
                if (h.arity == 2) need_grad2 = true;
            }
        }
    }
    int64_t grad_sid = 0;
    bool attach_in = false;
    if (!grad_hooks.empty() && torch::GradMode::is_enabled()) {
        attach_in = need_grad2 && cur_x->t.requires_grad();
        if (attach_in) {
            grad_sid = g_next_grad_state_id.fetch_add(1, std::memory_order_relaxed);
            auto st = std::make_shared<WkyGradHookState>();
            st->hooks = grad_hooks;
            {
                std::lock_guard<std::mutex> lk(g_grad_state_mu);
                g_grad_states[grad_sid] = st;
            }
            WkyTensor *wx = wrap_t(WkyGradInHookFn::apply(cur_x->t, grad_sid));
            wky_tensor_free(cur_x);
            cur_x = wx;
        }
    }
    WkyTensor *out = m->forward_fn ? m->forward_fn(m, cur_x) : module_builtin_forward(m, cur_x);
    if (!m->hooks.empty()) {
        std::vector<WkyHookEntry> snapshot = m->hooks;
        for (const auto &h : snapshot) {
            if (h.active && !h.active->load(std::memory_order_acquire)) continue;
            if (h.kind == 1 && h.fn) {
                WkyTensor *rep = reinterpret_cast<WkyHookAfterFn>(h.fn)(h.env, h.idx, cur_x, out);
                if (rep) {
                    wky_tensor_free(out);
                    out = rep;
                }
            }
        }
    }
    if (!grad_hooks.empty() && torch::GradMode::is_enabled() && out->t.requires_grad()) {
        if (!attach_in) {
            grad_sid = g_next_grad_state_id.fetch_add(1, std::memory_order_relaxed);
            auto st = std::make_shared<WkyGradHookState>();
            st->hooks = grad_hooks;
            std::lock_guard<std::mutex> lk(g_grad_state_mu);
            g_grad_states[grad_sid] = st;
        }
        WkyTensor *wo = wrap_t(WkyGradOutHookFn::apply(out->t, grad_sid, attach_in ? 1 : 0));
        wky_tensor_free(out);
        out = wo;
    } else if (attach_in) {
        std::lock_guard<std::mutex> lk(g_grad_state_mu);
        g_grad_states.erase(grad_sid);
    }
    wky_tensor_free(cur_x);
    return out;
}

void wky_module_save_safetensors(const WkyModule *m, const char *path) {
    if (!m || !path) wky_torch_fatal("invalid args to save_safetensors");
    std::vector<std::pair<std::string, torch::Tensor>> all;
    collect_module_state(m, "", all);
    save_safetensors_file(path, all);
}
void wky_module_load_safetensors(WkyModule *m, const char *path) {
    if (!m || !path) wky_torch_fatal("invalid args to load_safetensors");
    auto map = load_safetensors_file(path);
    std::vector<std::pair<std::string, torch::Tensor>> all;
    collect_module_state(m, "", all);
    torch::NoGradGuard ng;
    for (auto &kv : all) {
        auto it = map.find(kv.first);
        if (it == map.end()) wky_torch_fatal("missing key in safetensors file: " + kv.first);
        kv.second.copy_(it->second.to(kv.second.device(), kv.second.scalar_type()));
    }
}
void wky_module_load_base_safetensors(WkyModule *m, const char *path) {
    if (!m || !path) wky_torch_fatal("invalid args to load_base_safetensors");
    auto map = load_safetensors_file(path);
    std::vector<std::pair<std::string, torch::Tensor>> all;
    collect_module_base_state(m, "", all);
    torch::NoGradGuard ng;
    size_t loaded = 0;
    for (auto &kv : all) {
        auto it = map.find(kv.first);
        if (it == map.end()) continue;
        kv.second.copy_(it->second.to(kv.second.device(), kv.second.scalar_type()));
        ++loaded;
    }
    if (!all.empty() && loaded == 0)
        wky_torch_fatal("load_base found zero matching non-overridden keys in: " + std::string(path));
}

WkyHookGroup *wky_hook_group_new(void) {
    return new WkyHookGroup();
}
void wky_hook_group_add_module_hook(WkyHookGroup *g, WkyModule *m, int32_t kind, int32_t arity,
                                    int64_t idx, void *fn, void *env) {
    if (!g || !m || !fn) return;
    WkyHookEntry e;
    e.id = g_next_hook_id.fetch_add(1, std::memory_order_relaxed);
    e.kind = kind;
    e.arity = arity;
    e.idx = idx;
    e.fn = fn;
    e.env = env;
    e.active = std::make_shared<std::atomic<bool>>(true);
    m->hooks.push_back(e);
    g->mod_hooks.emplace_back(wky_module_retain(m), e.id);
    g->tensor_flags.push_back(e.active);
}
void wky_hook_group_add_tensor_hook(WkyHookGroup *g, WkyTensor *t, int64_t idx,
                                    WkyHookGrad1Fn fn, void *env) {
    if (!g || !t || !fn || !t->t.requires_grad()) return;
    auto active = std::make_shared<std::atomic<bool>>(true);
    g->tensor_flags.push_back(active);
    t->t.register_hook([active, idx, fn, env](const torch::Tensor &grad) -> torch::Tensor {
        if (!active->load(std::memory_order_acquire)) return grad;
        WkyTensor *gt = new WkyTensor(grad);
        WkyTensor *rep = fn(env, idx, gt);
        torch::Tensor out = grad;
        if (rep) {
            out = rep->t;
            wky_tensor_free(rep);
        }
        wky_tensor_free(gt);
        return out;
    });
}
void wky_hook_group_release(WkyHookGroup *g) {
    if (!g) return;
    delete g;
}

WkyModule *wky_nn_linear(int64_t in_f, int64_t out_f, int32_t bias) {
    auto *m = new WkyModule();
    m->kind = WKY_MOD_LINEAR;
    m->i0 = in_f; m->i1 = out_f;
    auto opts = make_opts(-1, -1);
    double bound = 1.0 / std::sqrt(static_cast<double>(in_f > 0 ? in_f : 1));
    auto w = torch::empty({out_f, in_f}, opts);
    torch::nn::init::kaiming_uniform_(w, std::sqrt(5.0));
    w.set_requires_grad(true);
    m->params.emplace_back("weight", wrap_t(std::move(w)));
    if (bias) {
        auto b = torch::empty({out_f}, opts);
        torch::nn::init::uniform_(b, -bound, bound);
        b.set_requires_grad(true);
        m->params.emplace_back("bias", wrap_t(std::move(b)));
    }
    return m;
}
WkyModule *wky_nn_conv2d(int64_t in_c, int64_t out_c, int64_t k, int64_t stride, int64_t pad, int32_t bias) {
    auto *m = new WkyModule();
    m->kind = WKY_MOD_CONV2D;
    m->i0 = in_c; m->i1 = out_c; m->i2 = k; m->i3 = stride; m->i4 = pad;
    auto opts = make_opts(-1, -1);
    auto w = torch::empty({out_c, in_c, k, k}, opts);
    torch::nn::init::kaiming_uniform_(w, std::sqrt(5.0));
    w.set_requires_grad(true);
    m->params.emplace_back("weight", wrap_t(std::move(w)));
    if (bias) {
        double fan_in = static_cast<double>(in_c * k * k);
        double bound = 1.0 / std::sqrt(fan_in > 0 ? fan_in : 1.0);
        auto b = torch::empty({out_c}, opts);
        torch::nn::init::uniform_(b, -bound, bound);
        b.set_requires_grad(true);
        m->params.emplace_back("bias", wrap_t(std::move(b)));
    }
    return m;
}
WkyModule *wky_nn_embedding(int64_t num_emb, int64_t emb_dim) {
    auto *m = new WkyModule();
    m->kind = WKY_MOD_EMBEDDING;
    m->i0 = num_emb; m->i1 = emb_dim;
    auto w = torch::randn({num_emb, emb_dim}, make_opts(-1, -1));
    w.set_requires_grad(true);
    m->params.emplace_back("weight", wrap_t(std::move(w)));
    return m;
}
WkyModule *wky_nn_layernorm(int64_t dim, double eps) {
    auto *m = new WkyModule();
    m->kind = WKY_MOD_LAYERNORM;
    m->i0 = dim; m->d0 = eps;
    auto opts = make_opts(-1, -1);
    auto w = torch::ones({dim}, opts); w.set_requires_grad(true);
    auto b = torch::zeros({dim}, opts); b.set_requires_grad(true);
    m->params.emplace_back("weight", wrap_t(std::move(w)));
    m->params.emplace_back("bias", wrap_t(std::move(b)));
    return m;
}
WkyModule *wky_nn_rmsnorm(int64_t dim, double eps) {
    auto *m = new WkyModule();
    m->kind = WKY_MOD_RMSNORM;
    m->i0 = dim; m->d0 = eps;
    auto w = torch::ones({dim}, make_opts(-1, -1)); w.set_requires_grad(true);
    m->params.emplace_back("weight", wrap_t(std::move(w)));
    return m;
}
WkyModule *wky_nn_dropout(double p) {
    auto *m = new WkyModule();
    m->kind = WKY_MOD_DROPOUT;
    m->d0 = p;
    return m;
}
static WkyModule *make_simple_mod(WkyModKind k) {
    auto *m = new WkyModule();
    m->kind = k;
    return m;
}
WkyModule *wky_nn_relu(void)     { return make_simple_mod(WKY_MOD_RELU); }
WkyModule *wky_nn_gelu(void)     { return make_simple_mod(WKY_MOD_GELU); }
WkyModule *wky_nn_silu(void)     { return make_simple_mod(WKY_MOD_SILU); }
WkyModule *wky_nn_tanh(void)     { return make_simple_mod(WKY_MOD_TANH); }
WkyModule *wky_nn_sigmoid(void)  { return make_simple_mod(WKY_MOD_SIGMOID); }
WkyModule *wky_nn_identity(void) { return make_simple_mod(WKY_MOD_IDENTITY); }

/* Optimizers */
static std::vector<torch::Tensor> gather_opt_params(WkyModule *m) {
    std::vector<std::pair<std::string, torch::Tensor>> pairs;
    collect_module_params(m, "", pairs);
    std::vector<torch::Tensor> ps;
    ps.reserve(pairs.size());
    for (auto &kv : pairs) if (kv.second.requires_grad()) ps.push_back(kv.second);
    return ps;
}
WkyOptim *wky_optim_sgd(WkyModule *m, double lr, double momentum, double wd) {
    auto *o = new WkyOptim();
    o->param_vec = gather_opt_params(m);
    o->opt = std::make_unique<torch::optim::SGD>(
        o->param_vec, torch::optim::SGDOptions(lr).momentum(momentum).weight_decay(wd));
    return o;
}
WkyOptim *wky_optim_adam(WkyModule *m, double lr, double b1, double b2, double eps, double wd) {
    auto *o = new WkyOptim();
    o->param_vec = gather_opt_params(m);
    o->opt = std::make_unique<torch::optim::Adam>(
        o->param_vec, torch::optim::AdamOptions(lr).betas({b1, b2}).eps(eps).weight_decay(wd));
    return o;
}
WkyOptim *wky_optim_adamw(WkyModule *m, double lr, double b1, double b2, double eps, double wd) {
    auto *o = new WkyOptim();
    o->param_vec = gather_opt_params(m);
    o->opt = std::make_unique<torch::optim::AdamW>(
        o->param_vec, torch::optim::AdamWOptions(lr).betas({b1, b2}).eps(eps).weight_decay(wd));
    return o;
}
WkyOptim *wky_optim_retain(WkyOptim *o) {
    if (o) o->refs.fetch_add(1, std::memory_order_relaxed);
    return o;
}
void wky_optim_free(WkyOptim *o) {
    if (!o) return;
    if (o->refs.fetch_sub(1, std::memory_order_acq_rel) == 1) delete o;
}
void wky_optim_zero_grad(WkyOptim *o) { if (o && o->opt) o->opt->zero_grad(); }
void wky_optim_step(WkyOptim *o)      { if (o && o->opt) o->opt->step(); }

/* DataLoader */
WkyDataLoader *wky_dataloader_from_tensors(WkyTensor *x, WkyTensor *y, int64_t batch, int32_t shuffle) {
    if (!x || !y || x->t.size(0) != y->t.size(0) || batch <= 0)
        wky_torch_fatal("invalid arguments to DataLoader");
    auto *dl = new WkyDataLoader();
    dl->x_all = x->t;
    dl->y_all = y->t;
    dl->batch_size = batch;
    dl->shuffle = (shuffle != 0);
    wky_dataloader_reset(dl);
    return dl;
}
WkyDataLoader *wky_load_data(const char *spec, int64_t batch, int32_t shuffle) {
    std::string s(spec ? spec : "");
    if (batch <= 0) wky_torch_fatal("load_data batch size must be > 0");
    /* Support real .safetensors dataset files containing keys "x" and "y". */
    if (s.size() > 12 && s.substr(s.size() - 12) == ".safetensors") {
        auto map = load_safetensors_file(s);
        if (!map.count("x") || !map.count("y"))
            wky_torch_fatal("dataset safetensors file must contain keys 'x' and 'y'");
        auto *dl = new WkyDataLoader();
        dl->x_all = map["x"].to(make_opts(-1, -1));
        dl->y_all = map["y"].to(to_torch_device(g_default_device));
        dl->batch_size = batch;
        dl->shuffle = (shuffle != 0);
        wky_dataloader_reset(dl);
        return dl;
    }
    /* Support "mnist" when local dataset files are installed at ./data/mnist.safetensors or ~/.cache/whisky/mnist.safetensors */
    if (s == "mnist") {
        std::vector<std::string> cands = { "./data/mnist.safetensors" };
        if (const char *home = std::getenv("HOME"))
            cands.push_back(std::string(home) + "/.cache/whisky/mnist.safetensors");
        for (const auto &c : cands) {
            std::ifstream f(c, std::ios::binary);
            if (f.good()) return wky_load_data(c.c_str(), batch, shuffle);
        }
        wky_torch_fatal("dataset 'mnist' not found at ./data/mnist.safetensors or ~/.cache/whisky/mnist.safetensors (use torch.DataLoader(x, y, batch:, shuffle:) or pass a .safetensors path)");
    }
    wky_torch_fatal("unknown dataset spec: " + s);
}
WkyDataLoader *wky_dataloader_retain(WkyDataLoader *dl) {
    if (dl) dl->refs.fetch_add(1, std::memory_order_relaxed);
    return dl;
}
void wky_dataloader_free(WkyDataLoader *dl) {
    if (!dl) return;
    if (dl->refs.fetch_sub(1, std::memory_order_acq_rel) == 1) delete dl;
}
void wky_dataloader_reset(WkyDataLoader *dl) {
    if (!dl) return;
    dl->pos = 0;
    int64_t n = dl->x_all.size(0);
    if (dl->shuffle)
        dl->order = torch::randperm(n, torch::TensorOptions().dtype(torch::kInt64).device(torch::kCPU));
    else
        dl->order = torch::arange(0, n, torch::TensorOptions().dtype(torch::kInt64).device(torch::kCPU));
}
int32_t wky_dataloader_next(WkyDataLoader *dl, WkyTensor **out_x, WkyTensor **out_y) {
    if (!dl || !out_x || !out_y) return 0;
    int64_t n = dl->x_all.size(0);
    if (dl->pos >= n) return 0;
    int64_t end = std::min(dl->pos + dl->batch_size, n);
    auto idx = dl->order.slice(0, dl->pos, end).to(dl->x_all.device());
    auto idx_y = idx.to(dl->y_all.device());
    if (*out_x) wky_tensor_free(*out_x);
    if (*out_y) wky_tensor_free(*out_y);
    *out_x = wrap_t(dl->x_all.index_select(0, idx));
    *out_y = wrap_t(dl->y_all.index_select(0, idx_y));
    dl->pos = end;
    return 1;
}

} // extern "C"

namespace wky_rt {
[[noreturn]] void fatal(const std::string &msg) { wky_torch_fatal(msg); }
WkyTensor *wrap(torch::Tensor t) { return wrap_t(std::move(t)); }
torch::Tensor &tensor(WkyTensor *t) {
    if (!t) wky_torch_fatal("null tensor handle");
    return t->t;
}
const torch::Tensor &tensor(const WkyTensor *t) {
    if (!t) wky_torch_fatal("null tensor handle");
    return t->t;
}
torch::Dtype to_dtype(int32_t dt) { return to_torch_dtype(dt); }
torch::Device to_device(int32_t dev) { return to_torch_device(dev); }
torch::TensorOptions make_opts(int32_t dev, int32_t dt) { return ::make_opts(dev, dt); }
std::vector<int64_t> dims_vec(const int64_t *dims, int64_t ndim) { return ::dims_vec(dims, ndim); }
WkyModule *new_ext_module(std::shared_ptr<WkyExtMod> ext) {
    auto *m = new WkyModule();
    m->kind = WKY_MOD_EXT;
    m->ext = std::move(ext);
    return m;
}
void mod_bind_param(WkyModule *m, const std::string &name, const torch::Tensor &t) {
    for (auto &kv : m->params) {
        if (kv.first == name) {
            wky_tensor_free(kv.second);
            kv.second = wrap_t(t);
            return;
        }
    }
    m->params.emplace_back(name, wrap_t(t));
}
void mod_bind_buffer(WkyModule *m, const std::string &name, const torch::Tensor &t) {
    for (auto &kv : m->buffers) {
        if (kv.first == name) {
            wky_tensor_free(kv.second);
            kv.second = wrap_t(t);
            return;
        }
    }
    m->buffers.emplace_back(name, wrap_t(t));
}
torch::Tensor mod_get_param_tensor(const WkyModule *m, const std::string &name) {
    for (const auto &kv : m->params) if (kv.first == name) return kv.second->t;
    return torch::Tensor();
}
torch::Tensor mod_get_buffer_tensor(const WkyModule *m, const std::string &name) {
    for (const auto &kv : m->buffers) if (kv.first == name) return kv.second->t;
    return torch::Tensor();
}
void mod_set_buffer_tensor(WkyModule *m, const std::string &name, torch::Tensor t) {
    for (auto &kv : m->buffers) {
        if (kv.first == name) {
            wky_tensor_free(kv.second);
            kv.second = wrap_t(std::move(t));
            return;
        }
    }
    m->buffers.emplace_back(name, wrap_t(std::move(t)));
}
std::vector<torch::Tensor> gather_opt_params(WkyModule *m) { return ::gather_opt_params(m); }
WkyOptim *make_optim(std::vector<torch::Tensor> params, std::unique_ptr<torch::optim::Optimizer> opt) {
    auto *o = new WkyOptim();
    o->param_vec = std::move(params);
    o->opt = std::move(opt);
    return o;
}
std::vector<torch::Tensor> &optim_params(WkyOptim *o) { return o->param_vec; }
torch::optim::Optimizer *optim_raw(WkyOptim *o) { return o->opt.get(); }
void optim_set_lr(WkyOptim *o, double lr) {
    if (!o || !o->opt) return;
    for (auto &pg : o->opt->param_groups()) pg.options().set_lr(lr);
}
double optim_get_lr(const WkyOptim *o) {
    if (!o || !o->opt || o->opt->param_groups().empty()) return 0.0;
    return o->opt->param_groups()[0].options().get_lr();
}
std::shared_ptr<WkyExtMod> mod_get_ext(const WkyModule *m) { return m ? m->ext : nullptr; }
int32_t get_default_dev() { return g_default_device; }
int32_t get_default_dt() { return g_default_dtype; }
} // namespace wky_rt
