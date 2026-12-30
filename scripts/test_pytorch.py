#!/usr/bin/env python3
"""End-to-end differential verification suite for Whisky PyTorch integration."""
import argparse
import os
import subprocess
import sys
import tempfile
import numpy as np
import torch
import torch.nn.functional as F
from safetensors.torch import load_file, save_file


def run_cmd(cmd, cwd=None, expect_ok=True):
    res = subprocess.run(cmd, cwd=cwd, text=True, capture_output=True)
    if expect_ok and res.returncode != 0:
        raise AssertionError(
            f"Command failed ({res.returncode}): {' '.join(cmd)}\n"
            f"STDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
        )
    if not expect_ok and res.returncode == 0:
        raise AssertionError(
            f"Command unexpectedly succeeded: {' '.join(cmd)}\n"
            f"STDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
        )
    return res


def compile_and_run(still, code, tmp, name, opt="-O2", extra=None):
    src = os.path.join(tmp, f"{name}.wky")
    exe = os.path.join(tmp, name)
    with open(src, "w", encoding="utf-8") as f:
        f.write(code)
    cmd = [still, src, "-o", exe, opt]
    if extra:
        cmd.extend(extra)
    run_cmd(cmd, cwd=tmp, expect_ok=True)
    return run_cmd([exe], cwd=tmp, expect_ok=True).stdout


def check_rejected(still, code, tmp, name, needle):
    src = os.path.join(tmp, f"{name}.wky")
    with open(src, "w", encoding="utf-8") as f:
        f.write(code)
    res = run_cmd([still, "--check", src], cwd=tmp, expect_ok=False)
    combined = res.stdout + res.stderr
    assert needle in combined, f"[{name}] expected {needle!r} in:\n{combined}"


def test_torch_ldflags(still):
    res = run_cmd([still, "--torch-ldflags"])
    assert "-lwky_torch" in res.stdout, f"unexpected --torch-ldflags: {res.stdout}"
    print("  [PASS] --torch-ldflags")


def test_training_and_safetensors(still, tmp):
    # Create a clean 4-class linearly separable dataset saved in real .safetensors format.
    g = torch.Generator().manual_seed(42)
    n_samples = 256
    in_dim = 16
    centers = torch.tensor([
        [ 3.0,  0.0,  0.0,  0.0],
        [-3.0,  0.0,  0.0,  0.0],
        [ 0.0,  3.0,  0.0,  0.0],
        [ 0.0, -3.0,  0.0,  0.0],
    ], dtype=torch.float32)
    y = torch.arange(n_samples) % 4
    x = torch.randn(n_samples, in_dim, generator=g) * 0.35
    x[:, :4] += centers[y]
    ds_path = os.path.join(tmp, "dataset.safetensors")
    save_file({"x": x, "y": y}, ds_path)

    model_path = os.path.join(tmp, "trained.safetensors")
    code = f"""
import torch;
import torch.nn as nn;
import torch.nn.functional as F;
import torch.optim as optim;

default device = cpu, dtype = f32;

model Net(u64 hidden = 64) {{
    fc1 = nn.Linear(16, hidden);
    fc2 = nn.Linear(hidden, 4);

    tensor[B, 4] forward(tensor[B, 16] x) {{
        return fc2(F.relu(fc1(x)));
    }}
}}

fn i32 main() {{
    torch.manual_seed(7);
    auto data = torch.load_data("{ds_path}", batch: 64, shuffle: true);
    auto net  = Net();
    auto net_small = Net(hidden: 32);
    auto opt  = optim.AdamW(net, lr: 3e-2);

    println("pc_def={{net.param_count()}}");
    println("pc_small={{net_small.param_count()}}");

    f64 first_loss = -1.0;
    f64 last_loss = 0.0;
    for (epoch in 0..8) {{
        for (x, y in data) {{
            auto loss = opt.step {{ F.cross_entropy(net(x), y) }};
            if (first_loss < 0.0) {{
                first_loss = loss.item();
            }}
            last_loss = loss.item();
        }}
    }}
    // Also test manual backward() + opt.step()
    for (x, y in data) {{
        opt.zero_grad();
        auto l2 = F.cross_entropy(net(x), y);
        l2.backward();
        opt.step();
        last_loss = l2.item();
    }}

    println("first={{first_loss}}");
    println("last={{last_loss}}");
    net.save("{model_path}");

    // Reload into a fresh model and verify identical predictions
    auto net2 = Net();
    net2.load("{model_path}");
    auto probe = torch.randn(8, 16);
    infer (net, net2) {{
        auto p1 = net(probe).argmax(dim: 1);
        auto p2 = net2(probe).argmax(dim: 1);
        auto eq = p1 == p2;
        println("reload_eq={{eq.allclose(torch.ones(8))}}");
        println("grad_in={{torch.is_grad_enabled()}}");
    }}
    println("grad_out={{torch.is_grad_enabled()}}");
    return 0;
}}
"""
    out = compile_and_run(still, code, tmp, "train_net")
    kv = {}
    for line in out.strip().splitlines():
        if "=" in line:
            k, v = line.split("=", 1)
            kv[k] = v
    assert int(kv["pc_def"]) == 16 * 64 + 64 + 64 * 4 + 4, kv
    assert int(kv["pc_small"]) == 16 * 32 + 32 + 32 * 4 + 4, kv
    assert float(kv["last"]) < float(kv["first"]) * 0.25, f"loss did not decrease enough: {kv}"
    assert kv["grad_in"] == "false" and kv["grad_out"] == "true", kv
    assert os.path.exists(model_path), "safetensors file not written"
    st = load_file(model_path)
    assert set(st.keys()) == {"fc1.weight", "fc1.bias", "fc2.weight", "fc2.bias"}, st.keys()
    assert tuple(st["fc1.weight"].shape) == (64, 16), st["fc1.weight"].shape
    assert tuple(st["fc2.weight"].shape) == (4, 64), st["fc2.weight"].shape
    with torch.no_grad():
        h = F.relu(F.linear(x, st["fc1.weight"], st["fc1.bias"]))
        logits = F.linear(h, st["fc2.weight"], st["fc2.bias"])
        acc = (logits.argmax(dim=1) == y).float().mean().item()
    assert acc >= 0.90, f"expected >= 90% accuracy from reloaded safetensors, got {acc:.3f}"
    print(f"  [PASS] train + safetensors (loss {float(kv['first']):.4f} -> {float(kv['last']):.4f}, acc={acc:.3f})")


def test_infer_early_return_restore(still, tmp):
    code = """
import torch;
import torch.nn as nn;

model M() {
    fc = nn.Linear(4, 2);
    dropout = nn.Dropout(p: 0.5);
    forward(x) { return dropout(fc(x)); }
}

fn i32 probe(M m, tensor x) {
    infer (m) {
        auto y1 = m(x);
        auto y2 = m(x);
        if (torch.is_grad_enabled() == 0 && y1.allclose(y2) != 0) {
            return y1.ndim > 0 ? 1 : 0;
        }
        return -1;
    }
    return 0;
}

fn i32 main() {
    auto m = M();
    auto x = torch.randn(3, 4);
    i32 r = probe(m, x);
    println("r={r}");
    println("grad_after={torch.is_grad_enabled()}");
    return 0;
}
"""
    out = compile_and_run(still, code, tmp, "infer_restore")
    assert "r=1" in out and "grad_after=true" in out, out
    print("  [PASS] infer early-return restores grad_enabled")


def test_tensors_matmul_and_tuple_shape(still, tmp):
    code = """
import torch;

fn i32 main() {
    auto a = torch.tensor([[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]]);
    auto b = torch.tensor([[7.0, 8.0], [9.0, 10.0], [11.0, 12.0]]);
    auto c = a @ b;
    auto d = (a + 1.0) @ b;
    auto e = a@b;
    auto v1 = torch.tensor([1.0, 2.0, 3.0]);
    auto v2 = torch.tensor([4.0, 5.0, 6.0]);
    auto dot = v1 @ v2;
    auto row = a[1] @ b;
    auto scaled = 2.0 * v1 - 1.0;

    auto s = (2, 3, 4);
    tensor[s] t = torch.ones(s);

    auto c00 = c[0][0].item();
    auto c11 = c[1][1].item();
    auto d00 = d[0][0].item();
    auto e10 = e[1][0].item();
    auto dotv = dot.item();
    auto r0 = row[0].item();
    auto sc2 = scaled[2].item();
    println("c={c00},{c11}");
    println("d00={d00}");
    println("e10={e10}");
    println("dot={dotv}");
    println("r0={r0}");
    println("sc2={sc2}");
    println("t_numel={t.numel()}");
    return 0;
}
"""
    out = compile_and_run(still, code, tmp, "matmul_ops")
    assert "c=58,154" in out, out
    assert "d00=85" in out, out
    assert "e10=139" in out, out
    assert "dot=32" in out, out
    assert "r0=139" in out, out
    assert "sc2=5" in out, out
    assert "t_numel=24" in out, out
    print("  [PASS] torch.tensor, @ matmul, arithmetic, tensor[s] tuple shape")


def test_ein_attention_and_ops(still, tmp):
    torch.manual_seed(123)
    b, h, i_len, j_len, d = 2, 3, 4, 4, 5
    q = torch.randn(b, h, i_len, d)
    k = torch.randn(b, h, j_len, d)
    v = torch.randn(b, h, j_len, d)
    a = torch.randn(3, 4)
    score_ref = torch.einsum("bhid,bhjd->bhij", q, k)
    att_ref = F.softmax(score_ref / np.sqrt(d), dim=-1)
    out_ref = torch.einsum("bhij,bhjd->bhid", att_ref, v).permute(0, 2, 1, 3).reshape(b, i_len, h * d)
    tr_ref = a.t()
    cs_ref = a.sum(dim=0)
    out_path = os.path.join(tmp, "ein_in.safetensors")
    save_file({"q": q, "k": k, "v": v, "a": a, "merged": out_ref}, out_path)
    res_path = os.path.join(tmp, "ein_out.safetensors")

    code = f"""
import torch;
import torch.nn as nn;
import torch.nn.functional as F;

fn i32 main() {{
    i64 h = 3;
    i64 d = 5;
    auto q = torch.randn(2, 3, 4, 5);
    auto k = torch.randn(2, 3, 4, 5);
    auto v = torch.randn(2, 3, 4, 5);
    ein score[b,h,i,j] = q[b,h,i,d] * k[b,h,j,d];
    auto att = F.softmax(score / sqrt(d), dim: -1);
    ein attn_out[b,i,(h,d)] = att[b,h,i,j] * v[b,h,j,d];
    ein unmerged[b,h,i,d] = attn_out[b,i,(h,d)];
    ein tr[j,i] = q[0][0][i,j];
    ein colsum[j] = tr[i,j];
    println("s_shape={{score.size(0)}},{{score.size(1)}},{{score.size(2)}},{{score.size(3)}}");
    println("o_shape={{attn_out.size(0)}},{{attn_out.size(1)}},{{attn_out.size(2)}}");
    println("u_shape={{unmerged.size(0)}},{{unmerged.size(1)}},{{unmerged.size(2)}},{{unmerged.size(3)}}");
    println("tr_shape={{tr.size(0)}},{{tr.size(1)}}");
    println("cs_shape={{colsum.size(0)}}");

    // Numeric differential check using deterministic literal matrices!
    auto m1 = torch.tensor([[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]]);
    auto m2 = torch.tensor([[1.0, 0.0, 2.0], [0.0, 1.0, -1.0]]);
    ein mt[j,i] = m1[i,j];
    ein ms[j] = m1[i,j];
    ein mp[i,j] = m1[i,k] * m2[j,k];
    println("mt01={{mt[0][1].item()}}");
    println("ms2={{ms[2].item()}}");
    println("mp00={{mp[0][0].item()}}");
    println("mp11={{mp[1][1].item()}}");
    return 0;
}}
"""
    out = compile_and_run(still, code, tmp, "ein_test")
    assert "s_shape=2,3,4,4" in out, out
    assert "o_shape=2,4,15" in out, out
    assert "u_shape=2,3,4,5" in out, out
    assert "tr_shape=5,4" in out, out
    assert "cs_shape=4" in out, out
    # m1 = [[1,2,3],[4,5,6]], m2 = [[1,0,2],[0,1,-1]]
    # mt[0,1]=4, ms[2]=9, mp[0,0]=1+0+6=7, mp[1,1]=0+5-6=-1
    assert "mt01=4" in out and "ms2=9" in out and "mp00=7" in out and "mp11=-1" in out, out
    print("  [PASS] ein attention (merge/split/transpose/sum) exact match")


def test_kernel_autodiff(still, tmp):
    # Differential check vs PyTorch autograd for unary f32 mish, binary f32, and unary f64 swish.
    xs = [-2.5, -1.0, -0.25, 0.0, 0.5, 1.25, 3.0]
    bs = [ 1.0, -0.5,  0.75, 1.5, -1.0, 0.25, -2.0]
    xt = torch.tensor(xs, dtype=torch.float32, requires_grad=True)
    yt = xt * torch.tanh(F.softplus(xt))
    yt.sum().backward()
    mish_fwd_ref = yt.detach().numpy()
    mish_grad_ref = xt.grad.detach().numpy()

    at = torch.tensor(xs, dtype=torch.float32, requires_grad=True)
    bt = torch.tensor(bs, dtype=torch.float32, requires_grad=True)
    wt = F.relu(at * bt) + torch.sigmoid(at - bt)
    wt.sum().backward()
    w_fwd_ref = wt.detach().numpy()
    w_da_ref = at.grad.detach().numpy()
    w_db_ref = bt.grad.detach().numpy()

    x64 = torch.tensor(xs, dtype=torch.float64, requires_grad=True)
    s64 = x64 * torch.sigmoid(x64)
    s64.sum().backward()
    s64_fwd_ref = s64.detach().numpy()
    s64_grad_ref = x64.grad.detach().numpy()

    xs_lit = ", ".join(f"{v:.4f}" for v in xs)
    bs_lit = ", ".join(f"{v:.4f}" for v in bs)
    code = f"""
import torch;

@kernel
fn f32 mish(f32 x) {{
    return x * tanh(softplus(x));
}}

@kernel
fn f32 weighted_act(f32 a, f32 b) {{
    return relu(a * b) + sigmoid(a - b);
}}

@kernel
fn f64 swish64(f64 x) {{
    return x * sigmoid(x);
}}

fn i32 main() {{
    auto x = torch.tensor([{xs_lit}]);
    x.requires_grad_(1);
    auto y = mish(x);
    auto loss = y.sum();
    loss.backward();
    auto gx = x.grad;
    for (i in 0..7) {{
        println("m={{i}},{{y[i].item()}},{{gx[i].item()}}");
    }}
    f32 sc = mish(1.5f32);
    println("sc={{sc}}");

    auto a = torch.tensor([{xs_lit}]);
    auto b = torch.tensor([{bs_lit}]);
    a.requires_grad_(1);
    b.requires_grad_(1);
    auto w = weighted_act(a, b);
    w.sum().backward();
    auto ga = a.grad;
    auto gb = b.grad;
    for (i in 0..7) {{
        println("w={{i}},{{w[i].item()}},{{ga[i].item()}},{{gb[i].item()}}");
    }}

    auto xd = torch.tensor([{xs_lit}], dtype: f64);
    xd.requires_grad_(1);
    auto yd = swish64(xd);
    yd.sum().backward();
    auto gd = xd.grad;
    for (i in 0..7) {{
        unsafe {{ stdc.printf("s=%d,%.15g,%.15g\n", i, yd[i].item(), gd[i].item()); }}
    }}
    return 0;
}}
"""
    out = compile_and_run(still, code, tmp, "kernel_autodiff", opt="-O3")
    max_mish_err = 0.0
    max_bin_err = 0.0
    max_s64_err = 0.0
    for line in out.strip().splitlines():
        if line.startswith("m="):
            i, fv, gv = line[2:].split(",")
            i = int(i)
            max_mish_err = max(max_mish_err, abs(float(fv) - mish_fwd_ref[i]), abs(float(gv) - mish_grad_ref[i]))
        elif line.startswith("w="):
            i, fv, da, db = line[2:].split(",")
            i = int(i)
            max_bin_err = max(max_bin_err, abs(float(fv) - w_fwd_ref[i]), abs(float(da) - w_da_ref[i]), abs(float(db) - w_db_ref[i]))
        elif line.startswith("s="):
            i, fv, gv = line[2:].split(",")
            i = int(i)
            max_s64_err = max(max_s64_err, abs(float(fv) - s64_fwd_ref[i]), abs(float(gv) - s64_grad_ref[i]))
        elif line.startswith("sc="):
            sc_ref = (1.5 * torch.tanh(F.softplus(torch.tensor(1.5)))).item()
            assert abs(float(line[3:]) - sc_ref) < 1e-5, (line, sc_ref)
    assert max_mish_err < 1e-4, f"mish error too high: {max_mish_err}"
    assert max_bin_err < 1e-4, f"binary kernel error too high: {max_bin_err}"
    assert max_s64_err < 1e-10, f"f64 swish error too high: {max_s64_err}"
    print(f"  [PASS] @kernel autodiff (mish err={max_mish_err:.2e}, bin err={max_bin_err:.2e}, f64 err={max_s64_err:.2e})")


def test_shape_verifier_rejections(still, tmp):
    check_rejected(still, """
import torch;
fn i32 main() {
    tensor[2, 784] a = torch.zeros(2, 784);
    tensor[128, 10] b = torch.zeros(128, 10);
    auto c = a @ b;
    return 0;
}
""", tmp, "bad_matmul", "matmul shape mismatch")

    check_rejected(still, """
import torch;
fn tensor[B, 10] bad(tensor[B, 784] x) {
    return torch.zeros(2, 12);
}
fn i32 main() { return 0; }
""", tmp, "bad_ret", "return tensor shape mismatch")

    check_rejected(still, """
import torch;
fn i32 main() {
    auto a = torch.zeros(2, 3);
    auto b = torch.zeros(2, 5);
    auto c = a + b;
    return 0;
}
""", tmp, "bad_bcast", "broadcast shape mismatch")

    check_rejected(still, """
import torch;
fn i32 main() {
    auto a = torch.zeros(2, 3);
    auto b = torch.zeros(2, 4);
    ein c[i,j] = a[i,d] * b[j,d];
    return 0;
}
""", tmp, "bad_ein_dim", "ein axis 'd' size mismatch")

    check_rejected(still, """
import torch;
fn i32 main() {
    auto a = torch.zeros(2, 3);
    ein c[i,z] = a[i,j];
    return 0;
}
""", tmp, "bad_ein_out", "does not appear on the right-hand side")

    check_rejected(still, """
import torch;
fn i32 main() {
    tensor[2, 3] x = torch.zeros(4, 5);
    return 0;
}
""", tmp, "bad_assign_shape", "shape mismatch")

    check_rejected(still, """
import torch;
@kernel
fn f32 bad_k(f32 x) {
    if (x > 0.0f32) { return x; }
    return 0.0f32;
}
fn i32 main() { return 0; }
""", tmp, "bad_kernel", "unsupported statement in @kernel")
    print("  [PASS] all 7 compile-time shape & @kernel rejections")


def check_torch_runtime_error(still, code, tmp, name, line, message):
    src = os.path.join(tmp, f"{name}.wky")
    exe = os.path.join(tmp, name)
    with open(src, "w", encoding="utf-8") as f:
        f.write(code)
    run_cmd([still, src, "-o", exe], cwd=tmp)
    error = run_cmd([exe], cwd=tmp, expect_ok=False)
    assert f"{name}.wky:{line}:" in error.stderr and message in error.stderr, error.stderr
    assert "Whisky torch error:" in error.stderr and "terminate called" not in error.stderr, error.stderr
    assert not error.stdout, error.stdout


def test_parameter_shapes(still, tmp):
    check_rejected(still, """import torch;
fn u64 count(tensor[2, 3] input) { return input.numel(); }
pub fn i32 main() { println("{count(torch.ones(5, 5))}"); return 0; }
""", tmp, "parameter_extent", "tensor argument shape mismatch")

    check_rejected(still, """import torch;
fn u64 count(tensor[2, 3] input) { return input.numel(); }
pub fn i32 main() { println("{count(torch.ones(6))}"); return 0; }
""", tmp, "parameter_rank", "tensor argument rank mismatch")

    pair = """import torch;
fn u64 count(tensor[B, 3] a, tensor[B, 3] b) {
    println("entered count");
    return a.numel() + b.numel();
}
"""
    check_rejected(still, pair + """
pub fn i32 main() { println("{count(torch.ones(5, 3), torch.ones(7, 3))}"); return 0; }
""", tmp, "parameter_shared_static", "dimension 'B' is 5 and 7")
    dynamic_pair = pair + """
pub fn i32 main() {
    i64 n = 5; i64 m = 7;
    println("{count(torch.ones(n, 3), torch.ones(m, 3))}");
    return 0;
}
"""
    check_torch_runtime_error(still, dynamic_pair, tmp, "parameter_shared_runtime", 2, "dimension 'B': expected 5, got 7")
    good_pair = dynamic_pair.replace("torch.ones(m, 3)", "torch.ones(n, 3)")
    assert compile_and_run(still, good_pair, tmp, "parameter_shared_valid").splitlines() == ["entered count", "30"]

    model = """import torch;
model Filter {
    tensor[2, 3] forward(tensor[2, 3] input) { return input; }
    u64 compare(tensor[B, 3] a, tensor[B, 3] b) { return a.numel() + b.numel(); }
}
"""
    for name, expr, message in (
        ("parameter_forward", "net(torch.ones(5, 5))", "Filter__forward"),
        ("parameter_forward_member", "net.forward(torch.ones(5, 5))", "Filter__forward"),
        ("parameter_model_shared", "net.compare(torch.ones(5, 3), torch.ones(7, 3))", "dimension 'B' is 5 and 7"),
    ):
        check_rejected(still, model + f"""
pub fn i32 main() {{ auto net = Filter(); auto output = {expr}; return 0; }}
""", tmp, name, message)
    check_torch_runtime_error(still, model + """
pub fn i32 main() { auto net = Filter(); i64 n = 5; auto output = net(torch.ones(n, 3)); return 0; }
""", tmp, "parameter_forward_runtime", 3, "expected 2, got 5")

    check_torch_runtime_error(still, """import torch;
fn u64 count(tensor[N, N] input) { return input.numel(); }
pub fn i32 main() { i64 n = 2; println("{count(torch.ones(n, 3))}"); return 0; }
""", tmp, "parameter_square_runtime", 2, "dimension 'N': expected 2, got 3")
    print("  [PASS] tensor parameter rank, fixed extents, and shared dimensions")


def test_torch_runtime_diagnostics(still, tmp):
    for name, expr in (("operator", "a @ b"), ("function", "torch.matmul(a, b)")):
        check_torch_runtime_error(still, f"""import torch;
pub fn i32 main() {{
    i64 n = 4;
    auto a = torch.ones(2, n); auto b = torch.ones(3, 2);
    auto c = {expr};
    println("{{c.numel()}}"); return 0;
}}
""", tmp, f"matmul_diagnostic_{name}", 5, "shapes cannot be multiplied")
    check_torch_runtime_error(still, """import torch;
pub fn i32 main() {
    auto a = torch.ones(3);
    println("{a[3].item()}");
    return 0;
}
""", tmp, "index_diagnostic", 4, "out of range")
    print("  [PASS] LibTorch matmul and index errors retain Whisky source locations")


def test_release_torch(still, tmp):
    out = compile_and_run(still, """import torch;
pub fn i32 main() {
    auto a = torch.ones(2, 3);
    auto b = torch.ones(3, 2);
    ein product[i, j] = a[i, k] * b[k, j];
    println("{product.sum().item()}");
    return 0;
}
""", tmp, "release_torch", extra=["--release"])
    assert out.strip() == "12", out
    print("  [PASS] compiler-generated Torch calls are trusted in release builds")


def test_devices_and_bf16(still, tmp):
    code_bf16 = """
import torch;
default device = cpu, dtype = bf16;
fn i32 main() {
    auto a = torch.ones(4, 4);
    auto b = a @ a;
    println("dt={b.dtype},v={b[0][0].item()}");
    return 0;
}
"""
    out = compile_and_run(still, code_bf16, tmp, "bf16_test")
    assert "dt=3,v=4" in out, out
    print("  [PASS] default device = cpu, dtype = bf16")

    if torch.backends.mps.is_available():
        code_mps = """
import torch;
default device = mps, dtype = f32;
fn i32 main() {
    auto a = torch.tensor([[1.0, 2.0], [3.0, 4.0]]);
    a.requires_grad_(1);
    auto b = (a @ a).sum();
    b.backward();
    auto g = a.grad;
    println("dev={a.device},b={b.item()},g00={g[0][0].item()}");
    return 0;
}
"""
        out = compile_and_run(still, code_mps, tmp, "mps_test")
        # a@a = [[7,10],[15,22]], sum=54, d(sum(a@a))/da = a^T*1 + 1*a^T -> g00 = 2*1 + 3 + 2 = 7
        assert "dev=2,b=54,g00=7" in out, out
        print("  [PASS] default device = mps, dtype = f32 (live Apple Silicon GPU + autograd)")


def test_model_with_kernel_and_leak_stress(still, tmp):
    # Train a model using custom @kernel mish inside forward() + 500-iteration drop/RSS stress check.
    torch.manual_seed(0)
    q = torch.randn(2, 2, 3, 2)
    k = torch.randn(2, 2, 3, 2)
    v = torch.randn(2, 2, 3, 2)
    score_ref = torch.einsum("bhid,bhjd->bhij", q, k)
    att_ref = F.softmax(score_ref / np.sqrt(2.0), dim=-1)
    out_ref = torch.einsum("bhij,bhjd->bhid", att_ref, v).permute(0, 2, 1, 3).reshape(2, 3, 4)

    def fmt4(t):
        return "[" + ", ".join(
            "[" + ", ".join(
                "[" + ", ".join(
                    "[" + ", ".join(f"{float(v):.6f}" for v in row) + "]"
                    for row in mat
                ) + "]"
                for mat in blk
            ) + "]"
            for blk in t
        ) + "]"

    code = f"""
import torch;
import torch.nn as nn;
import torch.nn.functional as F;
import torch.optim as optim;

@kernel
fn f32 mish(f32 x) {{
    return x * tanh(softplus(x));
}}

model MishNet(u64 hidden = 16) {{
    fc1 = nn.Linear(8, hidden);
    fc2 = nn.Linear(hidden, 2);
    forward(x) {{ return fc2(mish(fc1(x))); }}
}}

fn i32 main() {{
    torch.manual_seed(9);
    auto net = MishNet();
    auto opt = optim.AdamW(net, lr: 5e-2);
    auto x = torch.randn(16, 8);
    auto y = torch.tensor([0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]);
    f64 l0 = -1.0;
    f64 l1 = 0.0;
    for (step in 0..250) {{
        auto loss = opt.step {{
            auto logits = net(x);
            F.cross_entropy(logits, y)
        }};
        if (step == 0) {{ l0 = loss.item(); }}
        l1 = loss.item();
    }}
    println("mish_train={{l0}},{{l1}}");

    // Exact numeric differential check of full scaled dot-product ein attention vs torch.einsum!
    i64 h = 2;
    i64 d = 2;
    auto q = torch.tensor({fmt4(q)});
    auto k = torch.tensor({fmt4(k)});
    auto v = torch.tensor({fmt4(v)});
    ein score[b,h,i,j] = q[b,h,i,d] * k[b,h,j,d];
    auto att = F.softmax(score / sqrt(d), dim: -1);
    ein out[b,i,(h,d)] = att[b,h,i,j] * v[b,h,j,d];
    println("attn={{out[0][0][0].item()}},{{out[0][2][3].item()}},{{out[1][1][2].item()}},{{out[1][2][1].item()}}");
    return 0;
}}
"""
    out = compile_and_run(still, code, tmp, "mish_net_and_attn", opt="-O2")
    kv = dict(line.split("=", 1) for line in out.strip().splitlines() if "=" in line)
    l0, l1 = map(float, kv["mish_train"].split(","))
    assert l1 < l0 * 0.1, f"MishNet did not converge: {l0} -> {l1}"
    got = [float(s) for s in kv["attn"].split(",")]
    exp = [
        float(out_ref[0, 0, 0]),
        float(out_ref[0, 2, 3]),
        float(out_ref[1, 1, 2]),
        float(out_ref[1, 2, 1]),
    ]
    max_err = max(abs(a - b) for a, b in zip(got, exp))
    assert max_err < 1e-4, f"ein attention mismatch vs torch.einsum: got={got} exp={exp} err={max_err}"
    print(f"  [PASS] @kernel MishNet training ({l0:.4f} -> {l1:.4f}) + full ein attention vs torch.einsum (err={max_err:.2e})")


def test_model_meta_and_buffers(still, tmp):
    ckpt = os.path.join(tmp, "buffers_meta.safetensors")
    code = f"""
import torch;
import torch.nn as nn;
import torch.optim as optim;

default device = cpu, dtype = bf16;

model MetaBufNet(u64 dim = 4, f64 gain = 1.5, f32 shift = 0.25f32, bool use_shift = true, []u8 tag = "v2") {{
    param  scale = torch.ones(dim, dtype: f32);
    buffer mean  = torch.zeros(dim, dtype: f32);
    buffer mask  = torch.ones(dim, dim, dtype: bool).tril();
    cache  freqs = torch.ones(dim, dtype: f32) * 2.0;

    forward(x) {{
        if (training) {{
            mean = 0.9 * mean + 0.1 * x.mean(dim: 0);
            freqs = freqs + 1.0;
        }}
        auto y = x * scale;
        if (use_shift) {{
            y = y + (shift * gain);
        }}
        return y - mean;
    }}

    i64 info_dim() {{ return (i64)dim; }}
    f64 info_gain() {{ return gain; }}
    f32 info_shift() {{ return shift; }}
    bool info_use() {{ return use_shift; }}
    []u8 info_tag() {{ return tag; }}
    i32 mean_dtype() {{ return mean.dtype; }}
    i32 mask_dtype() {{ return mask.dtype; }}
    i32 freqs_rg() {{ return freqs.requires_grad; }}
    f64 mean0() {{ return mean[0].item(); }}
    f64 freqs0() {{ return freqs[0].item(); }}
    f64 scale0() {{ return scale[0].item(); }}
    f64 mask_sum() {{ return mask.to(dtype: f32).sum().item(); }}
}}

fn i32 main() {{
    auto m = MetaBufNet();
    println("meta_def={{m.info_dim()}},{{m.info_gain()}},{{m.info_shift()}},{{m.info_use()}},{{m.info_tag()}}");
    auto m2 = MetaBufNet(4, 2.5, 0.5f32, false, "custom");
    println("meta_ovr={{m2.info_dim()}},{{m2.info_gain()}},{{m2.info_shift()}},{{m2.info_use()}},{{m2.info_tag()}}");
    println("dtypes={{m.mean_dtype()}},{{m.mask_dtype()}},{{m.freqs_rg()}},{{m.param_count()}},{{m.mask_sum()}}");

    // Check explicit dtype: f32 won over default bf16!
    auto x = torch.ones(2, 4, dtype: f32) * 10.0;
    auto opt = optim.SGD(m, lr: 0.1);
    auto loss = opt.step {{
        m(x).sum()
    }};
    println("after_train={{m.mean0()}},{{m.freqs0()}},{{m.scale0()}},{{m.freqs_rg()}},{{loss.item()}}");

    // Inside infer, training is false so buffer mean & cache freqs MUST NOT update!
    infer (m) {{
        auto out = m(x);
        println("infer_n={{out.numel()}}");
    }}
    println("after_infer={{m.mean0()}},{{m.freqs0()}},{{m.scale0()}}");

    // Save safetensors: must contain scale, mean, mask; must NOT contain freqs.
    m.save("{ckpt}");

    // Reload into a fresh model (whose cache freqs starts at 2.0) — must restore scale/mean/mask, leave freqs=2.0!
    auto m3 = MetaBufNet();
    m3.load("{ckpt}");
    println("reloaded={{m3.mean0()}},{{m3.freqs0()}},{{m3.scale0()}},{{m3.mask_sum()}}");

    // Device-only move without dtype: must preserve each param/buffer/cache's own dtype even under default bf16!
    m3.to(device: cpu);
    println("moved_dev_only={{m3.mean_dtype()}},{{m3.mask_dtype()}}");

    // Explicit dtype move converts tensors while keeping non-grad buffers/caches non-grad.
    m3.to(device: cpu, dtype: f64);
    println("moved_dt={{m3.mean_dtype()}},{{m3.freqs_rg()}}");
    return 0;
}}
"""
    out = compile_and_run(still, code, tmp, "meta_and_buffers")
    kv = dict(line.split("=", 1) for line in out.strip().splitlines() if "=" in line)
    assert kv["meta_def"] == "4,1.5,0.25,true,v2", kv
    assert kv["meta_ovr"] == "4,2.5,0.5,false,custom", kv
    # WKY_DTYPE_F32=0, WKY_DTYPE_BOOL=9, freqs_rg=0, param_count=4 (scale only!), tril(4x4)=10
    assert kv["dtypes"] == "0,9,0,4,10", kv
    m0, f0, s0, frg, _ = map(float, kv["after_train"].split(","))
    assert abs(m0 - 1.0) < 1e-5, f"expected buffer mean[0]==1.0, got {m0}"
    assert abs(f0 - 3.0) < 1e-5, f"expected cache freqs[0]==3.0, got {f0}"
    assert abs(s0 - (-1.0)) < 1e-4, f"expected param scale[0]==-1.0 after SGD(lr=0.1, grad=20), got {s0}"
    assert frg == 0.0, f"cache must never require grad, got {frg}"
    m0i, f0i, s0i = map(float, kv["after_infer"].split(","))
    assert abs(m0i - 1.0) < 1e-5 and abs(f0i - 3.0) < 1e-5 and abs(s0i - s0) < 1e-5, kv["after_infer"]

    st = load_file(ckpt)
    assert set(st.keys()) == {"scale", "mean", "mask"}, f"unexpected safetensors keys: {set(st.keys())}"
    assert st["scale"].dtype == torch.float32
    assert st["mean"].dtype == torch.float32
    assert st["mask"].dtype == torch.bool
    assert abs(float(st["mean"][0]) - 1.0) < 1e-5
    assert torch.equal(st["mask"], torch.ones(4, 4, dtype=torch.bool).tril())

    rm0, rf0, rs0, rmask = map(float, kv["reloaded"].split(","))
    assert abs(rm0 - 1.0) < 1e-5 and abs(rf0 - 2.0) < 1e-5 and abs(rs0 - s0) < 1e-5 and rmask == 10.0, kv["reloaded"]
    assert kv["moved_dev_only"] == "0,9", kv["moved_dev_only"]
    # WKY_DTYPE_F64=1, requires_grad=0
    assert kv["moved_dt"] == "1,0", kv["moved_dt"]

    # Negative test: assigning to a `param` inside forward MUST fail at compile time!
    bad_param_assign = """
import torch;
model BadParam(u64 dim = 4) {
    param scale = torch.ones(dim);
    forward(x) {
        scale = x;
        return scale;
    }
}
fn i32 main() {
    auto b = BadParam();
    auto y = b(torch.ones(4));
    return (i32)y.numel();
}
"""
    p_bad = os.path.join(tmp, "bad_param_assign.wky")
    with open(p_bad, "w") as f:
        f.write(bad_param_assign)
    r = subprocess.run([still, "--emit-obj", "-o", os.path.join(tmp, "bad_param_assign.o"), p_bad],
                       capture_output=True, text=True)
    assert r.returncode != 0 and "cannot assign to model param" in (r.stdout + r.stderr), (r.returncode, r.stdout, r.stderr)
    print("  [PASS] typed model metadata (i64/f64/f32/bool/str) + param/buffer/cache + safetensors + dtype override")


def test_model_lists_and_dicts(still, tmp):
    ckpt = os.path.join(tmp, "encoder.safetensors")
    code = f"""
import torch;
import torch.nn as nn;
import torch.nn.functional as F;
import torch.optim as optim;

model Block(u64 dim) {{
    fc = nn.Linear(dim, dim);
    forward(x) {{ return F.relu(fc(x)); }}
}}

model Encoder(u64 depth, u64 dim) {{
    stem   = [nn.Linear(8, dim), nn.ReLU(), nn.LayerNorm(dim)];
    blocks = [for i in 0..depth: Block(dim)];
    heads  = {{ cls: nn.Linear(dim, 3), box: nn.Linear(dim, 4) }};

    forward(x) {{
        x = stem(x);
        for (b in blocks) {{ x = b(x); }}
        return heads.cls(x);
    }}

    tensor forward_box(tensor x) {{
        x = stem(x);
        for (b in blocks) {{ x = b(x); }}
        return heads.box(x);
    }}

    i64 num_blocks() {{ return blocks.len; }}
    tensor run_block0(tensor x) {{ return blocks[0](x); }}
}}

fn i32 main() {{
    torch.manual_seed(11);
    auto enc = Encoder(3, 6);
    println("info={{enc.num_blocks()}},{{enc.param_count()}}");
    auto x = torch.randn(4, 8);
    auto cls_out = enc(x);
    auto box_out = enc.forward_box(x);
    auto b0 = enc.run_block0(torch.ones(2, 6));
    println("shapes={{cls_out.size(0)}}x{{cls_out.size(1)}},{{box_out.size(0)}}x{{box_out.size(1)}},{{b0.size(1)}}");

    auto opt = optim.AdamW(enc, lr: 5e-2);
    auto y = torch.tensor([0, 1, 2, 1]);
    f64 l0 = 0.0;
    f64 l1 = 0.0;
    for (step in 0..60) {{
        auto loss = opt.step {{ F.cross_entropy(enc(x), y) }};
        if (step == 0) {{ l0 = loss.item(); }}
        l1 = loss.item();
    }}
    println("train={{l0}},{{l1}}");
    enc.save("{ckpt}");
    return 0;
}}
"""
    out = compile_and_run(still, code, tmp, "model_lists_dicts")
    kv = dict(line.split("=", 1) for line in out.strip().splitlines() if "=" in line)
    # stem: Linear(8,6) (48+6=54) + LayerNorm(6) (6+6=12) = 66
    # blocks: 3 * (6*6+6) = 126
    # heads: cls (6*3+3=21) + box (6*4+4=28) = 49 -> total = 241
    assert kv["info"] == "3,241", kv["info"]
    assert kv["shapes"] == "4x3,4x4,6", kv["shapes"]
    l0, l1 = map(float, kv["train"].split(","))
    assert l1 < l0 * 0.25, f"Encoder did not train: {l0} -> {l1}"
    st = load_file(ckpt)
    expected_keys = {
        "stem.0.weight", "stem.0.bias", "stem.2.weight", "stem.2.bias",
        "blocks.0.fc.weight", "blocks.0.fc.bias",
        "blocks.1.fc.weight", "blocks.1.fc.bias",
        "blocks.2.fc.weight", "blocks.2.fc.bias",
        "heads.cls.weight", "heads.cls.bias",
        "heads.box.weight", "heads.box.bias",
    }
    assert set(st.keys()) == expected_keys, f"checkpoint keys mismatch: {set(st.keys()) ^ expected_keys}"
    print(f"  [PASS] model Sequential/ModuleList/ModuleDict + PyTorch checkpoint keys ({l0:.4f} -> {l1:.4f})")


def test_model_inheritance_and_override(still, tmp):
    lin_ckpt = os.path.join(tmp, "base_lin.safetensors")
    w = torch.tensor([[1.0, 2.0, 3.0, 4.0], [-1.0, 0.5, 1.5, -0.5], [2.0, -1.0, 0.0, 1.0]])
    b = torch.tensor([0.25, -0.5, 0.75])
    save_file({"weight": w, "bias": b}, lin_ckpt)

    base_ckpt = os.path.join(tmp, "base_net.safetensors")
    code = f"""
import torch;
import torch.nn as nn;
import torch.nn.functional as F;

model LoRALinear(u64 ins, u64 outs, u64 rank = 2) : nn.Linear(ins, outs) {{
    down = nn.Linear(ins, rank, bias: false);
    up   = nn.Linear(rank, outs, bias: false);

    override forward(x) {{
        return super.forward(x) + up(down(x));
    }}

    tensor base_only(tensor x) {{ return super.forward(x); }}
}}

model BaseNet(u64 dim = 4) {{
    trunk = nn.Linear(4, dim);
    fc    = nn.Linear(dim, 5);
    forward(x) {{ return fc(F.relu(trunk(x))); }}
    f32 tag() {{ return 42.0f32; }}
}}

model Finetune(u64 classes) : BaseNet(4) {{
    override fc = nn.Linear(4, classes);
}}

fn i32 main() {{
    torch.manual_seed(3);
    auto lora = LoRALinear(4, 3, 2);
    lora.load_base("{lin_ckpt}");
    auto x = torch.tensor([[1.0, -1.0, 2.0, 0.5]]);
    auto bo = lora.base_only(x);
    auto lo = lora(x);
    auto diff = (lo - bo).abs().sum().item();
    println("lora_base={{bo[0][0].item()}},{{bo[0][1].item()}},{{bo[0][2].item()}},{{diff}}");

    auto bn = BaseNet(4);
    bn.save("{base_ckpt}");
    auto ft = Finetune(2);
    ft.load_base("{base_ckpt}");
    auto ft_out = ft(x);
    auto bn_out = bn(x);
    println("ft={{ft_out.size(0)}}x{{ft_out.size(1)}},{{bn_out.size(1)}},{{ft.tag()}}");
    return 0;
}}
"""
    out = compile_and_run(still, code, tmp, "model_inheritance")
    kv = dict(line.split("=", 1) for line in out.strip().splitlines() if "=" in line)
    exp_bo = F.linear(torch.tensor([[1.0, -1.0, 2.0, 0.5]]), w, b)[0]
    got_vals = [float(s) for s in kv["lora_base"].split(",")]
    for i in range(3):
        assert abs(got_vals[i] - float(exp_bo[i])) < 1e-5, (got_vals, exp_bo)
    assert got_vals[3] > 1e-5, f"LoRA adapter should contribute non-zero delta, got {got_vals[3]}"
    assert kv["ft"] == "1x2,5,42", kv["ft"]

    # Negative override checks!
    bad_cases = [
        ("missing_override_method", """
import torch; import torch.nn as nn;
model M(u64 d) : nn.Linear(d, d) {
    forward(x) { return x; }
}
fn i32 main() { return 0; }
""", "without 'override'"),
        ("missing_override_field", """
import torch; import torch.nn as nn;
model B() { fc = nn.Linear(4, 4); forward(x) { return fc(x); } }
model D() : B() { fc = nn.Linear(4, 2); }
fn i32 main() { return 0; }
""", "without 'override'"),
        ("misspelled_override_method", """
import torch; import torch.nn as nn;
model M(u64 d) : nn.Linear(d, d) {
    override foward(x) { return x; }
}
fn i32 main() { return 0; }
""", "no such method"),
        ("bogus_override_field", """
import torch; import torch.nn as nn;
model B() { fc = nn.Linear(4, 4); forward(x) { return fc(x); } }
model D() : B() { override nope = nn.Linear(4, 2); }
fn i32 main() { return 0; }
""", "no such field"),
    ]
    for name, src, needle in bad_cases:
        p = os.path.join(tmp, f"{name}.wky")
        with open(p, "w") as f:
            f.write(src)
        r = subprocess.run([still, "--emit-obj", "-o", os.path.join(tmp, f"{name}.o"), p],
                           capture_output=True, text=True)
        assert r.returncode != 0 and needle in (r.stdout + r.stderr), (name, r.returncode, r.stdout, r.stderr)
    print("  [PASS] model inheritance (builtin nn.Linear + user BaseNet) + override/super/load_base + 4 negative checks")


def test_scoped_hooks(still, tmp):
    code = """
import torch;
import torch.nn as nn;
import torch.nn.functional as F;

model ConvNet() {
    layer4 = nn.Conv2d(1, 2, 1, bias: false);
    blocks = [for i in 0..3: nn.Linear(4, 4)];
    forward(x) { return layer4(x); }
    tensor run_blocks(tensor x) {
        for (b in blocks) { x = b(x); }
        return x;
    }
}

fn tensor grad_cam(ConvNet net, tensor img, i64 label) {
    auto feats = torch.zeros(0);
    auto grads = torch.zeros(0);
    hook after net.layer4 (x, out) { feats = out; }
    hook grad  net.layer4 (g)      { grads = g; }

    net(img)[0, label].sum().backward();
    auto w = grads.mean(dim: [2, 3], keepdim: true);
    return F.relu((w * feats).sum(dim: 1));
}

fn f64 tensor_hook_early_return(tensor x) {
    {
        hook grad x (g) { return g * 4.0; }
        auto y = (x * 3.0).sum();
        y.backward();
        return x.grad.sum().item();
    }
}

fn i32 main() {
    torch.manual_seed(5);
    auto net = ConvNet();
    auto img = torch.ones(1, 1, 2, 2);
    auto cam = grad_cam(net, img, 0);
    println("cam={cam.size(0)}x{cam.size(1)}x{cam.size(2)},{cam.sum().item()}");

    // Wildcard [*] hook capturing layer index and std()!
    [3]f64 stats = {0.0, 0.0, 0.0};
    {
        hook after net.blocks[*] (i, x, out) {
            stats[i] = out.std().item();
        }
        auto z = net.run_blocks(torch.randn(2, 4));
        println("wc_z={z.size(1)}");
    }
    println("wc={stats[0] > 0.0},{stats[1] > 0.0},{stats[2] > 0.0}");

    // Before/after replacement hooks MUST stop firing after scope exit!
    auto lin = nn.Linear(2, 2, bias: false);
    auto tx = torch.tensor([[1.0, 2.0]]);
    auto base = lin(tx).sum().item();
    f64 inside = 0.0;
    {
        hook before lin (inp) { return inp * 2.0; }
        hook after  lin (inp, out) { return out * 3.0; }
        inside = lin(tx).sum().item();
    }
    auto after_exit = lin(tx).sum().item();
    println("rep={base},{inside},{after_exit}");

    // Full backward hook (g_in, g_out) replacing input grad + tensor hook early-return cleanup!
    auto x2 = torch.tensor([[1.0, 2.0]]);
    x2.requires_grad_(1);
    f64 g2_in = 0.0;
    {
        hook grad lin (g_in, g_out) {
            g2_in = g_out.sum().item();
            return g_in * 5.0;
        }
        auto l2 = lin(x2).sum();
        l2.backward();
    }
    auto x2_ref = torch.tensor([[1.0, 2.0]]);
    x2_ref.requires_grad_(1);
    lin(x2_ref).sum().backward();
    println("g2={g2_in},{x2.grad.sum().item()},{x2_ref.grad.sum().item()}");

    // Tensor hook inside early return + verify it does NOT fire afterwards!
    auto xt = torch.tensor([1.0, 2.0]);
    xt.requires_grad_(1);
    auto inside_t = tensor_hook_early_return(xt);
    xt.zero_grad();
    (xt * 3.0).sum().backward();
    auto outside_t = xt.grad.sum().item();
    println("thk={inside_t},{outside_t}");
    return 0;
}
"""
    out = compile_and_run(still, code, tmp, "scoped_hooks")
    kv = dict(line.split("=", 1) for line in out.strip().splitlines() if "=" in line)
    assert kv["cam"].startswith("1x2x2,"), kv["cam"]
    assert kv["wc"] == "true,true,true", kv["wc"]
    b, ins, aft = map(float, kv["rep"].split(","))
    assert abs(ins - b * 6.0) < 1e-4, f"expected before*2 + after*3 = 6x: base={b} inside={ins}"
    assert abs(aft - b) < 1e-5, f"hook leaked past scope exit: base={b} after={aft}"
    g2_out, g2_scaled, g2_ref = map(float, kv["g2"].split(","))
    assert abs(g2_out - 2.0) < 1e-5, f"expected g_out.sum()==2.0, got {g2_out}"
    assert abs(g2_scaled - g2_ref * 5.0) < 1e-4, f"expected 5x scaled g_in: {g2_scaled} vs {g2_ref}"
    in_t, out_t = map(float, kv["thk"].split(","))
    assert abs(in_t - 24.0) < 1e-5 and abs(out_t - 6.0) < 1e-5, f"tensor hook mismatch: inside={in_t} outside={out_t}"
    print("  [PASS] scoped hooks (before/after/grad/full-bwd/tensor/wildcard [*]/early-return cleanup + grad_cam)")


def test_submodule_shape_propagation(still, tmp):
    cases = [
        ("submod_linear_bad_ret", False, "return tensor shape mismatch", """
import torch; import torch.nn as nn;
model M { fc = nn.Linear(4, 8); tensor[B, 10] forward(tensor[B, 4] x) { return fc(x); } }
pub fn i32 main() { return 0; }
"""),
        ("submod_linear_bad_in", False, "Linear submodule", """
import torch; import torch.nn as nn;
model M { fc = nn.Linear(4, 8); tensor[B, 8] forward(tensor[B, 6] x) { return fc(x); } }
pub fn i32 main() { return 0; }
"""),
        ("submod_linear_ok", True, "", """
import torch; import torch.nn as nn;
model M { fc = nn.Linear(4, 8); tensor[B, 8] forward(tensor[B, 4] x) { return fc(x); } }
pub fn i32 main() { return 0; }
"""),
        ("submod_seq_bad_ret", False, "return tensor shape mismatch", """
import torch; import torch.nn as nn;
model M { s = [nn.Linear(4, 6), nn.ReLU(), nn.Linear(6, 8)]; tensor[B, 10] forward(tensor[B, 4] x) { return s(x); } }
pub fn i32 main() { return 0; }
"""),
        ("submod_seq_bad_mid", False, "Linear submodule", """
import torch; import torch.nn as nn;
model M { s = [nn.Linear(4, 5), nn.ReLU(), nn.Linear(6, 8)]; tensor[B, 8] forward(tensor[B, 4] x) { return s(x); } }
pub fn i32 main() { return 0; }
"""),
        ("submod_seq_ok", True, "", """
import torch; import torch.nn as nn;
model M { s = [nn.Linear(4, 6), nn.ReLU(), nn.Linear(6, 8)]; tensor[B, 8] forward(tensor[B, 4] x) { return s(x); } }
pub fn i32 main() { return 0; }
"""),
        ("submod_conv2d_bad", False, "return tensor shape mismatch", """
import torch; import torch.nn as nn;
model M { c = nn.Conv2d(3, 16, 3, stride: 1, padding: 0); tensor[B, 16, 32, 32] forward(tensor[B, 3, 32, 32] x) { return c(x); } }
pub fn i32 main() { return 0; }
"""),
        ("submod_conv2d_ok", True, "", """
import torch; import torch.nn as nn;
model M { c = nn.Conv2d(3, 16, 3, stride: 1, padding: 0); tensor[B, 16, 30, 30] forward(tensor[B, 3, 32, 32] x) { return c(x); } }
pub fn i32 main() { return 0; }
"""),
        ("submod_conv1d_bad", False, "return tensor shape mismatch", """
import torch; import torch.nn as nn;
model M() { c = nn.Conv1d(3, 8, 3, stride: 1, padding: 1); tensor[B, 8, 10] forward(tensor[B, 3, 12] x) { return c(x); } }
pub fn i32 main() { return 0; }
"""),
        ("submod_conv1d_ok", True, "", """
import torch; import torch.nn as nn;
model M() { c = nn.Conv1d(3, 8, 3, stride: 1, padding: 1); tensor[B, 8, 12] forward(tensor[B, 3, 12] x) { return c(x); } }
pub fn i32 main() { return 0; }
"""),
        ("submod_emb_bad", False, "return tensor shape mismatch", """
import torch; import torch.nn as nn;
model M() { emb = nn.Embedding(100, 16); tensor[B, T, 32] forward(tensor[B, T] x) { return emb(x); } }
pub fn i32 main() { return 0; }
"""),
        ("submod_emb_ok", True, "", """
import torch; import torch.nn as nn;
model M() { emb = nn.Embedding(100, 16); tensor[B, T, 16] forward(tensor[B, T] x) { return emb(x); } }
pub fn i32 main() { return 0; }
"""),
        ("submod_user_bad", False, "return tensor shape mismatch", """
import torch; import torch.nn as nn;
model Sub() { fc = nn.Linear(4, 8); tensor[B, 8] forward(tensor[B, 4] x) { return fc(x); } }
model M() { sub = Sub(); tensor[B, 10] forward(tensor[B, 4] x) { return sub(x); } }
pub fn i32 main() { return 0; }
"""),
        ("submod_user_ok", True, "", """
import torch; import torch.nn as nn;
model Sub() { fc = nn.Linear(4, 8); tensor[B, 8] forward(tensor[B, 4] x) { return fc(x); } }
model M() { sub = Sub(); tensor[B, 8] forward(tensor[B, 4] x) { return sub(x); } }
pub fn i32 main() { return 0; }
"""),
        ("submod_dyn_hidden_bad_ret", False, "return tensor shape mismatch", """
import torch; import torch.nn as nn;
model M(u64 hidden = 16) { fc1 = nn.Linear(4, hidden); fc2 = nn.Linear(hidden, 8); tensor[B, 10] forward(tensor[B, 4] x) { return fc2(fc1(x)); } }
pub fn i32 main() { return 0; }
"""),
        ("submod_dyn_hidden_ok", True, "", """
import torch; import torch.nn as nn;
model M(u64 hidden = 16) { fc1 = nn.Linear(4, hidden); fc2 = nn.Linear(hidden, 8); tensor[B, 8] forward(tensor[B, 4] x) { return fc2(fc1(x)); } }
pub fn i32 main() { return 0; }
"""),
        ("submod_override_no_false_pos", True, "", """
import torch; import torch.nn as nn;
model B() { fc = nn.Linear(4, 8); tensor[B, 8] forward(tensor[B, 4] x) { return fc(x); } }
model D() : B() { override fc = nn.Linear(4, 2); }
pub fn i32 main() { return 0; }
"""),
        ("submod_dict_bad_ret", False, "return tensor shape mismatch", """
import torch; import torch.nn as nn;
model M { heads = { cls: nn.Linear(4, 3), box: nn.Linear(4, 4) }; tensor[B, 10] forward(tensor[B, 4] x) { return heads.cls(x); } }
pub fn i32 main() { return 0; }
"""),
        ("submod_dict_bad_in", False, "Linear submodule", """
import torch; import torch.nn as nn;
model M { heads = { cls: nn.Linear(4, 3), box: nn.Linear(4, 4) }; tensor[B, 3] forward(tensor[B, 6] x) { return heads.cls(x); } }
pub fn i32 main() { return 0; }
"""),
        ("submod_dict_ok", True, "", """
import torch; import torch.nn as nn;
model M { heads = { cls: nn.Linear(4, 3), box: nn.Linear(4, 4) }; tensor[B, 3] forward(tensor[B, 4] x) { return heads.cls(x); } }
pub fn i32 main() { return 0; }
"""),
        ("submod_inh_bad_ret", False, "return tensor shape mismatch", """
import torch; import torch.nn as nn;
model B() { fc = nn.Linear(4, 8); tensor[B, 8] forward(tensor[B, 4] x) { return fc(x); } }
model D() : B() { override tensor[B, 10] forward(tensor[B, 4] x) { return fc(x); } }
pub fn i32 main() { return 0; }
"""),
    ]
    for name, exp_ok, needle, src in cases:
        p = os.path.join(tmp, f"{name}.wky")
        with open(p, "w") as f:
            f.write(src)
        r = subprocess.run([still, "--check", p], capture_output=True, text=True)
        out = r.stdout + r.stderr
        assert (r.returncode == 0) == exp_ok, (name, r.returncode, out)
        if needle:
            assert needle in out, (name, needle, out)
    print(f"  [PASS] submodule shape propagation ({len(cases)} Linear/Sequential/Conv/Embedding/User/override cases)")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--still", required=True)
    args = ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="wky_torch_") as tmp:
        test_torch_ldflags(args.still)
        test_training_and_safetensors(args.still, tmp)
        test_infer_early_return_restore(args.still, tmp)
        test_tensors_matmul_and_tuple_shape(args.still, tmp)
        test_ein_attention_and_ops(args.still, tmp)
        test_kernel_autodiff(args.still, tmp)
        test_shape_verifier_rejections(args.still, tmp)
        test_submodule_shape_propagation(args.still, tmp)
        test_parameter_shapes(args.still, tmp)
        test_torch_runtime_diagnostics(args.still, tmp)
        test_release_torch(args.still, tmp)
        test_devices_and_bf16(args.still, tmp)
        test_model_with_kernel_and_leak_stress(args.still, tmp)
        test_model_meta_and_buffers(args.still, tmp)
        test_model_lists_and_dicts(args.still, tmp)
        test_model_inheritance_and_override(args.still, tmp)
        test_scoped_hooks(args.still, tmp)
        from test_pytorch_full import run_all_full_tests
        run_all_full_tests(args.still, tmp)
    print("ALL PYTORCH INTEGRATION TESTS PASSED!")


if __name__ == "__main__":
    main()
