#!/usr/bin/env python3
"""Comprehensive differential test suite for full LibTorch 2.12.0 feature coverage in Whisky."""
import math
import os
import subprocess
import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F
from safetensors.torch import load_file


def _run(cmd, cwd=None):
    res = subprocess.run(cmd, cwd=cwd, text=True, capture_output=True)
    if res.returncode != 0:
        raise AssertionError(
            f"Command failed ({res.returncode}): {' '.join(cmd)}\n"
            f"STDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
        )
    return res.stdout


def _compile_and_run(still, code, tmp, name, opt="-O2"):
    src = os.path.join(tmp, f"{name}.wky")
    exe = os.path.join(tmp, name)
    with open(src, "w", encoding="utf-8") as f:
        f.write(code)
    _run([still, src, "-o", exe, opt], cwd=tmp)
    return _run([exe], cwd=tmp)


def _kv(out):
    d = {}
    for line in out.strip().splitlines():
        if "=" in line:
            k, v = line.split("=", 1)
            d[k] = v
    return d


def _assert_close(got, ref, tol=1e-4, label=""):
    err = abs(float(got) - float(ref))
    assert math.isfinite(float(got)) and err <= tol, f"{label}: got={got} ref={ref} err={err:.3e} > {tol}"


def _fmt_nested(t):
    arr = t.detach().cpu().tolist()
    def _rec(x):
        if isinstance(x, list):
            return "[" + ", ".join(_rec(e) for e in x) + "]"
        if isinstance(x, bool):
            return "1" if x else "0"
        if isinstance(x, int):
            return str(x)
        return f"{float(x):.6f}"
    return _rec(arr)


def test_norms_convs_and_safetensors(still, tmp):
    bn_ckpt = os.path.join(tmp, "bn2d.safetensors")
    bn_noaff_ckpt = os.path.join(tmp, "bn2d_noaff.safetensors")

    torch.manual_seed(17)
    x2 = torch.randn(2, 4, 3, 3)
    rm = torch.zeros(4)
    rv = torch.ones(4)
    w = torch.tensor([1.0, 2.0, 0.5, 1.5])
    b = torch.tensor([0.1, -0.2, 0.3, -0.4])
    bn_ref = F.batch_norm(x2, rm.clone(), rv.clone(), w, b, training=False, momentum=0.1, eps=1e-5)
    in_ref = F.instance_norm(x2, None, None, w, b, use_input_stats=True, momentum=0.1, eps=1e-5)
    gn_ref = F.group_norm(x2, 2, w, b, eps=1e-5)
    rn_ref = F.rms_norm(x2, (3, 3), torch.ones(3, 3), eps=1e-6)
    norm_ref = F.normalize(x2, p=2.0, dim=1, eps=1e-12)

    xc1 = torch.randn(1, 2, 5)
    wc1 = torch.randn(2, 1, 3)
    c1_ref = F.conv1d(xc1, wc1, None, stride=1, padding=1, dilation=1, groups=2)
    ct1_ref = F.conv_transpose1d(xc1, torch.randn(2, 1, 3), None, stride=2, padding=1, output_padding=1, dilation=1, groups=1)
    # Deterministic ones weights for ct1/ct2/ct3 to avoid extra literals
    c1_dref = F.conv1d(torch.ones(1, 2, 5), torch.ones(2, 1, 3), None, stride=1, padding=1, dilation=1, groups=2)
    c2_dref = F.conv2d(torch.ones(1, 4, 5, 5), torch.ones(2, 2, 3, 3), None, stride=1, padding=1, dilation=2, groups=2)
    c3_dref = F.conv3d(torch.ones(1, 1, 3, 3, 3), torch.ones(1, 1, 2, 2, 2), None, stride=1, padding=0, dilation=1, groups=1)
    ct1_dref = F.conv_transpose1d(torch.ones(1, 1, 3), torch.ones(1, 1, 2), None, stride=2, padding=0, output_padding=0, dilation=1, groups=1)
    ct2_dref = F.conv_transpose2d(torch.ones(1, 1, 2, 2), torch.ones(1, 1, 2, 2), None, stride=2, padding=0, output_padding=0, dilation=1, groups=1)
    ct3_dref = F.conv_transpose3d(torch.ones(1, 1, 2, 2, 2), torch.ones(1, 1, 2, 2, 2), None, stride=1, padding=0, output_padding=0, dilation=1, groups=1)

    code = f"""
import torch;
import torch.nn as nn;
import torch.nn.functional as F;
import torch.optim as optim;

model NormHolder() {{
    bn1 = nn.BatchNorm1d(4);
    bn2 = nn.BatchNorm2d(4);
    bn3 = nn.BatchNorm3d(4);
    bn2_na = nn.BatchNorm2d(4, affine: false);
    in1 = nn.InstanceNorm1d(4, affine: true, track_running_stats: true);
    in2 = nn.InstanceNorm2d(4, affine: true, track_running_stats: true);
    in3 = nn.InstanceNorm3d(4, affine: true, track_running_stats: true);
    gn  = nn.GroupNorm(2, 4);
    c1  = nn.Conv1d(2, 4, 3, padding: 1);
    c2g = nn.Conv2d(4, 2, 3, padding: 2, dilation: 2, groups: 2);
    c3  = nn.Conv3d(1, 2, 2);
    ct1 = nn.ConvTranspose1d(2, 3, 3, stride: 2, padding: 1, output_padding: 1);
    ct2 = nn.ConvTranspose2d(2, 3, 2, stride: 2);
    ct3 = nn.ConvTranspose3d(1, 2, 2);
    forward(x) {{ return bn2(x); }}
}}

fn i32 main() {{
    auto m = NormHolder();
    auto x1 = torch.randn(2, 4, 5);
    auto x2 = torch.randn(2, 4, 4, 4);
    auto x3 = torch.randn(2, 4, 3, 3, 3);
    auto y1 = m.bn1(x1);
    auto y2 = m.bn2(x2);
    auto y3 = m.bn3(x3);
    auto i1 = m.in1(x1);
    auto i2 = m.in2(x2);
    auto i3 = m.in3(x3);
    auto gy = m.gn(x2);
    auto cy1 = m.c1(torch.ones(1, 2, 5));
    auto cy2 = m.c2g(torch.ones(1, 4, 5, 5));
    auto cy3 = m.c3(torch.ones(1, 1, 3, 3, 3));
    auto ty1 = m.ct1(torch.ones(1, 2, 4));
    auto ty2 = m.ct2(torch.ones(1, 2, 3, 3));
    auto ty3 = m.ct3(torch.ones(1, 1, 2, 2, 2));
    println("shapes={{y1.size(2)}},{{y2.size(2)}},{{y3.size(2)}},{{i1.size(1)}},{{i2.size(1)}},{{i3.size(1)}},{{gy.size(1)}}");
    println("cshapes={{cy1.size(1)}}x{{cy1.size(2)}},{{cy2.size(1)}}x{{cy2.size(2)}},{{cy3.size(1)}}x{{cy3.size(2)}},{{ty1.size(2)}},{{ty2.size(2)}},{{ty3.size(2)}}");

    // BatchNorm2d train vs eval freeze + safetensors keys + optimizer excludes buffers!
    auto bn = nn.BatchNorm2d(4);
    println("bn_pc={{bn.param_count()}}");
    auto bx = torch.ones(2, 4, 2, 2) * 5.0;
    auto opt = optim.SGD(bn, lr: 0.0);
    auto l = opt.step {{ bn(bx).sum() }};
    auto rm_after_train = bn.running_mean[0].item();
    auto nbt_after_train = bn.num_batches_tracked.item_i64();
    infer (bn) {{
        auto bo = bn(bx * 20.0);
        println("bo_n={{bo.numel()}}");
    }}
    auto rm_after_eval = bn.running_mean[0].item();
    println("bn_state={{rm_after_train}},{{rm_after_eval}},{{nbt_after_train}},{{l.item()}}");
    bn.save("{bn_ckpt}");
    bn.to(device: cpu, dtype: f64);
    println("bn_dtypes={{bn.running_mean.dtype}},{{bn.num_batches_tracked.dtype}}");

    // affine: false BatchNorm2d .to(dtype: f64) (no params, only buffers!)
    auto bn_na = nn.BatchNorm2d(4, affine: false);
    bn_na.to(device: cpu, dtype: f64);
    println("bn_na_dt={{bn_na.running_mean.dtype}},{{bn_na.num_batches_tracked.dtype}},{{bn_na.param_count()}}");
    bn_na.save("{bn_noaff_ckpt}");

    // Functional exact differential checks vs PyTorch
    auto fx2 = torch.tensor({_fmt_nested(x2)});
    auto fw = torch.tensor({_fmt_nested(w)});
    auto fb = torch.tensor({_fmt_nested(b)});
    auto fbn = F.batch_norm(fx2, torch.zeros(4), torch.ones(4), weight: fw, bias: fb, training: 0, momentum: 0.1, eps: 1e-5);
    auto fin = F.instance_norm(fx2, weight: fw, bias: fb, use_input_stats: 1, momentum: 0.1, eps: 1e-5);
    auto fgn = F.group_norm(fx2, 2, weight: fw, bias: fb, eps: 1e-5);
    auto frn = F.rms_norm(fx2, [3, 3], weight: torch.ones(3, 3), eps: 1e-6);
    auto fnm = F.normalize(fx2, p: 2.0, dim: 1, eps: 1e-12);
    println("fbn={{fbn.sum().item()}},{{fbn[0][1][1][1].item()}}");
    println("fin={{fin.sum().item()}},{{fin[0][1][1][1].item()}}");
    println("fgn={{fgn.sum().item()}},{{fgn[0][1][1][1].item()}}");
    println("frn={{frn.sum().item()}},{{frn[0][1][1][1].item()}}");
    println("fnm={{fnm.sum().item()}},{{fnm[0][1][1][1].item()}}");

    auto fc1 = F.conv1d(torch.ones(1, 2, 5), torch.ones(2, 1, 3), stride: 1, padding: 1, dilation: 1, groups: 2);
    auto fc2 = F.conv2d(torch.ones(1, 4, 5, 5), torch.ones(2, 2, 3, 3), stride: 1, padding: 1, dilation: 2, groups: 2);
    auto fc3 = F.conv3d(torch.ones(1, 1, 3, 3, 3), torch.ones(1, 1, 2, 2, 2));
    auto fct1 = F.conv_transpose1d(torch.ones(1, 1, 3), torch.ones(1, 1, 2), stride: 2);
    auto fct2 = F.conv_transpose2d(torch.ones(1, 1, 2, 2), torch.ones(1, 1, 2, 2), stride: 2);
    auto fct3 = F.conv_transpose3d(torch.ones(1, 1, 2, 2, 2), torch.ones(1, 1, 2, 2, 2));
    println("fc={{fc1.sum().item()}},{{fc2.sum().item()}},{{fc3.sum().item()}},{{fct1.sum().item()}},{{fct2.sum().item()}},{{fct3.sum().item()}}");
    return 0;
}}
"""
    out = _compile_and_run(still, code, tmp, "pt_full_norms_convs")
    kv = _kv(out)
    assert kv["shapes"] == "5,4,3,4,4,4,4", kv
    assert kv["cshapes"] == "4x5,2x5,2x2,8,6,3", kv
    assert kv["bn_pc"] == "8", kv  # weight(4) + bias(4) ONLY — buffers excluded!
    rm_tr, rm_ev, nbt, _ = map(float, kv["bn_state"].split(","))
    assert abs(rm_tr - 0.5) < 1e-4 and abs(rm_ev - rm_tr) < 1e-6 and nbt == 1.0, kv["bn_state"]
    # WKY_DTYPE_F64=1, WKY_DTYPE_I64=4
    assert kv["bn_dtypes"] == "1,4", kv
    assert kv["bn_na_dt"] == "1,4,0", kv

    st = load_file(bn_ckpt)
    assert set(st.keys()) == {"weight", "bias", "running_mean", "running_var", "num_batches_tracked"}, st.keys()
    assert st["num_batches_tracked"].dtype == torch.int64, st["num_batches_tracked"].dtype
    st_na = load_file(bn_noaff_ckpt)
    assert set(st_na.keys()) == {"running_mean", "running_var", "num_batches_tracked"}, st_na.keys()
    assert st_na["running_mean"].dtype == torch.float64 and st_na["num_batches_tracked"].dtype == torch.int64

    for key, ref in [("fbn", bn_ref), ("fin", in_ref), ("fgn", gn_ref), ("frn", rn_ref), ("fnm", norm_ref)]:
        g_sum, g_el = map(float, kv[key].split(","))
        _assert_close(g_sum, ref.sum().item(), 1e-4, f"{key}.sum")
        _assert_close(g_el, ref[0, 1, 1, 1].item(), 1e-4, f"{key}[0,1,1,1]")
    fc_vals = [float(s) for s in kv["fc"].split(",")]
    fc_refs = [c1_dref.sum().item(), c2_dref.sum().item(), c3_dref.sum().item(),
               ct1_dref.sum().item(), ct2_dref.sum().item(), ct3_dref.sum().item()]
    for g, r in zip(fc_vals, fc_refs):
        _assert_close(g, r, 1e-4, "conv_sum")
    print("  [PASS] full norms (BN/IN 1d/2d/3d, GN, RMS, normalize), convs (1d/2d/3d + transposed + dilation/groups), safetensors & dtype")


def test_pool_pad_shape_dropout_seq(still, tmp):
    x2 = torch.arange(1, 17, dtype=torch.float32).reshape(1, 1, 4, 4)
    x3 = torch.arange(1, 65, dtype=torch.float32).reshape(1, 1, 4, 4, 4)
    x1 = torch.arange(1, 9, dtype=torch.float32).reshape(1, 1, 8)
    ps_in = torch.arange(1, 5, dtype=torch.float32).reshape(1, 4, 1, 1)

    mp1_r = F.max_pool1d(x1, 2, 2, 0, 1).sum().item()
    mp2_r = F.max_pool2d(x2, 2, 2, 0).sum().item()
    mp3_r = F.max_pool3d(x3, 2, 2, 0, 1).sum().item()
    ap1_r = F.avg_pool1d(x1, 2, 2, 0).sum().item()
    ap2_r = F.avg_pool2d(x2, 2, 2, 0).sum().item()
    ap3_r = F.avg_pool3d(x3, 2, 2, 0).sum().item()
    aap1_r = F.adaptive_avg_pool1d(x1, 2).sum().item()
    aap2_r = F.adaptive_avg_pool2d(x2, (2, 2)).sum().item()
    aap3_r = F.adaptive_avg_pool3d(x3, (2, 2, 2)).sum().item()
    amp1_r = F.adaptive_max_pool1d(x1, 2).sum().item()
    amp2_r = F.adaptive_max_pool2d(x2, (2, 2)).sum().item()
    amp3_r = F.adaptive_max_pool3d(x3, (2, 2, 2)).sum().item()
    pad_c = F.pad(x2, (1, 1, 1, 1), mode="constant", value=2.0).sum().item()
    pad_r = F.pad(x2, (1, 1, 1, 1), mode="reflect").sum().item()
    pad_p = F.pad(x2, (1, 1, 1, 1), mode="replicate").sum().item()
    itp_r = F.interpolate(x2, size=(2, 2), mode="bilinear", align_corners=False).sum().item()
    unf = F.unfold(x2, kernel_size=2, stride=2)
    fld = F.fold(unf, output_size=(4, 4), kernel_size=2, stride=2)

    code = f"""
import torch;
import torch.nn as nn;
import torch.nn.functional as F;

fn i32 main() {{
    auto x1 = torch.arange(1, 9, dtype: f32).reshape(1, 1, 8);
    auto x2 = torch.arange(1, 17, dtype: f32).reshape(1, 1, 4, 4);
    auto x3 = torch.arange(1, 65, dtype: f32).reshape(1, 1, 4, 4, 4);
    auto ps_in = torch.arange(1, 5, dtype: f32).reshape(1, 4, 1, 1);

    auto m_mp1 = nn.MaxPool1d(2);
    auto m_mp2 = nn.MaxPool2d(2);
    auto m_mp3 = nn.MaxPool3d(2);
    auto m_ap1 = nn.AvgPool1d(2);
    auto m_ap2 = nn.AvgPool2d(2);
    auto m_ap3 = nn.AvgPool3d(2);
    auto m_aap1 = nn.AdaptiveAvgPool1d(2);
    auto m_aap2 = nn.AdaptiveAvgPool2d((2, 2));
    auto m_aap3 = nn.AdaptiveAvgPool3d((2, 2, 2));
    auto m_amp1 = nn.AdaptiveMaxPool1d(2);
    auto m_amp2 = nn.AdaptiveMaxPool2d(2);
    auto m_amp3 = nn.AdaptiveMaxPool3d(2);
    auto m_flt = nn.Flatten(1, -1);
    auto m_unf = nn.Unflatten(1, [2, 2]);
    auto m_ps = nn.PixelShuffle(2);
    auto m_pus = nn.PixelUnshuffle(2);
    auto m_up = nn.Upsample(scale_factor: 2.0, mode: "nearest");
    auto m_zp = nn.ZeroPad2d(1);
    auto m_cp = nn.ConstantPad2d([1, 1, 1, 1], value: 2.0);
    auto m_rp = nn.ReflectionPad2d([1, 1, 1, 1]);
    auto m_rep = nn.ReplicationPad2d([1, 1, 1, 1]);
    auto m_d1 = nn.Dropout1d(0.5);
    auto m_d2 = nn.Dropout2d(0.5);
    auto m_d3 = nn.Dropout3d(0.5);
    auto m_ad = nn.AlphaDropout(0.5);
    auto m_uf = nn.Unfold(kernel_size: 2, stride: 2);
    auto m_fd = nn.Fold(4, 4, kernel_size: 2, stride: 2);

    println("p={{m_mp1(x1).sum().item()}},{{m_mp2(x2).sum().item()}},{{m_mp3(x3).sum().item()}},{{m_ap1(x1).sum().item()}},{{m_ap2(x2).sum().item()}},{{m_ap3(x3).sum().item()}}");
    println("ap={{m_aap1(x1).sum().item()}},{{m_aap2(x2).sum().item()}},{{m_aap3(x3).sum().item()}},{{m_amp1(x1).sum().item()}},{{m_amp2(x2).sum().item()}},{{m_amp3(x3).sum().item()}}");
    println("pad={{m_zp(x2).sum().item()}},{{m_cp(x2).sum().item()}},{{m_rp(x2).sum().item()}},{{m_rep(x2).sum().item()}}");
    auto uf_o = m_uf(x2);
    auto fd_o = m_fd(uf_o);
    println("sh={{m_flt(x2).size(1)}},{{m_unf(ps_in).size(2)}},{{m_pus(m_ps(ps_in)).equal(ps_in)}},{{m_up(x2).size(2)}},{{fd_o.equal(x2)}}");
    m_d1.eval(); m_d2.eval(); m_d3.eval(); m_ad.eval();
    println("dr={{m_d1(x1).equal(x1)}},{{m_d2(x2).equal(x2)}},{{m_d3(x3).equal(x3)}},{{m_ad(x2).equal(x2)}}");

    // Functional equivalents
    println("fp={{F.max_pool1d(x1, 2).sum().item()}},{{F.max_pool2d(x2, 2).sum().item()}},{{F.max_pool3d(x3, 2).sum().item()}},{{F.avg_pool1d(x1, 2).sum().item()}},{{F.avg_pool2d(x2, 2).sum().item()}},{{F.avg_pool3d(x3, 2).sum().item()}}");
    println("fap={{F.adaptive_avg_pool1d(x1, 2).sum().item()}},{{F.adaptive_avg_pool2d(x2, (2, 2)).sum().item()}},{{F.adaptive_avg_pool3d(x3, (2, 2, 2)).sum().item()}},{{F.adaptive_max_pool1d(x1, 2).sum().item()}},{{F.adaptive_max_pool2d(x2, (2, 2)).sum().item()}},{{F.adaptive_max_pool3d(x3, (2, 2, 2)).sum().item()}}");
    auto fpc = F.pad(x2, [1, 1, 1, 1], mode: "constant", value: 2.0).sum().item();
    auto fpr = F.pad(x2, [1, 1, 1, 1], mode: "reflect").sum().item();
    auto fpp = F.pad(x2, [1, 1, 1, 1], mode: "replicate").sum().item();
    auto fitp = F.interpolate(x2, size: [2, 2], mode: "bilinear", align_corners: 0).sum().item();
    println("fpad={{fpc}},{{fpr}},{{fpp}},{{fitp}}");
    println("fuf={{F.fold(F.unfold(x2, kernel_size: 2, stride: 2), 4, 4, kernel_size: 2, stride: 2).equal(x2)}},{{F.pixel_unshuffle(F.pixel_shuffle(ps_in, 2), 2).equal(ps_in)}}");
    println("fdr={{F.dropout1d(x1, 0.5, 0).equal(x1)}},{{F.dropout2d(x2, 0.5, 0).equal(x2)}},{{F.dropout3d(x3, 0.5, 0).equal(x3)}},{{F.alpha_dropout(x2, 0.5, 0).equal(x2)}}");

    // nn.Sequential with Conv2d + BatchNorm2d + .to(dtype: f64) preserving num_batches_tracked int64!
    auto bn_seq = nn.BatchNorm2d(2);
    auto seq = nn.Sequential(nn.Conv2d(1, 2, 1), bn_seq, nn.ReLU());
    auto so = seq(x2);
    seq.to(device: cpu, dtype: f64);
    println("seq={{so.size(1)}}x{{so.size(2)}},{{bn_seq.running_mean.dtype}},{{bn_seq.num_batches_tracked.dtype}}");
    return 0;
}}
"""
    out = _compile_and_run(still, code, tmp, "pt_full_pool_pad")
    kv = _kv(out)
    for k, refs in [
        ("p", [mp1_r, mp2_r, mp3_r, ap1_r, ap2_r, ap3_r]),
        ("fp", [mp1_r, mp2_r, mp3_r, ap1_r, ap2_r, ap3_r]),
        ("ap", [aap1_r, aap2_r, aap3_r, amp1_r, amp2_r, amp3_r]),
        ("fap", [aap1_r, aap2_r, aap3_r, amp1_r, amp2_r, amp3_r]),
    ]:
        for g, r in zip(map(float, kv[k].split(",")), refs):
            _assert_close(g, r, 1e-4, k)
    for g, r in zip(map(float, kv["pad"].split(",")), [x2.sum().item(), pad_c, pad_r, pad_p]):
        _assert_close(g, r, 1e-4, "pad")
    for g, r in zip(map(float, kv["fpad"].split(",")), [pad_c, pad_r, pad_p, itp_r]):
        _assert_close(g, r, 1e-4, "fpad")
    assert kv["sh"] == "16,2,1,8,1", kv
    assert kv["dr"] == "1,1,1,1" and kv["fdr"] == "1,1,1,1" and kv["fuf"] == "1,1", kv
    assert kv["seq"] == "2x4,1,4", kv
    print("  [PASS] pooling/adaptive 1d/2d/3d, pad, interpolate, shuffle, unfold/fold, dropout variants, nn.Sequential.to()")


def test_seq_transformer_bilinear_embedbag(still, tmp):
    code = """
import torch;
import torch.nn as nn;

fn i32 main() {
    torch.manual_seed(21);
    auto seq = torch.randn(3, 2, 8);
    auto vec = torch.randn(2, 8);

    auto rnn = nn.RNN(8, 6, 1, batch_first: 0);
    auto lstm = nn.LSTM(8, 6, 1, bidirectional: 1);
    auto gru = nn.GRU(8, 6, 1);
    auto rc = nn.RNNCell(8, 6);
    auto lc = nn.LSTMCell(8, 6);
    auto gc = nn.GRUCell(8, 6);
    auto mha = nn.MultiheadAttention(8, 2, dropout: 0.0);
    auto el = nn.TransformerEncoderLayer(8, 2, dim_feedforward: 16, dropout: 0.0);
    auto dl = nn.TransformerDecoderLayer(8, 2, dim_feedforward: 16, dropout: 0.0);
    auto enc = nn.TransformerEncoder(8, 2, 2, dim_feedforward: 16, dropout: 0.0);
    auto dec = nn.TransformerDecoder(8, 2, 2, dim_feedforward: 16, dropout: 0.0);
    auto tr = nn.Transformer(8, 2, num_encoder_layers: 1, num_decoder_layers: 1, dim_feedforward: 16, dropout: 0.0);
    auto bi = nn.Bilinear(4, 3, 2);
    auto eb = nn.EmbeddingBag(10, 4, mode: "sum");

    auto o_rnn = rnn(seq);
    auto o_lstm = lstm(seq);
    auto o_gru = gru(seq);
    auto o_rc = rc(vec);
    auto o_lc = lc(vec);
    auto o_gc = gc(vec);
    auto o_mha1 = mha(seq);
    auto o_mha2 = mha.forward_qkv(seq, seq, seq);
    auto o_el = el(seq);
    auto o_dl = dl(seq);
    auto o_enc = enc(seq);
    auto o_dec = dec(seq);
    auto o_tr = tr.forward_2(seq, seq);
    auto bx1 = torch.ones(2, 4);
    auto bx2 = torch.ones(2, 3) * 2.0;
    auto o_bi = bi.forward_bilinear(bx1, bx2);
    auto idx = torch.tensor([[0, 1], [2, 3]]);
    auto o_eb = eb(idx);
    // Exact check for EmbeddingBag sum against its own weight table!
    auto eb_ref = eb.weight[0] + eb.weight[1];
    auto eb_diff = (o_eb[0] - eb_ref).abs().sum().item();

    o_tr.sum().backward();
    o_bi.sum().backward();
    println("rnn={o_rnn.size(2)},{o_lstm.size(2)},{o_gru.size(2)},{o_rc.size(1)},{o_lc.size(1)},{o_gc.size(1)}");
    println("mha={o_mha1.equal(o_mha2)},{o_el.size(2)},{o_dl.size(2)},{o_enc.size(2)},{o_dec.size(2)},{o_tr.size(2)}");
    println("bi={o_bi.size(1)},{bi.param_count()},{o_bi.isfinite().all().item_i64()}");
    println("eb={o_eb.size(0)}x{o_eb.size(1)},{eb_diff}");
    return 0;
}
"""
    out = _compile_and_run(still, code, tmp, "pt_full_seq_tf")
    kv = _kv(out)
    assert kv["rnn"] == "6,12,6,6,6,6", kv
    assert kv["mha"] == "1,8,8,8,8,8", kv
    # Bilinear(4,3,2): 2*4*3 + 2 = 26
    assert kv["bi"] == "2,26,1", kv
    es, ed = kv["eb"].split(",")
    assert es == "2x4" and float(ed) < 1e-5, kv
    print("  [PASS] RNN/LSTM/GRU + Cells, MHA (self & qkv), Transformer* (enc/dec/full), Bilinear, EmbeddingBag")


def test_activations_losses_init_clip(still, tmp):
    x = torch.tensor([-2.0, -0.5, 0.0, 0.5, 2.0])
    p = torch.tensor([[0.2, 0.8], [0.9, 0.1]])
    t = torch.tensor([[0.0, 1.0], [1.0, 0.0]])
    lp = F.log_softmax(torch.tensor([[1.0, 2.0, 0.5], [0.2, 0.1, 3.0]]), dim=-1)
    tgt_cls = torch.tensor([1, 2], dtype=torch.long)

    f_refs = {
        "elu": F.elu(x, 0.5).sum().item(),
        "selu": F.selu(x).sum().item(),
        "celu": F.celu(x, 0.8).sum().item(),
        "mish": F.mish(x).sum().item(),
        "hsw": F.hardswish(x).sum().item(),
        "hsig": F.hardsigmoid(x).sum().item(),
        "ht": F.hardtanh(x, -1.0, 1.0).sum().item(),
        "ss": (x / (1.0 + x.abs())).sum().item(),
        "ls": F.logsigmoid(x).sum().item(),
        "r6": F.relu6(x).sum().item(),
        "ts": F.tanhshrink(x).sum().item(),
        "ssh": F.softshrink(x, 0.5).sum().item(),
        "hsh": F.hardshrink(x, 0.5).sum().item(),
    }
    sl1_r = F.smooth_l1_loss(x, torch.zeros_like(x), beta=1.0).item()
    hub_r = F.huber_loss(x, torch.zeros_like(x), delta=1.0).item()
    bce_r = F.binary_cross_entropy(p, t).item()
    nll_r = F.nll_loss(lp, tgt_cls).item()
    kl_r = F.kl_div(lp, F.softmax(torch.tensor([[1.0, 2.0, 0.5], [0.2, 0.1, 3.0]]), dim=-1), reduction="batchmean").item()
    cel_r = F.cosine_embedding_loss(p, t, torch.tensor([1.0, -1.0]), margin=0.2).item()
    tml_r = F.triplet_margin_loss(p, p, t, margin=1.0, p=2.0).item()
    mrl_r = F.margin_ranking_loss(x, -x, torch.ones(5), margin=0.5).item()
    pnll_r = F.poisson_nll_loss(x, torch.ones(5), log_input=True, full=False, eps=1e-8).item()
    cs_r = F.cosine_similarity(p, t, dim=1).sum().item()
    pd_r = F.pairwise_distance(p, t, p=2.0).sum().item()
    oh_r = F.one_hot(torch.tensor([0, 2, 1]), num_classes=4).sum().item()

    # CTC loss ref
    ctc_lp = F.log_softmax(torch.randn(5, 1, 4), dim=2)
    ctc_tgt = torch.tensor([[1, 2]], dtype=torch.long)
    ctc_il = torch.tensor([5], dtype=torch.long)
    ctc_tl = torch.tensor([2], dtype=torch.long)
    ctc_r = F.ctc_loss(ctc_lp, ctc_tgt, ctc_il, ctc_tl, blank=0).item()

    code = f"""
import torch;
import torch.nn as nn;
import torch.nn.functional as F;

fn i32 main() {{
    auto x = torch.tensor({_fmt_nested(x)});
    auto p = torch.tensor({_fmt_nested(p)});
    auto t = torch.tensor({_fmt_nested(t)});
    auto lp = torch.tensor({_fmt_nested(lp)});
    auto tgt = torch.tensor([1, 2]);
    auto g_in = torch.tensor([[1.0, 2.0, 3.0, 4.0]]);

    println("act={{F.elu(x, 0.5).sum().item()}},{{F.selu(x).sum().item()}},{{F.celu(x, 0.8).sum().item()}},{{F.mish(x).sum().item()}},{{F.hardswish(x).sum().item()}},{{F.hardsigmoid(x).sum().item()}},{{F.hardtanh(x, -1.0, 1.0).sum().item()}},{{F.softsign(x).sum().item()}},{{F.log_sigmoid(x).sum().item()}},{{F.relu6(x).sum().item()}},{{F.tanhshrink(x).sum().item()}},{{F.softshrink(x, 0.5).sum().item()}},{{F.hardshrink(x, 0.5).sum().item()}}");
    println("glu={{F.glu(g_in, dim: -1).size(1)}},{{F.prelu(x, torch.tensor([0.25])).sum().item()}}");

    auto a_elu = nn.ELU(0.5); auto a_selu = nn.SELU(); auto a_celu = nn.CELU(0.8);
    auto a_mish = nn.Mish(); auto a_hs = nn.Hardswish(); auto a_hsig = nn.Hardsigmoid();
    auto a_ht = nn.Hardtanh(-1.0, 1.0); auto a_lr = nn.LeakyReLU(0.1); auto a_pr = nn.PReLU(1, 0.25);
    auto a_sp = nn.Softplus(); auto a_ss = nn.Softsign(); auto a_ls = nn.LogSigmoid();
    auto a_sm = nn.Softmax(dim: -1); auto a_lsm = nn.LogSoftmax(dim: -1);
    auto a_glu = nn.GLU(dim: -1); auto a_r6 = nn.ReLU6();
    println("nn_act={{a_elu(x).sum().item()}},{{a_selu(x).sum().item()}},{{a_celu(x).sum().item()}},{{a_mish(x).sum().item()}},{{a_hs(x).sum().item()}},{{a_hsig(x).sum().item()}},{{a_ht(x).sum().item()}},{{a_lr(x).sum().item()}},{{a_pr(x).sum().item()}},{{a_sp(x).sum().item()}},{{a_ss(x).sum().item()}},{{a_ls(x).sum().item()}},{{a_sm(g_in).sum().item()}},{{a_lsm(g_in).sum().item()}},{{a_glu(g_in).size(1)}},{{a_r6(x).sum().item()}}");

    auto probs = F.softmax(torch.tensor([[1.0, 2.0, 0.5], [0.2, 0.1, 3.0]]), dim: -1);
    println("loss1={{F.smooth_l1_loss(x, torch.zeros_like(x), beta: 1.0).item()}},{{F.huber_loss(x, torch.zeros_like(x), delta: 1.0).item()}},{{F.binary_cross_entropy(p, t).item()}},{{F.nll_loss(lp, tgt).item()}},{{F.kl_div(lp, probs, log_target: 0).item()}}");
    println("loss2={{F.cosine_embedding_loss(p, t, torch.tensor([1.0, -1.0]), margin: 0.2).item()}},{{F.triplet_margin_loss(p, p, t, margin: 1.0, p: 2.0).item()}},{{F.margin_ranking_loss(x, -1.0 * x, torch.ones(5), margin: 0.5).item()}},{{F.poisson_nll_loss(x, torch.ones(5), log_input: 1, full: 0, eps: 1e-8).item()}}");
    auto ctc_lp = torch.tensor({_fmt_nested(ctc_lp)});
    auto ctc_tgt = torch.tensor([[1, 2]]);
    auto ctc_il = torch.tensor([5]);
    auto ctc_tl = torch.tensor([2]);
    println("ctc={{F.ctc_loss(ctc_lp, ctc_tgt, ctc_il, ctc_tl, blank: 0).item()}}");
    println("sim={{F.cosine_similarity(p, t, dim: 1).sum().item()}},{{F.pairwise_distance(p, t, p: 2.0).sum().item()}},{{F.one_hot(torch.tensor([0, 2, 1]), num_classes: 4).sum().item()}}");

    // nn.init.* directly on lin.weight & lin.bias!
    auto lin = nn.Linear(4, 4);
    nn.init.xavier_uniform_(lin.weight, 1.0);
    nn.init.xavier_normal_(lin.weight, 1.0);
    nn.init.kaiming_uniform_(lin.weight, 0.0);
    nn.init.kaiming_normal_(lin.weight, 0.0);
    nn.init.orthogonal_(lin.weight, 1.0);
    nn.init.normal_(lin.weight, 0.0, 1.0);
    nn.init.uniform_(lin.weight, -1.0, 1.0);
    nn.init.zeros_(lin.bias);
    nn.init.ones_(lin.bias);
    nn.init.constant_(lin.weight, 3.0);
    println("init={{lin.weight.sum().item()}},{{lin.bias.sum().item()}}");

    // nn.utils.clip_grad_norm_ & clip_grad_value_
    (lin(torch.ones(1, 4)).sum()).backward();
    auto orig_n = nn.utils.clip_grad_norm_(lin, max_norm: 1.0, norm_type: 2.0);
    auto clipped_n = nn.utils.clip_grad_norm_(lin, max_norm: 100.0, norm_type: 2.0);
    nn.utils.clip_grad_value_(lin, clip_value: 0.05);
    auto max_g = lin.weight.grad.abs().max().item();
    println("clip={{orig_n}},{{clipped_n}},{{max_g}}");
    return 0;
}}
"""
    out = _compile_and_run(still, code, tmp, "pt_full_act_loss_init")
    kv = _kv(out)
    for g, r in zip(map(float, kv["act"].split(",")), f_refs.values()):
        _assert_close(g, r, 1e-4, "F.act")
    assert kv["glu"].startswith("2,"), kv["glu"]
    _assert_close(float(kv["glu"].split(",")[1]), F.prelu(x, torch.tensor([0.25])).sum().item(), 1e-4, "prelu")
    for g, r in zip(map(float, kv["loss1"].split(",")), [sl1_r, hub_r, bce_r, nll_r, kl_r]):
        _assert_close(g, r, 1e-4, "loss1")
    for g, r in zip(map(float, kv["loss2"].split(",")), [cel_r, tml_r, mrl_r, pnll_r]):
        _assert_close(g, r, 1e-4, "loss2")
    _assert_close(float(kv["ctc"]), ctc_r, 1e-4, "ctc")
    for g, r in zip(map(float, kv["sim"].split(",")), [cs_r, pd_r, oh_r]):
        _assert_close(g, r, 1e-4, "sim")
    assert kv["init"] == "48,4", kv["init"]
    orig_n, clipped_n, max_g = map(float, kv["clip"].split(","))
    assert orig_n > 1.0 and abs(clipped_n - 1.0) < 1e-4 and max_g <= 0.05001, kv["clip"]
    print("  [PASS] all nn.*/F.* activations, losses (incl. CTC), nn.init.*, nn.utils.clip_grad_norm_/value_")


def test_tensor_ops_linalg_fft_io(still, tmp):
    archive_path = os.path.join(tmp, "tensor.pt")
    A = torch.tensor([[4.0, 1.0], [1.0, 3.0]])
    b = torch.tensor([[1.0], [2.0]])
    sig = torch.tensor([1.0, 2.0, 3.0, 4.0])

    det_r = torch.linalg.det(A).item()
    slog_r = torch.linalg.slogdet(A).logabsdet.item()
    inv_r = torch.linalg.inv(A).sum().item()
    sol_r = torch.linalg.solve(A, b).sum().item()
    chol_r = torch.linalg.cholesky(A).sum().item()
    svd_r = torch.linalg.svdvals(A).sum().item()
    eig_r = torch.linalg.eigvalsh(A).sum().item()
    mp_r = torch.linalg.matrix_power(A, 3).sum().item()
    mn_r = torch.linalg.matrix_norm(A, ord=2.0).item()
    cond_r = torch.linalg.cond(A).item()
    rfft_r = torch.fft.rfft(sig)
    fft_r = torch.fft.fft(sig)
    freq_r = torch.fft.fftfreq(4, d=0.5).abs().sum().item()
    rfreq_r = torch.fft.rfftfreq(4, d=0.5).sum().item()

    code = f"""
import torch;
import torch.linalg as la;
import torch.fft as fft;

fn i32 main() {{
    auto v = torch.tensor([1.0, 2.0, 3.0, 4.0]);
    auto m = torch.tensor([[1.0, 2.0], [3.0, 4.0]]);
    auto mask = torch.tensor([1, 0, 1, 0]);
    auto idx = torch.tensor([3, 1, 0, 2]);
    auto s_sl = v.slice(0, 1, 4, 2);
    auto s_nr = v.narrow(0, 1, 2);
    auto s_wh = torch.where(mask, v, torch.zeros_like(v));
    auto s_mf = v.masked_fill(mask, -1.0);
    auto s_ms = v.masked_select(mask);
    auto s_ga = v.gather(0, idx);
    auto s_sc = torch.zeros(4).scatter(0, idx, v);
    auto s_sa = torch.zeros(4).scatter_add(0, torch.tensor([0, 0, 1, 1]), v);
    auto s_ia = torch.zeros(4).index_add(0, torch.tensor([0, 0, 2, 2]), v);
    auto s_is = v.index_select(0, torch.tensor([2, 0]));
    auto s_so = torch.tensor([3.0, 1.0, 2.0]).sort(0, descending: 1);
    auto s_as = torch.tensor([3.0, 1.0, 2.0]).argsort(0, descending: 0);
    auto s_tk = v.topk(2, dim: 0, largest: 1);
    auto s_ti = v.topk_indices(2, dim: 0, largest: 1);
    auto s_kv = v.kthvalue(2, dim: 0);
    auto s_bc = torch.bincount(torch.tensor([0, 1, 1, 3]), minlength: 4);
    auto s_ss = torch.searchsorted(v, torch.tensor([2.5]));
    auto s_uq = torch.unique(torch.tensor([2, 1, 2, 3]), sorted: 1);
    auto s_nz = mask.nonzero();
    auto s_fl = v.flip(0);
    auto s_rl = v.roll(1, 0);
    auto s_r9 = m.rot90(1, 0, 1);
    auto s_rp = v.repeat(2);
    auto s_ex = torch.tensor([[1.0], [2.0]]).expand(2, 3);
    auto s_bt = torch.tensor([1.0, 2.0]).broadcast_to(3, 2);
    auto s_tl = torch.tensor([1.0, 2.0]).tile(2, 2);
    auto s_ck = v.chunk_at(2, 0, 1);
    auto s_md = m.movedim(0, 1);
    auto s_sw = m.swapdims(0, 1);
    auto s_dg = torch.diag(v, 0);
    auto s_dgl = m.diagonal(0, 0, 1);
    auto s_tr = m.trace();
    auto s_ei = torch.einsum("ij,jk->ik", m, m);
    auto s_bmm = torch.bmm(torch.ones(2, 2, 3), torch.ones(2, 3, 4));
    auto s_mm = torch.mm(m, m);
    auto s_mv = torch.mv(m, torch.tensor([1.0, 2.0]));
    auto s_dt = torch.dot(v, v);
    auto s_ot = torch.outer(v, v);
    auto s_in = torch.inner(v, v);
    auto s_cr = torch.cross(torch.tensor([1.0, 0.0, 0.0]), torch.tensor([0.0, 1.0, 0.0]));
    auto s_kr = torch.kron(m, m);
    auto s_am = torch.addmm(m, m, m, beta: 1.0, alpha: 2.0);
    auto s_bm = torch.baddbmm(torch.ones(1, 2, 2), torch.ones(1, 2, 2), torch.ones(1, 2, 2), beta: 1.0, alpha: 1.0);
    println("ops1={{s_sl.sum().item()}},{{s_nr.sum().item()}},{{s_wh.sum().item()}},{{s_mf.sum().item()}},{{s_ms.sum().item()}},{{s_ga[0].item()}},{{s_sc[3].item()}},{{s_sa[0].item()}},{{s_ia[2].item()}},{{s_is[0].item()}}");
    println("ops2={{s_so[0].item()}},{{s_as[0].item_i64()}},{{s_tk.sum().item()}},{{s_ti[0].item_i64()}},{{s_kv.item()}},{{s_bc[1].item_i64()}},{{s_ss[0].item_i64()}},{{s_uq.numel()}},{{s_nz.size(0)}}");
    println("ops3={{s_fl[0].item()}},{{s_rl[0].item()}},{{s_r9[0][0].item()}},{{s_rp.numel()}},{{s_ex.numel()}},{{s_bt.numel()}},{{s_tl.numel()}},{{s_ck.sum().item()}},{{s_md[0][1].item()}},{{s_sw[0][1].item()}},{{s_dg.sum().item()}},{{s_dgl.sum().item()}},{{s_tr.item()}}");
    println("ops4={{s_ei.equal(s_mm)}},{{s_bmm.sum().item()}},{{s_mv.sum().item()}},{{s_dt.item()}},{{s_ot.sum().item()}},{{s_in.item()}},{{s_cr[2].item()}},{{s_kr.sum().item()}},{{s_am.sum().item()}},{{s_bm.sum().item()}}");

    // Elementwise math, logic, bitwise, reductions, in-place
    auto e_sum = v.rsqrt().sum() + v.reciprocal().sum() + torch.tensor([1.7]).floor() + torch.tensor([1.2]).ceil()
               + torch.tensor([1.6]).round() + torch.tensor([-1.7]).trunc() + torch.tensor([1.25]).frac() + v.sign().sum()
               + v.log2().sum() + v.log10().sum() + v.log1p().sum() + v.expm1().sum() + v.exp2().sum()
               + torch.tensor([0.5]).asin() + torch.tensor([0.5]).acos() + torch.tensor([0.5]).atan() + torch.atan2(v, v).sum()
               + torch.tensor([0.5]).sinh() + torch.tensor([0.5]).cosh() + torch.tensor([0.5]).asinh()
               + torch.tensor([1.5]).acosh() + torch.tensor([0.5]).atanh()
               + torch.tensor([0.5]).erf() + torch.tensor([0.5]).erfc() + torch.tensor([0.5]).erfinv()
               + torch.tensor([2.5]).lgamma() + torch.tensor([2.5]).digamma();
    auto lr = torch.lerp(torch.zeros(2), torch.ones(2), 0.25).sum().item();
    auto fm = v.fmod(3.0).sum().item();
    auto rm = torch.tensor([-1.0, 2.0]).remainder(3.0).sum().item();
    auto nnm = torch.tensor([1.0, 2.0]).nan_to_num(nan: 0.0).sum().item();
    auto fin_ok = v.isfinite().all().item_i64() + v.isnan().any().item_i64() + v.isinf().any().item_i64();
    auto mnmx = torch.minimum(v, torch.full([4], 2.5)).sum().item() + torch.maximum(v, torch.full([4], 2.5)).sum().item();
    auto log_ok = torch.logical_and(mask, mask).sum().item_i64() + torch.logical_or(mask, mask).sum().item_i64()
                + torch.logical_not(mask).sum().item_i64() + torch.logical_xor(mask, mask).sum().item_i64();
    auto b1 = torch.tensor([5, 3]); auto b2 = torch.tensor([3, 6]);
    auto bit_ok = torch.bitwise_and(b1, b2).sum().item_i64() + torch.bitwise_or(b1, b2).sum().item_i64()
                + torch.bitwise_xor(b1, b2).sum().item_i64() + torch.bitwise_not(torch.tensor([0])).item_i64();
    auto red_ok = v.prod().item() + m.prod(dim: 1).sum().item() + v.cumsum(0).sum().item() + v.cumprod(0).sum().item()
                + v.diff(n: 1, dim: 0).sum().item() + v.var().item() + m.var(dim: 1).sum().item()
                + v.norm(p: 2.0).item() + m.norm(p: 2.0, dim: 1).sum().item() + mask.count_nonzero().item_i64();
    println("math={{e_sum.isfinite().item_i64()}},{{lr}},{{fm}},{{rm}},{{nnm}},{{fin_ok}},{{mnmx}},{{log_ok}},{{bit_ok}},{{red_ok > 0.0}}");

    auto ip = torch.ones(3);
    ip.add_(torch.ones(3)); ip.mul_(torch.full([3], 3.0)); ip.sub_(torch.ones(3)); ip.div_(torch.full([3], 5.0));
    ip.fill_(2.5); ip.clamp_(0.0, 2.0); ip.relu_();
    auto ip_v = ip.sum().item();
    ip.zero_(); auto ip_z = ip.sum().item();
    ip.copy_(torch.ones(3)); ip.normal_(0.0, 1.0); ip.uniform_(-1.0, 1.0);
    println("inp={{ip_v}},{{ip_z}},{{ip.isfinite().all().item_i64()}}");

    // Sampling, threads, save/load, autograd.grad (incl. 2nd derivative!)
    auto ri = torch.randint(0, 5, [8]);
    auto rp = torch.randperm(5);
    auto mn = torch.multinomial(torch.tensor([0.1, 0.9]), 4, replacement: 1);
    auto bn = torch.bernoulli(torch.full([4], 1.0));
    auto nd = torch.normal(0.0, 1.0, [4]);
    auto po = torch.poisson(torch.full([4], 2.0));
    torch.set_num_threads(2);
    auto nt = torch.get_num_threads();
    torch.save(v, "{archive_path}");
    auto v2 = torch.load("{archive_path}");
    auto gx_in = torch.tensor([3.0]);
    gx_in.requires_grad_(1);
    auto gy = (gx_in * gx_in * gx_in).sum(); // x^3 -> g1=3x^2=27 -> g2=6x=18
    auto g1 = torch.autograd.grad(gy, gx_in);
    auto g2 = torch.autograd.grad(g1.sum(), gx_in);
    println("io={{ri.numel()}},{{rp.sum().item_i64()}},{{mn.numel()}},{{bn.sum().item()}},{{nd.numel()}},{{po.numel()}},{{nt}},{{v2.equal(v)}},{{g1.item()}},{{g2.item()}}");

    // torch.linalg
    auto A = torch.tensor({_fmt_nested(A)});
    auto b = torch.tensor({_fmt_nested(b)});
    auto q = la.qr_q(A);
    auto r = la.qr_r(A);
    auto qr_err = (q @ r - A).abs().sum().item();
    auto pinv_err = (la.pinv(A) @ A - torch.eye(2)).abs().sum().item();
    auto lst_err = (A @ la.lstsq(A, b) - b).abs().sum().item();
    println("la1={{la.det(A).item()}},{{la.slogdet_logabsdet(A).item()}},{{la.inv(A).sum().item()}},{{la.solve(A, b).sum().item()}},{{la.cholesky(A).sum().item()}},{{la.svd_s(A).sum().item()}},{{la.eigvalsh(A).sum().item()}}");
    println("la2={{la.matrix_power(A, 3).sum().item()}},{{la.matrix_norm(A, ord: 2.0).item()}},{{la.norm(A, 2.0).item()}},{{la.vector_norm(v, ord: 2.0, dim: 0).item()}},{{la.matrix_rank(A).item_i64()}},{{la.cond(A).item()}},{{qr_err}},{{pinv_err}},{{lst_err}}");

    // torch.fft
    auto sig = torch.tensor({_fmt_nested(sig)});
    auto rf = fft.rfft(sig);
    auto irf = fft.irfft(rf, n: 4);
    auto ff = fft.fft(sig);
    auto iff = fft.ifft(ff).real();
    auto sig2 = torch.ones(2, 2);
    auto irf2 = fft.irfft2(fft.rfft2(sig2));
    auto iff2 = fft.ifft2(fft.fft2(sig2)).real();
    auto sh = fft.ifftshift(fft.fftshift(sig));
    println("fft={{rf.real().sum().item()}},{{rf.imag().sum().item()}},{{ff.angle().abs().sum().item()}},{{ff.conj().imag().sum().item()}},{{(irf - sig).abs().sum().item()}},{{(iff - sig).abs().sum().item()}},{{(irf2 - sig2).abs().sum().item()}},{{(iff2 - sig2).abs().sum().item()}},{{sh.equal(sig)}},{{fft.fftfreq(4, d: 0.5).abs().sum().item()}},{{fft.rfftfreq(4, d: 0.5).sum().item()}}");
    return 0;
}}
"""
    out = _compile_and_run(still, code, tmp, "pt_full_ops_la_fft")
    kv = _kv(out)
    assert kv["ops1"] == "6,5,4,4,4,4,1,3,7,3", kv["ops1"]
    assert kv["ops2"] == "3,1,7,3,2,2,2,3,2", kv["ops2"]
    assert kv["ops3"] == "4,4,2,8,6,6,8,7,3,3,10,5,5", kv["ops3"]
    assert kv["ops4"] == "1,48,16,30,100,30,1,100,118,12", kv["ops4"]
    assert kv["math"] == "1,0.5,4,4,3,1,20,6,27,true", kv["math"]
    assert kv["inp"] == "6,0,1", kv["inp"]
    assert kv["io"] == "8,10,4,4,4,4,2,1,27,18", kv["io"]

    for g, r in zip(map(float, kv["la1"].split(",")), [det_r, slog_r, inv_r, sol_r, chol_r, svd_r, eig_r]):
        _assert_close(g, r, 1e-4, "la1")
    la2 = list(map(float, kv["la2"].split(",")))
    _assert_close(la2[0], mp_r, 1e-3, "matrix_power")
    _assert_close(la2[1], mn_r, 1e-4, "matrix_norm")
    _assert_close(la2[2], torch.linalg.norm(A, 2.0).item(), 1e-4, "linalg.norm")
    _assert_close(la2[3], torch.linalg.vector_norm(sig, 2.0, dim=0).item(), 1e-4, "vector_norm")
    assert la2[4] == 2.0, la2[4]
    _assert_close(la2[5], cond_r, 1e-4, "cond")
    assert la2[6] < 1e-4 and la2[7] < 1e-4 and la2[8] < 1e-4, la2

    ft = list(map(float, kv["fft"].split(",")))
    _assert_close(ft[0], rfft_r.real.sum().item(), 1e-4, "rfft.real")
    _assert_close(ft[1], rfft_r.imag.sum().item(), 1e-4, "rfft.imag")
    _assert_close(ft[2], fft_r.angle().abs().sum().item(), 1e-4, "fft.angle")
    _assert_close(ft[3], fft_r.conj().imag.sum().item(), 1e-4, "fft.conj.imag")
    assert ft[4] < 1e-4 and ft[5] < 1e-4 and ft[6] < 1e-4 and ft[7] < 1e-4 and ft[8] == 1.0, ft
    _assert_close(ft[9], freq_r, 1e-4, "fftfreq")
    _assert_close(ft[10], rfreq_r, 1e-4, "rfftfreq")
    print("  [PASS] full tensor ops (slice/scatter/gather/einsum/math/in-place/I/O/2nd-order autograd), linalg, fft")


def test_optims_schedulers_and_amp(still, tmp):
    optimizer_refs = {}
    x = torch.ones(2, 4)
    for name, optimizer, lr in (
        ("rmsprop", torch.optim.RMSprop, 0.05),
        ("adagrad", torch.optim.Adagrad, 0.1),
    ):
        model = nn.Linear(4, 1, bias=False)
        # At this starting weight, the first update overshoots the minimum.
        nn.init.constant_(model.weight, 0.025)
        opt = optimizer(model.parameters(), lr=lr)
        losses = []
        for _ in range(2):
            opt.zero_grad()
            loss = model(x).pow(2).sum()
            losses.append(loss.item())
            loss.backward()
            opt.step()
        optimizer_refs[name] = (losses, model.weight.detach().flatten().tolist())

    # Compute PyTorch reference LR schedule curves
    def _ref_lrs(factory, steps):
        m = nn.Linear(2, 2)
        o = torch.optim.SGD(m.parameters(), lr=0.1)
        s = factory(o)
        out = []
        for _ in range(steps):
            s.step()
            out.append(o.param_groups[0]["lr"])
        return out

    step_ref = _ref_lrs(lambda o: torch.optim.lr_scheduler.StepLR(o, step_size=2, gamma=0.5), 4)[-1]
    ms_ref = _ref_lrs(lambda o: torch.optim.lr_scheduler.MultiStepLR(o, milestones=[1, 3], gamma=0.5), 3)[-1]
    exp_ref = _ref_lrs(lambda o: torch.optim.lr_scheduler.ExponentialLR(o, gamma=0.8), 3)[-1]
    cos_ref = _ref_lrs(lambda o: torch.optim.lr_scheduler.CosineAnnealingLR(o, T_max=4, eta_min=0.01), 2)[-1]
    lin_ref = _ref_lrs(lambda o: torch.optim.lr_scheduler.LinearLR(o, start_factor=0.5, end_factor=1.0, total_iters=2), 2)[-1]

    code = """
import torch;
import torch.nn as nn;
import torch.optim as optim;
import torch.optim.lr_scheduler as sched;
import torch.amp as amp;

fn i32 main() {
    auto m1 = nn.Linear(4, 1, bias: false);
    auto m2 = nn.Linear(4, 1, bias: false);
    auto m3 = nn.Linear(4, 1);
    nn.init.constant_(m1.weight, 0.025);
    nn.init.constant_(m2.weight, 0.025);
    auto x = torch.ones(2, 4);
    auto opt_r = optim.RMSprop(m1, lr: 0.05);
    auto opt_a = optim.Adagrad(m2, lr: 0.1);
    auto opt_l = optim.LBFGS(m3, lr: 0.1, max_iter: 4);
    auto l0r = opt_r.step { m1(x).pow(2.0).sum() }.item();
    auto l1r = opt_r.step { m1(x).pow(2.0).sum() }.item();
    auto l0a = opt_a.step { m2(x).pow(2.0).sum() }.item();
    auto l1a = opt_a.step { m2(x).pow(2.0).sum() }.item();
    println("rmsprop_loss={l0r},{l1r}");
    println("adagrad_loss={l0a},{l1a}");
    for (i in 0..4) {
        println("rmsprop_weight_{i}={m1.weight[0][i].item()}");
        println("adagrad_weight_{i}={m2.weight[0][i].item()}");
    }
    opt_l.set_lr(0.02);
    println("lbfgs_lr={opt_l.get_lr()}");

    auto s1 = sched.StepLR(optim.SGD(nn.Linear(2, 2), lr: 0.1), step_size: 2, gamma: 0.5);
    s1.step(); s1.step(); s1.step(); s1.step();
    auto s2 = sched.MultiStepLR(optim.SGD(nn.Linear(2, 2), lr: 0.1), milestones: [1, 3], gamma: 0.5);
    s2.step(); s2.step(); s2.step();
    auto s3 = sched.ExponentialLR(optim.SGD(nn.Linear(2, 2), lr: 0.1), gamma: 0.8);
    s3.step(); s3.step(); s3.step();
    auto s4 = sched.CosineAnnealingLR(optim.SGD(nn.Linear(2, 2), lr: 0.1), T_max: 4, eta_min: 0.01);
    s4.step(); s4.step();
    auto s5 = sched.LinearLR(optim.SGD(nn.Linear(2, 2), lr: 0.1), start_factor: 0.5, end_factor: 1.0, total_iters: 2);
    s5.step(); s5.step();
    auto s6 = sched.ReduceLROnPlateau(optim.SGD(nn.Linear(2, 2), lr: 0.1), factor: 0.5, patience: 1, min_lr: 0.01);
    s6.step(1.0); s6.step(1.0); s6.step(1.0);
    println("lr={s1.get_last_lr()},{s2.get_last_lr()},{s3.get_last_lr()},{s4.get_last_lr()},{s5.get_last_lr()},{s6.get_last_lr()}");

    // AMP GradScaler: real growth + real inf backoff preventing weight corruption!
    auto am = nn.Linear(2, 1, bias: false);
    nn.init.ones_(am.weight);
    auto aopt = optim.SGD(am, lr: 0.1);
    auto gs = amp.GradScaler(init_scale: 16.0, growth_factor: 2.0, backoff_factor: 0.5, growth_interval: 1);
    aopt.zero_grad();
    auto sl = gs.scale(am(torch.ones(1, 2)).sum());
    sl.backward();
    gs.unscale_(aopt);
    gs.step(aopt);
    gs.update();
    auto sc_grown = gs.get_scale();
    auto w_ok = am.weight[0][0].item();

    // Inject huge overflow loss so backward produces Inf in scale -> GradScaler MUST skip step and back off!
    aopt.zero_grad();
    auto inf_loss = gs.scale(am(torch.full([1, 2], 1e38)).sum());
    inf_loss.backward();
    gs.step(aopt);
    gs.update();
    auto sc_back = gs.get_scale();
    auto w_after_inf = am.weight[0][0].item();
    println("amp={sc_grown},{sc_back},{w_ok},{w_after_inf}");
    return 0;
}
"""
    out = _compile_and_run(still, code, tmp, "pt_full_opt_sched_amp")
    kv = _kv(out)
    for name, (losses, weights) in optimizer_refs.items():
        loss0, loss1 = map(float, kv[f"{name}_loss"].split(","))
        _assert_close(loss0, losses[0], 1e-5, f"{name} initial loss")
        _assert_close(loss1, losses[1], 1e-5, f"{name} loss after one step")
        for i, weight in enumerate(weights):
            _assert_close(kv[f"{name}_weight_{i}"], weight, 1e-6, f"{name} final weight {i}")
    _assert_close(kv["lbfgs_lr"], 0.02, 1e-6, "LBFGS learning rate")
    lrs = list(map(float, kv["lr"].split(",")))
    for g, r, nm in zip(lrs, [step_ref, ms_ref, exp_ref, cos_ref, lin_ref, 0.05],
                        ["StepLR", "MultiStepLR", "ExpLR", "Cosine", "Linear", "Plateau"]):
        _assert_close(g, r, 1e-6, nm)
    sc_g, sc_b, w_ok, w_inf = map(float, kv["amp"].split(","))
    assert abs(sc_g - 32.0) < 1e-6 and abs(sc_b - 16.0) < 1e-6, kv["amp"]
    assert abs(w_ok - 0.9) < 1e-5 and abs(w_inf - w_ok) < 1e-6, f"GradScaler failed to skip inf step: {kv['amp']}"
    print("  [PASS] RMSprop/Adagrad/LBFGS, all 6 LR schedulers (exact match), AMP GradScaler (growth + inf backoff)")


def run_all_full_tests(still, tmp):
    test_norms_convs_and_safetensors(still, tmp)
    test_pool_pad_shape_dropout_seq(still, tmp)
    test_seq_transformer_bilinear_embedbag(still, tmp)
    test_activations_losses_init_clip(still, tmp)
    test_tensor_ops_linalg_fft_io(still, tmp)
    test_optims_schedulers_and_amp(still, tmp)
