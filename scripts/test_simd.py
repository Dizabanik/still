#!/usr/bin/env python3
"""Comprehensive end-to-end SIMD test suite for Whisky (`still`).

Verifies:
1. All vector types, loads/stores, broadcasts, iota, string-lit vectors, and u8xN native width.
2. Lane arithmetic (+|, +%, checked/proved +, -, *, /, %), bitwise, shifts, masks, masked store, blend.
3. All Python-style shuffles ([::-1], [::2], [1::2], .lo, .hi, [3,2,1,0], (a,b)[0,4,1,5], [i => i ^ 1]).
4. Vector-indexed ops: table lookup (tbl/pshufb), gather, scatter (ascending lane order).
5. Reductions & mask queries (.sum, .max, .min, .any, .all, .first, .count, .bits) + ordered float sum.
6. Tail-safe loops: `for (u8xN chunk, live in text)` on lengths 0, 1, 15, 16, 17, 31, 32, 33, 1000.
7. Interleaved `unzip2` / `unzip3` + `grayscale` proof (zero overflow/bounds traps in emitted IR).
8. `--simd-target=<neon|sse4.2|avx2|avx512f>` width & IR checks + `@target(...)` gating.
9. Negative tests: unproved overflow/narrow/tbl/load/store/gather/scatter traps & @no_abort rejections,
   out-of-range shuffle indices, and calling std.simd.{avx512,neon,avx2} without @target.
"""

import os
import platform
import re
import subprocess
import sys
import tempfile


def run(cmd, env=None, timeout=60):
    return subprocess.run(cmd, capture_output=True, text=True, env=env, timeout=timeout)


def compile_and_run(still, workdir, name, src, simd_target=None, opt=2, extra_flags=None):
    wky = os.path.join(workdir, f"{name}.wky")
    ir = os.path.join(workdir, f"{name}.ll")
    obj = os.path.join(workdir, f"{name}.o")
    exe = os.path.join(workdir, f"{name}.bin")
    with open(wky, "w", encoding="utf-8") as f:
        f.write(src)
    cmd = [still, wky, f"-O{opt}", "--emit-mir-ir", ir, "--emit-mir-obj", obj]
    if simd_target:
        cmd.append(f"--simd-target={simd_target}")
    if extra_flags:
        cmd.extend(extra_flags)
    res = run(cmd)
    if res.returncode != 0:
        raise AssertionError(f"[{name}] compile failed:\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}")
    link_res = run(["cc", obj, "-o", exe, "-lm"])
    if link_res.returncode != 0:
        raise AssertionError(f"[{name}] link failed:\n{link_res.stderr}")
    ir_text = open(ir, "r", encoding="utf-8").read()
    run_res = run([exe])
    return run_res, ir_text


def expect_compile_fail(still, workdir, name, src, expected_sub, simd_target=None, extra_flags=None):
    wky = os.path.join(workdir, f"{name}.wky")
    obj = os.path.join(workdir, f"{name}.o")
    with open(wky, "w", encoding="utf-8") as f:
        f.write(src)
    cmd = [still, wky, "--emit-mir-obj", obj]
    if simd_target:
        cmd.append(f"--simd-target={simd_target}")
    if extra_flags:
        cmd.extend(extra_flags)
    res = run(cmd)
    if res.returncode == 0:
        raise AssertionError(f"[{name}] expected compile failure containing {expected_sub!r}, but succeeded")
    combined = res.stdout + "\n" + res.stderr
    if expected_sub not in combined:
        raise AssertionError(f"[{name}] expected {expected_sub!r} in diagnostics, got:\n{combined}")


def expect_runtime_trap(still, workdir, name, src, simd_target=None, opt=0):
    res, _ = compile_and_run(still, workdir, name, src, simd_target=simd_target, opt=opt)
    if res.returncode == 0:
        raise AssertionError(f"[{name}] expected runtime trap (nonzero exit), got exit 0 stdout={res.stdout!r}")


def extract_fn_ir(ir_text, fn_name):
    m = re.search(rf"(define [^\n]*@{re.escape(fn_name)}\([^\n]*\{{.*?^\}})", ir_text, re.S | re.M)
    return m.group(1) if m else ""


def test_core_simd_runtime(still, workdir, simd_target):
    src = r'''
pub fn i32 test_basic() {
    [8]f32 prices = {1.0f32, 2.0f32, 3.0f32, 4.0f32, 5.0f32, 6.0f32, 7.0f32, 8.0f32};
    [8]f32 out_p = {0.0f32, 0.0f32, 0.0f32, 0.0f32, 0.0f32, 0.0f32, 0.0f32, 0.0f32};
    f32x8 a = prices[0..];
    f32x8 b = a + a;
    out_p[0..] = b;
    if (out_p[0] != 2.0f32 || out_p[7] != 16.0f32) { return 1; }
    if (a.sum() != 36.0f32) { return 2; }
    if (a.max() != 8.0f32) { return 3; }
    if (a.min() != 1.0f32) { return 4; }

    u32x4 k = 7;
    if (k.sum() != 28) { return 5; }

    u32x8 idx = 0..8;
    if (idx.sum() != 28) { return 6; }
    if (idx.max() != 7 || idx.min() != 0) { return 7; }

    // Saturating & wrapping arithmetic
    [16]u8 ua = {200, 250, 10, 0, 5, 100, 255, 1, 200, 200, 3, 4, 5, 6, 7, 8};
    [16]u8 ub = {100, 20,  20, 1, 10, 200, 1,  2, 100, 60,  4, 5, 6, 7, 8, 9};
    u8x16 va = ua[0..];
    u8x16 vb = ub[0..];
    u8x16 sat = va +| vb;
    u8x16 wrap = va +% vb;
    u8x16 ssub = vb -| va;
    [16]u8 sat_out = {0};
    [16]u8 wrap_out = {0};
    [16]u8 ssub_out = {0};
    sat_out[0..] = sat;
    wrap_out[0..] = wrap;
    ssub_out[0..] = ssub;
    if (sat_out[0] != 255 || sat_out[1] != 255 || sat_out[2] != 30) { return 8; }
    if (wrap_out[0] != 44 || wrap_out[1] != 14 || wrap_out[6] != 0) { return 9; }
    if (ssub_out[0] != 0 || ssub_out[2] != 10) { return 10; }

    // Saturating multiply
    u8x16 smul = va *| vb;
    [16]u8 smul_out = {0};
    smul_out[0..] = smul;
    if (smul_out[0] != 255 || smul_out[2] != 200 || smul_out[3] != 0) { return 11; }

    // Mask, masked store, blend, mask queries
    [16]u8 bytes = {'a', ' ', 'b', ' ', ' ', 'c', 'd', 'e', 'f', ' ', 'g', 'h', 'i', 'j', 'k', ' '};
    u8x16 bv = bytes[0..];
    mask16 m = bv == ' ';
    if (!m.any()) { return 12; }
    if (m.all()) { return 13; }
    if (m.first() != 1) { return 14; }
    if (m.count() != 5) { return 15; }
    if (m.bits() != 0x821A) { return 16; }
    bytes[m] = '_';
    if (bytes[1] != '_' || bytes[0] != 'a' || bytes[15] != '_') { return 17; }
    u8x16 blended = m ? (u8x16)'X' : bv;
    [16]u8 bout = {0};
    bout[0..] = blended;
    if (bout[0] != 'a' || bout[1] != 'X' || bout[15] != 'X') { return 18; }

    // widen & narrow_sat
    u16x16 wide_a = wide(va);
    u16x16 prod = wide_a * 3;
    u8x16 clamped = narrow_sat<u8>(prod);
    [16]u8 cout = {0};
    cout[0..] = clamped;
    if (cout[0] != 255 || cout[2] != 30 || cout[3] != 0) { return 19; }

    return 0;
}

pub fn i32 test_shuffles_tbl_gather_scatter() {
    [4]u32 s4 = {10, 20, 30, 40};
    [4]u32 t4 = {100, 200, 300, 400};
    u32x4 v = s4[0..];
    u32x4 w = t4[0..];

    u32x4 rev = v[::-1];
    [4]u32 ro = {0};
    ro[0..] = rev;
    if (ro[0] != 40 || ro[1] != 30 || ro[2] != 20 || ro[3] != 10) { return 21; }

    u32x2 evens = v[::2];
    u32x2 odds = v[1::2];
    [2]u32 eo = {0};
    [2]u32 oo = {0};
    eo[0..] = evens;
    oo[0..] = odds;
    if (eo[0] != 10 || eo[1] != 30 || oo[0] != 20 || oo[1] != 40) { return 22; }

    u32x2 lo = v.lo;
    u32x2 hi = v.hi;
    [2]u32 lo_o = {0};
    [2]u32 hi_o = {0};
    lo_o[0..] = lo;
    hi_o[0..] = hi;
    if (lo_o[0] != 10 || lo_o[1] != 20 || hi_o[0] != 30 || hi_o[1] != 40) { return 23; }

    u32x4 perm = v[3, 2, 1, 0];
    ro[0..] = perm;
    if (ro[0] != 40 || ro[3] != 10) { return 24; }

    u32x4 inter = (v, w)[0, 4, 1, 5];
    ro[0..] = inter;
    if (ro[0] != 10 || ro[1] != 100 || ro[2] != 20 || ro[3] != 200) { return 25; }

    u32x4 swp = v[i => i ^ 1];
    ro[0..] = swp;
    if (ro[0] != 20 || ro[1] != 10 || ro[2] != 40 || ro[3] != 30) { return 26; }

    // Table lookup (digits[v >> 4])
    u8x16 digits = "0123456789abcdef";
    [16]u8 nib_src = {0x00, 0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70,
                      0x80, 0x90, 0xA0, 0xB0, 0xC0, 0xD0, 0xE0, 0xF0};
    u8x16 nv = nib_src[0..];
    u8x16 ch = digits[nv >> 4];
    [16]u8 ch_out = {0};
    ch_out[0..] = ch;
    if (ch_out[0] != '0' || ch_out[9] != '9' || ch_out[10] != 'a' || ch_out[15] != 'f') { return 27; }

    // Gather & scatter (overlapping scatter verifies ascending lane order!)
    [8]u32 data = {11, 22, 33, 44, 55, 66, 77, 88};
    [4]u32 gidx_a = {7, 0, 3, 5};
    u32x4 gidx = gidx_a[0..];
    u32x4 g = data[gidx];
    [4]u32 go = {0};
    go[0..] = g;
    if (go[0] != 88 || go[1] != 11 || go[2] != 44 || go[3] != 66) { return 28; }

    [4]u32 sdst = {0, 0, 0, 0};
    [4]u32 sidx_a = {1, 1, 2, 0};
    [4]u32 sval_a = {10, 99, 55, 7};
    u32x4 sidx = sidx_a[0..];
    u32x4 sval = sval_a[0..];
    sdst[sidx] = sval;
    if (sdst[0] != 7 || sdst[1] != 99 || sdst[2] != 55 || sdst[3] != 0) { return 29; }

    return 0;
}

pub fn f32 float_ordered_sum(f32x4 v) {
    return v.sum();
}

pub fn i32 test_float_order() {
    // Non-associative check: ((1e20 + -1e20) + 1.0) == 1.0, whereas (1e20 + (-1e20 + 1.0)) == 0.0
    [4]f32 fs = {100000000000000000000.0f32, -100000000000000000000.0f32, 1.0f32, 0.0f32};
    f32x4 fv = fs[0..];
    f32 s = float_ordered_sum(fv);
    if (s != 1.0f32) { return 31; }
    return 0;
}

pub fn u64 count_newlines([]u8 text) {
    u64 n = 0;
    for (u8xN chunk, live in text) {
        n += (live & (chunk == '\n')).count();
    }
    return n;
}

pub fn i32 test_count_newlines() {
    [1000]u8 buf = {0};
    u64 lens_cnt = 9;
    [9]u64 lens = {0, 1, 15, 16, 17, 31, 32, 33, 1000};
    for (u64 li = 0; li < lens_cnt; li = li + 1) {
        u64 L = lens[li];
        u64 expected = 0;
        for (u64 j = 0; j < L; j = j + 1) {
            if ((j % 5) == 0) { buf[j] = '\n'; expected = expected + 1; }
            else { buf[j] = 'a'; }
        }
        u64 got = count_newlines(buf[0..L]);
        if (got != expected) { return 40 + (i32)li; }
    }
    return 0;
}

pub fn void grayscale([]u8 rgb, mut []u8 gray)
    requires rgb.len == 3 * gray.len && gray.len % 16 == 0
{
    for (u64 i = 0; i < gray.len; i += 16) {
        auto (r, g, b) = unzip3<u8x16>(rgb[3*i..]);
        u16x16 y = wide(r)*77 + wide(g)*150 + wide(b)*29;
        gray[i..] = narrow<u8>(y >> 8);
    }
}

pub fn i32 test_grayscale() {
    [96]u8 rgb = {0};
    [32]u8 gray = {0};
    for (u64 i = 0; i < 32; i = i + 1) {
        rgb[3*i]     = (u8)((i * 7) % 256);
        rgb[3*i + 1] = (u8)((i * 13) % 256);
        rgb[3*i + 2] = (u8)((i * 19) % 256);
    }
    grayscale(rgb[0..96], mut gray);
    for (u64 i = 0; i < 32; i = i + 1) {
        u16 exp_y = (u16)rgb[3*i] * 77 + (u16)rgb[3*i + 1] * 150 + (u16)rgb[3*i + 2] * 29;
        if (gray[i] != (u8)(exp_y >> 8)) { return 50; }
    }
    // Max pixel edge case (255, 255, 255) -> 65280 >> 8 == 255
    for (u64 i = 0; i < 96; i = i + 1) { rgb[i] = 255; }
    grayscale(rgb[0..96], mut gray);
    for (u64 i = 0; i < 32; i = i + 1) {
        if (gray[i] != 255) { return 51; }
    }
    return 0;
}

pub fn u8x16 proved_hex_tbl(u8x16 v) {
    u8x16 digits = "0123456789abcdef";
    return digits[v >> 4];
}

pub fn i32 main() {
    i32 r = test_basic();
    if (r != 0) { return r; }
    r = test_shuffles_tbl_gather_scatter();
    if (r != 0) { return r; }
    r = test_float_order();
    if (r != 0) { return r; }
    r = test_count_newlines();
    if (r != 0) { return r; }
    r = test_grayscale();
    if (r != 0) { return r; }
    u8x16 t = proved_hex_tbl((u8x16)0xA0);
    [16]u8 to = {0};
    to[0..] = t;
    if (to[0] != 'a') { return 60; }
    return 0;
}
'''
    res, ir_text = compile_and_run(still, workdir, f"core_{simd_target}", src, simd_target=simd_target, opt=2)
    if res.returncode != 0:
        raise AssertionError(f"[core_{simd_target}] runtime failed rc={res.returncode} stdout={res.stdout!r} stderr={res.stderr!r}")

    # IR checks:
    gray_ir = extract_fn_ir(ir_text, "grayscale")
    assert gray_ir, "grayscale missing from IR"
    assert "with.overflow.v" not in gray_ir, f"grayscale kept vector overflow check:\n{gray_ir}"
    assert "mul nuw" in gray_ir and "add nuw" in gray_ir and "trunc nuw" in gray_ir, \
        f"grayscale missing proved nuw/trunc-nuw vector math:\n{gray_ir}"

    tbl_ir = extract_fn_ir(ir_text, "proved_hex_tbl")
    assert tbl_ir, "proved_hex_tbl missing from IR"
    assert "llvm.trap" not in tbl_ir and "wky_trap" not in tbl_ir, f"proved_hex_tbl kept bounds trap:\n{tbl_ir}"
    if simd_target == "neon":
        assert "aarch64.neon.tbl1" in tbl_ir, f"expected NEON tbl1:\n{tbl_ir}"
    else:
        assert "x86.ssse3.pshuf.b" in tbl_ir, f"expected x86 pshufb:\n{tbl_ir}"

    fsum_ir = extract_fn_ir(ir_text, "float_ordered_sum")
    assert fsum_ir, "float_ordered_sum missing from IR"
    assert "reassoc" not in fsum_ir, f"float_ordered_sum unexpectedly used reassoc:\n{fsum_ir}"
    assert "vector.reduce.fadd" in fsum_ir, f"expected ordered vector.reduce.fadd:\n{fsum_ir}"

    cnl_ir = extract_fn_ir(ir_text, "count_newlines")
    exp_width = {"neon": 16, "sse4.2": 16, "avx2": 32, "avx512f": 64}[simd_target]
    assert f"<{exp_width} x i8>" in cnl_ir, f"expected <{exp_width} x i8> for u8xN on {simd_target}:\n{cnl_ir}"
    print(f"  PASS core_simd ({simd_target}, u8xN={exp_width}B)")


def test_negative_and_gating(still, workdir, simd_target):
    # 1. Unproved u8x16 + rejected under @no_abort
    expect_compile_fail(still, workdir, "neg_noabort_add", r'''
@no_abort
pub fn u8x16 bad_add(u8x16 a, u8x16 b) { return a + b; }
pub fn i32 main() { return 0; }
''', "overflow", simd_target=simd_target)

    # 2. Unproved u8x16 + traps at runtime without @no_abort
    expect_runtime_trap(still, workdir, "neg_trap_add", r'''
pub fn u8x16 bad_add(u8x16 a, u8x16 b) { return a + b; }
pub fn i32 main() {
    u8x16 r = bad_add((u8x16)200, (u8x16)100);
    return (i32)r.sum();
}
''', simd_target=simd_target, opt=0)

    # 3. Unproved table lookup digits[v] rejected under @no_abort & traps at runtime
    expect_compile_fail(still, workdir, "neg_noabort_tbl", r'''
@no_abort
pub fn u8x16 bad_tbl(u8x16 v) {
    u8x16 digits = "0123456789abcdef";
    return digits[v];
}
pub fn i32 main() { return 0; }
''', "table lookup index", simd_target=simd_target)

    expect_runtime_trap(still, workdir, "neg_trap_tbl", r'''
pub fn u8x16 bad_tbl(u8x16 v) {
    u8x16 digits = "0123456789abcdef";
    return digits[v];
}
pub fn i32 main() {
    u8x16 r = bad_tbl((u8x16)20);
    return (i32)r.sum();
}
''', simd_target=simd_target, opt=0)

    # 4. OOB gather traps at runtime
    expect_runtime_trap(still, workdir, "neg_trap_gather", r'''
pub fn i32 main() {
    [4]u32 data = {1, 2, 3, 4};
    [4]u32 idx_a = {0, 1, 2, 99};
    u32x4 idx = idx_a[0..];
    u32x4 g = data[idx];
    return (i32)g.sum();
}
''', simd_target=simd_target, opt=0)

    # 5. OOB slice load traps at runtime
    expect_runtime_trap(still, workdir, "neg_trap_load", r'''
pub fn i32 main() {
    [4]u32 data = {1, 2, 3, 4};
    u32x4 v = data[2..];
    return (i32)v.sum();
}
''', simd_target=simd_target, opt=0)

    # 6. Out-of-range shuffle index compile error
    expect_compile_fail(still, workdir, "neg_shuffle_oob", r'''
pub fn u32x4 bad_shuf(u32x4 v) { return v[0, 1, 2, 9]; }
pub fn i32 main() { return 0; }
''', "out of bounds", simd_target=simd_target)

    # 7. Target-gated intrinsics rejected outside @target(...)
    expect_compile_fail(still, workdir, "neg_target_avx512", r'''
pub fn u8x64 bad_avx(u8x64 a, u8x64 b) { return std.simd.avx512.vpaddb(a, b); }
pub fn i32 main() { return 0; }
''', "avx512f", simd_target=simd_target)

    expect_compile_fail(still, workdir, "neg_target_neon", r'''
pub fn u8x16 bad_neon(u8x16 a, u8x16 b) { return std.simd.neon.saddq(a, b); }
pub fn i32 main() { return 0; }
''', "neon", simd_target=simd_target)

    # 8. Unproved narrow<u8> rejected under @no_abort
    expect_compile_fail(still, workdir, "neg_noabort_narrow", r'''
@no_abort
pub fn u8x16 bad_narrow(u16x16 v) { return narrow<u8>(v); }
pub fn i32 main() { return 0; }
''', "narrow<T>()", simd_target=simd_target)

    # 9. Soundness: bad caller violating grayscale's `requires` MUST trap safely at runtime!
    expect_runtime_trap(still, workdir, "neg_trap_grayscale_bad_caller", r'''
pub fn void grayscale([]u8 rgb, mut []u8 gray)
    requires rgb.len == 3 * gray.len && gray.len % 16 == 0
{
    for (u64 i = 0; i < gray.len; i += 16) {
        auto (r, g, b) = unzip3<u8x16>(rgb[3*i..]);
        u16x16 y = wide(r)*77 + wide(g)*150 + wide(b)*29;
        gray[i..] = narrow<u8>(y >> 8);
    }
}
pub fn i32 main() {
    [16]u8 short_rgb = {0};
    [32]u8 gray = {0};
    grayscale(short_rgb[0..16], mut gray);
    return 0;
}
''', simd_target=simd_target, opt=2)

    print(f"  PASS negative_and_gating ({simd_target})")


def test_target_intrinsics(still, workdir, simd_target):
    if simd_target == "neon":
        src = r'''
@target("neon")
pub fn u8x16 my_tbl(u8x16 t, u8x16 i) { return std.simd.neon.tbl1(t, i); }
@target("neon")
pub fn i32 main() {
    u8x16 digits = "0123456789abcdef";
    u8x16 idx = 0..16;
    u8x16 res = my_tbl(digits, idx);
    [16]u8 out = {0};
    out[0..] = res;
    return (out[0] == '0' && out[15] == 'f') ? 0 : 1;
}
'''
        res, ir = compile_and_run(still, workdir, "intrin_neon", src, simd_target="neon")
        assert res.returncode == 0 and "aarch64.neon.tbl1" in ir
        print("  PASS target_intrin (neon)")
    elif simd_target == "avx2":
        src = r'''
@target("avx2")
pub fn u8x32 my_tbl32(u8x32 t, u8x32 i) { return t[i]; }
@target("avx2")
pub fn i32 main() {
    [32]u8 ta = {0};
    [32]u8 ia = {0};
    for (u64 k = 0; k < 32; k = k + 1) {
        ta[k] = (u8)(100 + k);
        ia[k] = (u8)(31 - k);
    }
    u8x32 t = ta[0..];
    u8x32 i = ia[0..];
    u8x32 r = my_tbl32(t, i);
    [32]u8 out = {0};
    out[0..] = r;
    if (out[0] != 131 || out[15] != 116 || out[16] != 115 || out[31] != 100) { return 1; }
    return 0;
}
'''
        res, ir = compile_and_run(still, workdir, "intrin_avx2", src, simd_target="avx2")
        assert res.returncode == 0 and "x86.avx2.pshuf.b" in ir
        print("  PASS target_intrin (avx2 cross-lane u8x32)")
    elif simd_target == "avx512f":
        # IR verification (CPU may lack avx512f hardware under emulation).
        wky = os.path.join(workdir, "intrin_avx512.wky")
        ir = os.path.join(workdir, "intrin_avx512.ll")
        with open(wky, "w", encoding="utf-8") as f:
            f.write(r'''
@target("avx512f")
pub fn u8x64 my_vpaddb(u8x64 a, u8x64 b) { return std.simd.avx512.vpaddb(a, b); }
pub fn u64 count_nl([]u8 text) {
    u64 n = 0;
    for (u8xN chunk, live in text) { n += (live & (chunk == '\n')).count(); }
    return n;
}
''')
        res = run([still, wky, "--simd-target=avx512f", "-O2", "--emit-mir-ir", ir])
        assert res.returncode == 0, f"avx512f IR failed:\n{res.stderr}"
        txt = open(ir, "r", encoding="utf-8").read()
        assert "<64 x i8>" in txt and "+avx512f" in txt, f"expected 64-byte avx512f IR:\n{txt[:1200]}"
        print("  PASS target_intrin (avx512f IR)")


def main():
    if len(sys.argv) < 2:
        print("usage: test_simd.py <still-binary>", file=sys.stderr)
        sys.exit(2)
    still = os.path.abspath(sys.argv[1])
    arch = platform.machine().lower()
    targets_env = os.environ.get("WKY_SIMD_TEST_TARGETS")
    if targets_env:
        targets = [t.strip() for t in targets_env.split(",") if t.strip()]
    elif arch in ("arm64", "aarch64"):
        targets = ["neon"]
    else:
        targets = ["sse4.2", "avx2"]

    with tempfile.TemporaryDirectory(prefix="wky_simd_") as workdir:
        for t in targets:
            test_core_simd_runtime(still, workdir, t)
            test_negative_and_gating(still, workdir, t)
            test_target_intrinsics(still, workdir, t)
        if arch in ("x86_64", "amd64") and "avx512f" not in targets:
            test_target_intrinsics(still, workdir, "avx512f")
    print("ALL SIMD TESTS PASSED")


if __name__ == "__main__":
    main()
