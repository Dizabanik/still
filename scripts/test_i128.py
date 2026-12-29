#!/usr/bin/env python3
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

STILL = str(Path(sys.argv[1]).resolve()) if len(sys.argv) > 1 else "build-cmake/still"
ROOT = Path(__file__).resolve().parent.parent

INT128_MIN = -(1 << 127)
INT128_MAX = (1 << 127) - 1
UINT128_MAX = (1 << 128) - 1


def run(cmd, *, cwd=None, check=False, env=None):
    return subprocess.run(cmd, cwd=cwd, text=True, capture_output=True, check=check, env=env)


def build_and_run(tmp: Path, name: str, code: str, opt: str, extra_args=None):
    src = tmp / f"{name}.wky"
    exe = tmp / f"{name}_{opt.replace('-', '')}"
    src.write_text(code)
    cmd = [STILL, opt, str(src), "-o", str(exe)]
    if extra_args:
        cmd.extend(extra_args)
    r = run(cmd)
    if r.returncode != 0:
        raise AssertionError(f"compile failed ({name} {opt}):\nstdout:\n{r.stdout}\nstderr:\n{r.stderr}")
    return run([str(exe)])


def expect_trap(tmp: Path, name: str, code: str, opt: str, substr: str):
    r = build_and_run(tmp, name, code, opt)
    if r.returncode == 0:
        raise AssertionError(f"expected trap ({name} {opt}), got exit 0 stdout={r.stdout!r}")
    combined = r.stdout + r.stderr
    if substr and substr not in combined:
        raise AssertionError(f"expected trap containing {substr!r} ({name} {opt}), got rc={r.returncode} out={combined!r}")


def expect_compile_fail(tmp: Path, name: str, code: str, extra_args=None, substr: str = ""):
    src = tmp / f"{name}.wky"
    exe = tmp / f"{name}.bin"
    src.write_text(code)
    cmd = [STILL, "-O0", str(src), "-o", str(exe)]
    if extra_args:
        cmd.extend(extra_args)
    r = run(cmd)
    if r.returncode == 0:
        raise AssertionError(f"expected compile failure for {name}, but succeeded")
    if substr and substr not in (r.stdout + r.stderr):
        raise AssertionError(f"expected {substr!r} in failure output for {name}, got:\n{r.stdout}\n{r.stderr}")


def test_core_semantics(tmp: Path, opt: str):
    code = f"""
const u128 G_UMAX = {UINT128_MAX};
const i128 G_IMIN = {INT128_MIN};
const i128 G_IMAX = {INT128_MAX};
const u128 G_HEX  = 0x0123_4567_89ab_cdef_fedc_ba98_7654_3210;

@c_layout
struct CPair128 {{
    u8 tag;
    u128 a;
    i128 b;
}}

struct Box128 {{
    i128 lo;
    u128 hi;
}}

fn u128 widen_mul(u64 a, u64 b) {{
    return (u128)a * (u128)b;
}}

fn i128 sdiv_fn(i128 a, i128 b) {{
    return a / b;
}}

fn i128 smod_fn(i128 a, i128 b) {{
    return a % b;
}}

fn (u128, i128) make_pair(u128 x, i128 y) {{
    return (x, y);
}}

fn i32 main() {{
    // Literals (dec, hex, bin, oct, underscores) and const globals
    u128 umax = {UINT128_MAX};
    u128 uhex = 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff;
    u128 ubin = 0b1010_0101;
    u128 uoct = 0o777;
    i128 imin = {INT128_MIN};
    i128 imax = {INT128_MAX};
    if (umax != G_UMAX || umax != uhex) {{ return 1; }}
    if (imin != G_IMIN || imax != G_IMAX) {{ return 2; }}
    if (ubin != 165 || uoct != 511) {{ return 3; }}

    // Literal promotion in wrapping/checked ops
    u128 z = 0;
    if ((z -% 1) != umax) {{ return 4; }}
    if ((umax +% 1) != 0) {{ return 5; }}
    if ((umax *% 2) != (umax - 1)) {{ return 6; }}
    if ((imax +% 1) != imin) {{ return 7; }}
    if ((imin -% 1) != imax) {{ return 8; }}
    if ((imin *% -1) != imin) {{ return 9; }}

    // Saturating ops
    if ((umax +| 10) != umax) {{ return 10; }}
    if ((z -| 10) != 0) {{ return 11; }}
    if ((umax *| 2) != umax) {{ return 12; }}
    if ((imax +| 1) != imax) {{ return 13; }}
    if ((imin -| 1) != imin) {{ return 14; }}
    if ((imax *| 2) != imax) {{ return 15; }}
    if ((imax *| -2) != imin) {{ return 16; }}
    if ((imin *| -1) != imax) {{ return 17; }}

    // Widening 64x64 -> 128 multiply & div/mod
    u128 p = widen_mul(18446744073709551615, 18446744073709551615);
    u128 expected_p = ((u128)18446744073709551614 << 64) | 1;
    if (p != expected_p) {{ return 18; }}
    if ((p / 18446744073709551615) != 18446744073709551615) {{ return 19; }}
    if ((p % 18446744073709551615) != 0) {{ return 20; }}
    i128 q = sdiv_fn(-100000000000000000000000000000, 3);
    i128 r = smod_fn(-100000000000000000000000000000, 3);
    if (q * 3 + r != -100000000000000000000000000000) {{ return 21; }}
    if (r != -1) {{ return 22; }}

    // Shifts at boundaries 0, 63, 64, 127 & bitwise ops
    u128 one = 1;
    if ((one << 0) != 1) {{ return 23; }}
    if (((one << 64) >> 64) != 1) {{ return 24; }}
    if (((one << 127) >> 127) != 1) {{ return 25; }}
    if (((imin) >> 127) != -1) {{ return 26; }}
    if (((~z)) != umax) {{ return 27; }}
    if ((G_HEX ^ G_HEX) != 0) {{ return 28; }}
    if ((G_HEX & umax) != G_HEX) {{ return 29; }}
    if ((G_HEX | z) != G_HEX) {{ return 30; }}
    if (-(i128)42 != -42) {{ return 31; }}

    // Signed & unsigned comparisons
    if (!(imin < 0 && 0 < imax)) {{ return 32; }}
    if (!(umax > (u128)imax)) {{ return 33; }}
    if (!((u128)0 < (one << 64))) {{ return 34; }}

    // Casts (checked + lossy + float)
    i8 c_i8 = -5;
    if ((i128)c_i8 != -5) {{ return 35; }}
    u64 c_u64 = 18446744073709551615;
    u128 from_u64 = (u128)c_u64;
    if (from_u64 != 18446744073709551615) {{ return 36; }}
    if ((u64)from_u64 != c_u64) {{ return 37; }}
    i128 from_u64_s = (i128)c_u64;
    if (from_u64_s != 18446744073709551615) {{ return 38; }}
    if (lossy_i128(umax) != -1) {{ return 39; }}
    if (lossy_u128((i128)-1) != umax) {{ return 40; }}
    if (lossy_u64(G_HEX) != 0xfedcba9876543210) {{ return 41; }}
    f64 df = (f64)(one << 64);
    if (df != 18446744073709551616.0) {{ return 42; }}
    if ((u128)df != (one << 64)) {{ return 43; }}
    f64 nf = -18446744073709551616.0;
    if ((i128)nf != -(i128)(one << 64)) {{ return 44; }}
    f32 ff = 42.0;
    if ((u128)ff != 42 || (i128)ff != 42) {{ return 45; }}

    // Layout: sizeof, alignof, offsetof
    if (sizeof(i128) != 16 || sizeof(u128) != 16) {{ return 46; }}
    if (alignof(i128) != 16 || alignof(u128) != 16) {{ return 47; }}
    if (offsetof(CPair128, a) != 16 || offsetof(CPair128, b) != 32 || sizeof(CPair128) != 48) {{ return 48; }}

    // Aggregates: struct, tuple, option, result, vec, slice sort/compare/sum/min/max/dot
    Box128 bx = Box128{{ lo: imin, hi: umax }};
    if (bx.lo != imin || bx.hi != umax) {{ return 49; }}
    auto pr = make_pair(G_HEX, -99);
    if (pr.0 != G_HEX || pr.1 != -99) {{ return 50; }}
    option<u128> o1 = some(G_HEX);
    option<u128> o2 = none();
    if (o1 != some(G_HEX) || o1 == o2) {{ return 51; }}
    result<u128, i32> rs = ok(umax);
    match (rs) {{
        ok(v) => {{ if (v != umax) {{ return 52; }} }},
        err(e) => {{ return 53; }},
    }}
    vec<u128> vu = vec_new();
    vu.push(G_HEX);
    vu.push(umax);
    vu.push(0);
    if (vu.len != 3 || vu[0] != G_HEX || vu[1] != umax || vu[2] != 0) {{ return 54; }}

    [4]i128 sa = {{imax, imin, 0, -5}};
    sa[0..].sort();
    if (sa[0] != imin || sa[1] != -5 || sa[2] != 0 || sa[3] != imax) {{ return 55; }}
    [4]u128 su = {{umax, 0, one << 64, 7}};
    su[0..].sort();
    if (su[0] != 0 || su[1] != 7 || su[2] != (one << 64) || su[3] != umax) {{ return 56; }}
    if (sa[0..].min() != imin || sa[0..].max() != imax) {{ return 57; }}
    if (su[0..].min() != 0 || su[0..].max() != umax) {{ return 58; }}
    [2]u128 d1 = {{one << 63, 3}};
    [2]u128 d2 = {{2, 5}};
    if (d1[0..].sum() != ((one << 63) + 3)) {{ return 59; }}
    if (d1[0..].dot(d2[0..]) != ((one << 64) + 15)) {{ return 60; }}
    if (!su[0..].ct_eq(su[0..])) {{ return 61; }}
    if (su[0..].find(umax) != some((i64)3)) {{ return 62; }}
    if (su[0..].count(7) != 1) {{ return 63; }}

    // Printing formats
    println("{{z}}");
    println("{{umax}}");
    println("{{imin}}");
    println("{{imax}}");
    println("{{G_HEX:x}}");
    println("{{G_HEX:X}}");
    println("{{umax:041u}}");
    println("{{-42:06d}}");
    println("{{imin:041d}}");
    println("{{G_HEX}}");
    return 0;
}}
"""
    r = build_and_run(tmp, "core_i128", code, opt)
    if r.returncode != 0:
        raise AssertionError(f"core_i128 ({opt}) failed with rc={r.returncode}:\n{r.stdout}\n{r.stderr}")
    lines = r.stdout.strip().splitlines()
    expected = [
        "0",
        str(UINT128_MAX),
        str(INT128_MIN),
        str(INT128_MAX),
        "123456789abcdeffedcba9876543210",
        "123456789ABCDEFFEDCBA9876543210",
        str(UINT128_MAX).zfill(41),
        "-00042",
        "-" + str(1 << 127).zfill(40),
        str(0x0123456789abcdeffedcba9876543210),
    ]
    assert lines == expected, f"printing mismatch ({opt}):\ngot:      {lines}\nexpected: {expected}"
    print(f"PASS: core semantics + formatting ({opt})")


def test_traps(tmp: Path, opt: str):
    cases = [
        ("u128_add_ov", f"fn i32 main() {{ u128 a = {UINT128_MAX}; u128 b = 1; println(\"{{a + b}}\"); return 0; }}", "arithmetic overflow"),
        ("u128_sub_ov", "fn i32 main() { u128 a = 0; u128 b = 1; println(\"{a - b}\"); return 0; }", "arithmetic overflow"),
        ("u128_mul_ov", f"fn i32 main() {{ u128 a = {1 << 64}; u128 b = {1 << 64}; println(\"{{a * b}}\"); return 0; }}", "arithmetic overflow"),
        ("i128_add_ov", f"fn i32 main() {{ i128 a = {INT128_MAX}; i128 b = 1; println(\"{{a + b}}\"); return 0; }}", "arithmetic overflow"),
        ("i128_sub_ov", f"fn i32 main() {{ i128 a = {INT128_MIN}; i128 b = 1; println(\"{{a - b}}\"); return 0; }}", "arithmetic overflow"),
        ("i128_mul_ov", f"fn i32 main() {{ i128 a = {INT128_MAX}; i128 b = 2; println(\"{{a * b}}\"); return 0; }}", "arithmetic overflow"),
        ("i128_min_div_m1", f"fn i32 main() {{ i128 a = {INT128_MIN}; i128 b = -1; println(\"{{a / b}}\"); return 0; }}", "invalid integer division"),
        ("i128_min_mod_m1", f"fn i32 main() {{ i128 a = {INT128_MIN}; i128 b = -1; println(\"{{a % b}}\"); return 0; }}", "invalid integer division"),
        ("u128_div0", "fn i32 main() { u128 a = 9; u128 b = 0; println(\"{a / b}\"); return 0; }", "invalid integer division"),
        ("u128_shl128", "fn i32 main() { u128 a = 1; u128 s = 128; println(\"{a << s}\"); return 0; }", "shift count out of range"),
        ("u128_shl_hi", f"fn i32 main() {{ u128 a = 1; u128 s = {1 << 64}; println(\"{{a << s}}\"); return 0; }}", "shift count out of range"),
        ("cast_umax_i128", f"fn i32 main() {{ u128 a = {UINT128_MAX}; i128 b = (i128)a; println(\"{{b}}\"); return 0; }}", "numeric conversion out of range"),
        ("cast_m1_u128", "fn i32 main() { i128 a = -1; u128 b = (u128)a; println(\"{b}\"); return 0; }", "numeric conversion out of range"),
        ("cast_hi_u64", f"fn i32 main() {{ u128 a = {1 << 64}; u64 b = (u64)a; println(\"{{b}}\"); return 0; }}", "numeric conversion out of range"),
        ("cast_f64_ov_u128", "fn i32 main() { f64 x = 1e40; u128 b = (u128)x; println(\"{b}\"); return 0; }", "numeric conversion out of range"),
        ("cast_f64_neg_u128", "fn i32 main() { f64 x = -1.0; u128 b = (u128)x; println(\"{b}\"); return 0; }", "numeric conversion out of range"),
        ("cast_f64_ov_i128", "fn i32 main() { f64 x = -1e40; i128 b = (i128)x; println(\"{b}\"); return 0; }", "numeric conversion out of range"),
        ("cast_nan_i128", "fn i32 main() { f64 x = 0.0 / 0.0; i128 b = (i128)x; println(\"{b}\"); return 0; }", "numeric conversion out of range"),
    ]
    for name, code, msg in cases:
        expect_trap(tmp, name, code, opt, msg)
    print(f"PASS: {len(cases)} runtime trap checks ({opt})")


def test_c_abi(tmp: Path, opt: str):
    c_src = tmp / "helper128.c"
    c_obj = tmp / "helper128.o"
    c_src.write_text("""
#include <stddef.h>
#include <stdint.h>

struct CPair128 {
    uint8_t tag;
    unsigned __int128 a;
    __int128 b;
};

unsigned __int128 c_add_u128(unsigned __int128 a, unsigned __int128 b) {
    return a + b;
}

__int128 c_sub_i128(__int128 a, __int128 b) {
    return a - b;
}

unsigned __int128 c_mix_struct(struct CPair128 p) {
    if (sizeof(struct CPair128) != 48 || offsetof(struct CPair128, a) != 16 || offsetof(struct CPair128, b) != 32)
        return 0;
    return p.a ^ (unsigned __int128)p.b ^ (unsigned __int128)p.tag;
}
""")
    cc = shutil.which("cc") or shutil.which("clang") or shutil.which("gcc")
    if not cc:
        print("SKIP: C ABI test (no C compiler found)")
        return
    run([cc, "-c", "-O2", str(c_src), "-o", str(c_obj)], check=True)
    wky_code = f"""
@c_layout
struct CPair128 {{
    u8 tag;
    u128 a;
    i128 b;
}}

extern "c" fn u128 c_add_u128(u128 a, u128 b);
extern "c" fn i128 c_sub_i128(i128 a, i128 b);
extern "c" fn u128 c_mix_struct(CPair128 p);

fn i32 main() {{
    u128 a = ((u128)1 << 100) + 12345;
    u128 b = ((u128)1 << 100) + 67890;
    unsafe {{
        if (c_add_u128(a, b) != (((u128)1 << 101) + 80235)) {{ return 1; }}
        i128 s = c_sub_i128((i128)-10, (i128)1 << 90);
        if (s != (-((i128)1 << 90) - 10)) {{ return 2; }}
        CPair128 p = CPair128{{ tag: 9, a: a, b: (i128)-1 }};
        u128 expected = a ^ {UINT128_MAX} ^ 9;
        if (c_mix_struct(p) != expected) {{ return 3; }}
    }}
    return 0;
}}
"""
    r = build_and_run(tmp, "c_abi_i128", wky_code, opt, extra_args=["--link-object", str(c_obj)])
    assert r.returncode == 0, f"C ABI test ({opt}) failed rc={r.returncode}:\n{r.stdout}\n{r.stderr}"
    # Verify standalone -c --emit-obj + --emit-c-header embeds __wky_udiv128 cleanly.
    exp_src = tmp / f"exp128_{opt.replace('-', '')}.wky"
    exp_obj = tmp / f"exp128_{opt.replace('-', '')}.o"
    exp_hdr = tmp / f"exp128_{opt.replace('-', '')}.h"
    exp_c = tmp / f"use_exp128_{opt.replace('-', '')}.c"
    exp_exe = tmp / f"use_exp128_{opt.replace('-', '')}"
    exp_src.write_text("""
@c_abi pub fn u128 exp_u128(u128 a, u128 b) { return a / b; }
@c_abi pub fn i128 exp_i128(i128 a, i128 b) { return a % b; }
""")
    run([STILL, opt, "-c", "--emit-obj", str(exp_obj), "--emit-c-header", str(exp_hdr), str(exp_src)], check=True)
    hdr_txt = exp_hdr.read_text()
    assert "unsigned __int128 exp_u128(unsigned __int128" in hdr_txt, hdr_txt
    assert "__int128 exp_i128(__int128" in hdr_txt, hdr_txt
    exp_c.write_text(f"""
#include "{exp_hdr}"
int main(void) {{
    unsigned __int128 q = exp_u128((((unsigned __int128)1) << 100) + 7, 3);
    __int128 r = exp_i128(-((__int128)1 << 100) - 7, 3);
    return (q == (((((unsigned __int128)1) << 100) + 7) / 3) && r == -2) ? 0 : 1;
}}
""")
    run([cc, "-std=c11", "-Wall", "-Wextra", "-Werror", str(exp_c), str(exp_obj), "-lm", "-pthread", "-o", str(exp_exe)], check=True)
    rr = run([str(exp_exe)])
    assert rr.returncode == 0, f"header export roundtrip ({opt}) failed rc={rr.returncode}"
    print(f"PASS: C ABI __int128 / unsigned __int128 interop + header export ({opt})")


def test_mir_interp(tmp: Path):
    src = tmp / "interp128.wky"
    src.write_text(f"""
fn u64 hi_mul(u64 a, u64 b) {{
    u128 p = (u128)a * (u128)b;
    return (u64)(p >> 64);
}}

fn i64 sdiv_trap_test(i64 x) {{
    i128 a = {INT128_MIN};
    i128 b = (i128)x;
    return (i64)(a / b);
}}
""")
    r = run([STILL, "--interp-func", "hi_mul", "--interp-args", "18446744073709551615,18446744073709551615", str(src)])
    assert r.returncode == 0 and "18446744073709551614" in r.stdout, f"interp hi_mul failed: {r.returncode} {r.stdout!r} {r.stderr!r}"
    r2 = run([STILL, "--interp-func", "sdiv_trap_test", "--interp-args", "-1", str(src)])
    assert r2.returncode == 11, f"interp INT128_MIN / -1 expected rc=11, got {r2.returncode} {r2.stderr!r}"
    r3 = run([STILL, "--interp-func", "sdiv_trap_test", "--interp-args", "0", str(src)])
    assert r3.returncode == 12, f"interp INT128_MIN / 0 expected rc=12, got {r3.returncode} {r3.stderr!r}"
    print("PASS: mir_interp 128-bit arithmetic and trap parity")


def make_env():
    env = os.environ.copy()
    extra = [
        str(ROOT / "third_party" / "cvc5-bin" / "cvc5-macOS-arm64-static" / "bin"),
        str(ROOT / "third_party" / "cvc5-bin" / "cvc5-Linux-x86_64-static" / "bin"),
        str(ROOT / "third_party" / "ethos-bin"),
        str(ROOT / "build-cmake"),
    ]
    env["PATH"] = ":".join([p for p in extra if Path(p).is_dir()] + [env.get("PATH", "")])
    return env


def test_contracts(tmp: Path):
    env = make_env()
    if not shutil.which("z3", path=env["PATH"]):
        print("SKIP: Z3 contract verification tests (z3 not installed)")
        return
    ok_src = tmp / "ok_contract128.wky"
    ok_src.write_text(f"""
@no_abort
@requires(a < 100000000000000000000000000000 && b < 100000000000000000000000000000)
@ensures(return == a + b)
pub fn u128 add128_ok(u128 a, u128 b) {{
    return a + b;
}}

@no_abort
@requires(b != 0 && !(a == {INT128_MIN} && b == -1))
pub fn i128 sdiv128_ok(i128 a, i128 b) {{
    return a / b;
}}

@no_abort
pub fn u128 widen_mul_ok(u64 a, u64 b) {{
    return (u128)a * (u128)b;
}}
""")
    r = run([STILL, "--verify-contracts", "--no-vc-cache", str(ok_src)], env=env)
    assert r.returncode == 0, f"expected contract proof to pass:\n{r.stdout}\n{r.stderr}"
    if shutil.which("cvc5", path=env["PATH"]):
        rv = run([STILL, "--vir-check", "--no-vc-cache", str(ok_src)], env=env)
        assert rv.returncode == 0, f"expected --vir-check to pass:\n{rv.stdout}\n{rv.stderr}"
        vir_msg = " + Vir (cvc5/CPC)"
    else:
        vir_msg = " (cvc5 absent; --vir-check skipped)"

    expect_compile_fail(tmp, "bad_sdiv128", f"""
@no_abort
@requires(b != 0)
pub fn i128 bad_div(i128 a, i128 b) {{
    return a / b;
}}
""", extra_args=["--verify-contracts", "--no-vc-cache"])
    expect_compile_fail(tmp, "bad_add128", """
@no_abort
pub fn u128 bad_add(u128 a, u128 b) {
    return a + b;
}
""", extra_args=["--verify-contracts", "--no-vc-cache"])
    print(f"PASS: Z3{vir_msg} 128-bit contract proofs and counterexample rejections")


def test_negatives(tmp: Path):
    expect_compile_fail(tmp, "lit_ov", f"fn i32 main() {{ u128 x = {UINT128_MAX + 1}; println(\"{{x}}\"); return 0; }}",
                        substr="out of range")
    expect_compile_fail(tmp, "const_i128_ov", f"const i128 X = {INT128_MAX + 1}; fn i32 main() {{ return 0; }}",
                        substr="out of range")
    expect_compile_fail(tmp, "atomic_i128", "fn i32 main() { atomic<i128> a = atomic_new((i128)0); return 0; }")
    expect_compile_fail(tmp, "atomic_u128", "fn i32 main() { atomic<u128> a = atomic_new((u128)0); return 0; }")
    expect_compile_fail(tmp, "simd_i128", "fn i32 main() { i128x2 v = 0; return 0; }")
    expect_compile_fail(tmp, "simd_u128", "fn i32 main() { u128x2 v = 0; return 0; }")
    expect_compile_fail(tmp, "iter_sum_u128", "fn i32 main() { [2]u128 a = {1, 2}; auto s = a[0..].iter().sum(); println(\"{s}\"); return 0; }")
    print("PASS: negative compile checks")


def main():
    with tempfile.TemporaryDirectory(prefix="wky_i128_") as td:
        tmp = Path(td)
        for opt in ("-O0", "-O3"):
            test_core_semantics(tmp, opt)
            test_traps(tmp, opt)
            test_c_abi(tmp, opt)
        test_mir_interp(tmp)
        test_contracts(tmp)
        test_negatives(tmp)
    print("ALL i128/u128 tests passed!")


if __name__ == "__main__":
    main()
