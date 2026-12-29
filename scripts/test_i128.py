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


def test_atomics_128(tmp: Path, opt: str):
    code = f"""
@effects(sync)
fn i32 add_worker(atomic<u128> c) {{
    u128 step = ((u128)1 << 48) + 3;
    for (u64 i = 0; i < 2000; i += 1) {{
        c.fetch_add(step, memory_order.acq_rel);
    }}
    return 0;
}}

@effects(sync, blocking)
fn i32 waiter128(atomic<u128> flag, atomic<u32> ok) {{
    u128 expected = ((u128)1 << 100) + 1;
    flag.wait(expected, memory_order.acquire);
    u128 got = flag.load(memory_order.acquire);
    u128 want = ((u128)1 << 100) + 42;
    if (got == want) {{ ok.store((u32)1, memory_order.release); }}
    return 0;
}}

@effects(sync)
fn i32 notifier128(atomic<u128> flag) {{
    u128 next = ((u128)1 << 100) + 42;
    flag.store(next, memory_order.release);
    flag.notify_all();
    return 0;
}}

fn i32 main() {{
    u128 hi = (u128)1 << 80;
    atomic<u128> au = atomic_new(hi);
    if (!au.is_lock_free() || !au.is_always_lock_free()) {{ return 1; }}
    if (au.load(memory_order.acquire) != hi) {{ return 2; }}
    u128 old = au.fetch_add(((u128)1 << 64) + 7, memory_order.acq_rel);
    if (old != hi || au.load() != (hi + ((u128)1 << 64) + 7)) {{ return 3; }}
    if (au.fetch_sub(7, memory_order.acq_rel) != (hi + ((u128)1 << 64) + 7)) {{ return 4; }}
    if (au.fetch_or((u128)0x55, memory_order.acq_rel) != (hi + ((u128)1 << 64))) {{ return 5; }}
    if (au.fetch_and(~(u128)0x0f, memory_order.acq_rel) != (hi + ((u128)1 << 64) + 0x55)) {{ return 6; }}
    if (au.fetch_xor((u128)0x50, memory_order.acq_rel) != (hi + ((u128)1 << 64) + 0x50)) {{ return 7; }}
    if (au.fetch_min(hi + 5, memory_order.acq_rel) != (hi + ((u128)1 << 64))) {{ return 8; }}
    if (au.fetch_max({UINT128_MAX}, memory_order.acq_rel) != (hi + 5)) {{ return 9; }}
    if (au.exchange(hi, memory_order.seq_cst) != {UINT128_MAX}) {{ return 10; }}

    u128 exp = hi + 1;
    if (au.compare_exchange_strong(mut exp, (u128)99, memory_order.acq_rel, memory_order.acquire)) {{ return 11; }}
    if (exp != hi) {{ return 12; }}
    if (!au.compare_exchange_strong(mut exp, (u128)99, memory_order.acq_rel, memory_order.acquire)) {{ return 13; }}
    if (au.load() != 99) {{ return 14; }}
    if (!au.cas((u128)99, (u128)123, memory_order.seq_cst)) {{ return 15; }}

    // Signed atomic<i128> min/max across negative values
    i128 neg = -((i128)1 << 90);
    atomic<i128> ai = atomic_new((i128)10);
    if (!ai.is_lock_free()) {{ return 16; }}
    if (ai.fetch_min(neg, memory_order.acq_rel) != 10) {{ return 17; }}
    if (ai.load() != neg) {{ return 18; }}
    if (ai.fetch_max((i128)-5, memory_order.acq_rel) != neg) {{ return 19; }}
    if (ai.load() != -5) {{ return 20; }}
    if (ai.fetch_add((i128)20, memory_order.seq_cst) != -5) {{ return 21; }}
    if (ai.load() != 15) {{ return 22; }}

    // Multi-threaded 4-way fetch_add across 64-bit carry boundary
    atomic<u128> ctr = atomic_new((u128)0);
    parallel {{
        add_worker(ctr);
        add_worker(ctr);
        add_worker(ctr);
        add_worker(ctr);
    }}
    u128 want_ctr = (((u128)1 << 48) + 3) * 8000;
    if (ctr.load(memory_order.seq_cst) != want_ctr) {{ return 23; }}

    // Multi-threaded wait/notify_all on 128-bit value
    atomic<u128> flag = atomic_new(((u128)1 << 100) + 1);
    atomic<u32> woke_ok = atomic_new((u32)0);
    parallel {{
        waiter128(flag, woke_ok);
        notifier128(flag);
    }}
    if (flag.load(memory_order.seq_cst) != (((u128)1 << 100) + 42)) {{ return 24; }}
    if (woke_ok.load(memory_order.seq_cst) != (u32)1) {{ return 25; }}
    return 0;
}}
"""
    r = build_and_run(tmp, "atomics128", code, opt)
    assert r.returncode == 0, f"atomics128 ({opt}) failed rc={r.returncode}:\n{r.stdout}\n{r.stderr}"
    print(f"PASS: atomic<i128> / atomic<u128> + multi-threaded fetch_add & wait/notify ({opt})")


def test_simd_128(tmp: Path, opt: str):
    code = f"""
fn i32 main() {{
    u128 one = 1;
    [2]u128 ua = {{ (one << 70) + 10, (one << 70) + 20 }};
    [2]u128 ub = {{ 5, 10 }};
    u128x2 va = ua[0..];
    u128x2 vb = ub[0..];
    u128x2 vsum = va + vb;
    if (vsum.sum() != ((one << 71) + 45)) {{ return 1; }}
    if (vsum.min() != ((one << 70) + 15) || vsum.max() != ((one << 70) + 30)) {{ return 2; }}

    // Reverse shuffle, compare, blend, store
    u128x2 rev = vsum[::-1];
    [2]u128 rout = {{0, 0}};
    rout[0..] = rev;
    if (rout[0] != ((one << 70) + 30) || rout[1] != ((one << 70) + 15)) {{ return 3; }}
    mask2 m = va > rev;
    u128x2 bl = m ? va : vb;
    [2]u128 bout = {{0, 0}};
    bout[0..] = bl;
    if (bout[0] != 5 || bout[1] != ((one << 70) + 20)) {{ return 4; }}

    // Wrapping & saturating ops on u128x2
    u128x2 umaxv = {UINT128_MAX};
    u128x2 onev = 1;
    u128x2 wadd = umaxv +% onev;
    if (wadd.sum() != 0) {{ return 5; }}
    u128x2 sadd = umaxv +| onev;
    [2]u128 sout = {{0, 0}};
    sout[0..] = sadd;
    if (sout[0] != {UINT128_MAX} || sout[1] != {UINT128_MAX}) {{ return 6; }}
    u128x2 smul_u = umaxv *| (u128x2)2;
    sout[0..] = smul_u;
    if (sout[0] != {UINT128_MAX} || sout[1] != {UINT128_MAX}) {{ return 7; }}

    // Signed i128x2 arithmetic, iota, wide() from i64x2/u64x2, narrow_sat / narrow
    i128x2 iota = 0..2;
    if (iota.sum() != 1) {{ return 8; }}
    [2]i128 sa = {{ {INT128_MIN}, 10 }};
    [2]i128 sb = {{ 1, 20 }};
    i128x2 sva = sa[0..];
    i128x2 svb = sb[0..];
    i128x2 ssub_sat = sva -| svb;
    [2]i128 siout = {{0, 0}};
    siout[0..] = ssub_sat;
    if (siout[0] != {INT128_MIN} || siout[1] != -10) {{ return 9; }}
    i128x2 smul_s = sva *| (i128x2)2;
    siout[0..] = smul_s;
    if (siout[0] != {INT128_MIN} || siout[1] != 20) {{ return 10; }}

    [2]u64 u64a = {{ 18446744073709551615, 3 }};
    [2]u64 u64b = {{ 18446744073709551615, 4 }};
    u64x2 v64a = u64a[0..];
    u64x2 v64b = u64b[0..];
    u128x2 wu = wide(v64a) * wide(v64b);
    if (wu.sum() != ((((u128)18446744073709551614 << 64) | 1) + 12)) {{ return 11; }}
    u64x2 ns_u = narrow_sat<u64>(wu);
    [2]u64 nsout = {{0, 0}};
    nsout[0..] = ns_u;
    if (nsout[0] != 18446744073709551615 || nsout[1] != 12) {{ return 12; }}

    // Cross-signedness narrow_sat<i64>(u128x2) and narrow_sat<u64>(i128x2)
    i64x2 ns_su = narrow_sat<i64>(wu);
    [2]i64 nsiout = {{0, 0}};
    nsiout[0..] = ns_su;
    if (nsiout[0] != 9223372036854775807 || nsiout[1] != 12) {{ return 13; }}
    i128x2 si_vec = siout[0..];
    u64x2 ns_us = narrow_sat<u64>(si_vec);
    nsout[0..] = ns_us;
    if (nsout[0] != 0 || nsout[1] != 20) {{ return 14; }}

    // Native width u128xN / i128xN + div/mod
    u128xN vn = (u128xN)10;
    u128xN vd = vn / (u128xN)3;
    if (vd.min() != 3 || vd.max() != 3) {{ return 15; }}

    [2]i64 i64a = {{ -9223372036854775808, 7 }};
    i64x2 vi64a = i64a[0..];
    i128x2 wi = wide(vi64a) * (i128x2)(-2);
    if (wi.sum() != (((i128)1 << 64) - 14)) {{ return 16; }}
    // Verify auto inference & print formatting on SIMD reduction and atomic load methods
    auto vsum_auto = vsum.sum();
    if (sizeof(vsum_auto) != 16) {{ return 17; }}
    println("{{vsum.sum():x}}");
    println("{{vsum_auto}}");
    atomic<u128> ax = atomic_new((u128)1 << 80);
    auto ax_val = ax.load();
    if (sizeof(ax_val) != 16 || ax_val != ((u128)1 << 80)) {{ return 18; }}
    return 0;
}}
"""
    r = build_and_run(tmp, "simd128", code, opt)
    assert r.returncode == 0, f"simd128 ({opt}) failed rc={r.returncode}:\n{r.stdout}\n{r.stderr}"
    slines = r.stdout.strip().splitlines()
    want_sum = (1 << 71) + 45
    assert slines == [f"{want_sum:x}", str(want_sum)], f"simd128 print mismatch ({opt}): {slines}"

    # SIMD traps for i128x2 / u128x2
    expect_trap(tmp, "simd_u128_ov", f"""
fn i32 main() {{
    u128x2 a = {UINT128_MAX};
    u128x2 b = 1;
    u128x2 c = a + b;
    println("{{c.sum()}}");
    return 0;
}}
""", opt, "")
    expect_trap(tmp, "simd_i128_sdiv_min", f"""
fn i32 main() {{
    i128x2 a = {INT128_MIN};
    i128x2 b = -1;
    i128x2 c = a / b;
    println("{{c.sum()}}");
    return 0;
}}
""", opt, "")
    expect_trap(tmp, "simd_u128_narrow_ov", f"""
fn i32 main() {{
    u128x2 a = (u128)1 << 70;
    u64x2 b = narrow<u64>(a);
    println("{{b.sum()}}");
    return 0;
}}
""", opt, "")

    # Verify @no_abort SIMD verifier accepts safe wide mul and rejects overflowing u128x2 add
    ok_noabort = tmp / "simd128_ok_na.wky"
    ok_noabort.write_text("""
@no_abort
pub fn u128 safe_wide(u64x2 a, u64x2 b) {
    u128x2 p = wide(a) * wide(b);
    return p.min();
}
""")
    ro = run([STILL, "--check-mir", str(ok_noabort)])
    assert ro.returncode == 0, f"simd128 safe_wide failed:\n{ro.stdout}\n{ro.stderr}"
    expect_compile_fail(tmp, "simd128_bad_na", """
@no_abort
pub fn u128 bad_add(u128x2 a, u128x2 b) {
    u128x2 c = a + b;
    return c.min();
}
""", extra_args=["--check-mir"])
    print(f"PASS: i128xN / u128xN SIMD ops, wide/narrow, traps, and @no_abort verify ({opt})")


def test_scalarize_i128_vectors(tmp: Path):
    src = tmp / "sc128_const.wky"
    ll = tmp / "sc128_const.ll"
    exe = tmp / "sc128_const"
    src.write_text("""
fn i32 main() {
    [2]u128 init_a = { ((u128)1 << 64) + 3, ((u128)2 << 64) + 5 };
    [2]u128 init_b = { ((u128)3 << 64) + 7, ((u128)5 << 64) + 11 };
    u128x2 a = init_a[0..];
    u128x2 b = init_b[0..];
    u128x2 step = 1;
    for (u64 i = 0; i < 20000000; i += 1) {
        a = a +% b;
        b = b +% step;
    }
    println("{a.sum():x}");
    return 0;
}
""")
    r = run([STILL, "-O3", "--emit-mir-ir", str(ll), str(src)])
    assert r.returncode == 0, f"sc128_const IR failed:\n{r.stdout}\n{r.stderr}"
    ir = ll.read_text()
    idx = ir.find("@main(")
    main_ir = ir[idx:ir.find("\n}", idx) + 2]
    assert "phi" not in main_ir and "br label" not in main_ir, f"u128x2 loop not folded:\n{main_ir}"
    assert run([STILL, "-O3", str(src), "-o", str(exe)]).returncode == 0
    rr = run([str(exe)])
    assert rr.returncode == 0 and rr.stdout.strip() == "989680300016bcc562cfd08", rr.stdout

    # Mixed function: keep <16 x i8> vectorized while scalarizing <2 x i128>.
    mix = tmp / "sc128_mix.wky"
    mix_ll = tmp / "sc128_mix.ll"
    mix.write_text("""
pub fn u128 mixed_fn([]u8 bytes, u64 n) {
    u8x16 acc8 = 0;
    for (u64 i = 0; i + 16 <= bytes.len; i += 16) {
        u8x16 c = bytes[i..];
        acc8 = acc8 +% c;
    }
    u128x2 a = 0;
    u128x2 b = 1;
    for (u64 j = 0; j < n; j += 1) {
        a = a +% b;
        b = b +% (u128x2)1;
    }
    return a.sum() +% (u128)acc8.sum();
}
""")
    rm = run([STILL, "-O3", "--emit-mir-ir", str(mix_ll), str(mix)])
    assert rm.returncode == 0, f"sc128_mix IR failed:\n{rm.stdout}\n{rm.stderr}"
    mir = mix_ll.read_text()
    mi = mir.find("@mixed_fn(")
    mf = mir[mi:mir.find("\n}", mi) + 2]
    assert "<16 x i8>" in mf, f"u8x16 was wrongly scalarized:\n{mf}"
    assert "phi <2 x i128>" not in mf, f"<2 x i128> PHI was not scalarized:\n{mf}"
    assert "vector.reduce.add.v2i128" not in mf, f"vector.reduce.add.v2i128 was not scalarized:\n{mf}"
    # --draft must retain runtime overflow checks (scalarizer never elides traps or adds nuw/nsw).
    draft_src = tmp / "sc128_draft.wky"
    draft_ll = tmp / "sc128_draft.ll"
    draft_src.write_text("""
pub fn u128 checked_u128x2(u128x2 a, u128x2 b) {
    u128x2 c = a + b;
    return c.sum();
}
""")
    rd = run([STILL, "-O3", "--draft", "--emit-mir-ir", str(draft_ll), str(draft_src)])
    assert rd.returncode == 0, f"sc128_draft IR failed:\n{rd.stdout}\n{rd.stderr}"
    di = draft_ll.read_text()
    didx = di.find("@checked_u128x2(")
    dmain = di[didx:di.find("\n}", didx) + 2]
    assert "with.overflow" in dmain and "wky_trap" in dmain, f"--draft lost overflow trap:\n{dmain}"
    assert "add nuw" not in dmain and "add nsw" not in dmain, f"--draft emitted nuw/nsw:\n{dmain}"
    print("PASS: i128 vector scalarization (SCEV loop fold, mixed u8x16 preserved, --draft traps retained)")


def test_iter_sum_128(tmp: Path, opt: str):
    code = f"""
import std.iter;

fn i32 main() {{
    u128 one = 1;
    [3]u128 uarr = {{ one << 70, one << 70, 99 }};
    u128 us = uarr[0..].iter().sum();
    if (us != ((one << 71) + 99)) {{ return 1; }}
    [3]i128 iarr = {{ {INT128_MIN}, 100, {INT128_MAX} }};
    i128 is = iarr[0..].iter().sum();
    if (is != 99) {{ return 2; }}
    return 0;
}}
"""
    r = build_and_run(tmp, "iter_sum128", code, opt)
    assert r.returncode == 0, f"iter_sum128 ({opt}) failed rc={r.returncode}:\n{r.stdout}\n{r.stderr}"
    expect_trap(tmp, "iter_sum_u128_ov", f"""
import std.iter;

fn i32 main() {{
    [2]u128 a = {{ {UINT128_MAX}, 1 }};
    u128 s = a[0..].iter().sum();
    println("{{s}}");
    return 0;
}}
""", opt, "arithmetic overflow")
    print(f"PASS: iterator .sum() for i128 / u128 + overflow trap ({opt})")


def test_lean_export_128(tmp: Path):
    lean_bin = shutil.which("lean")
    src = tmp / "lean128.wky"
    out_lean = tmp / "Challenge128.lean"
    src.write_text(f"""
@boundary
@requires(a < 100000000000000000000000000000 && b < 100000000000000000000000000000)
@ensures(return == a + b)
pub fn u128 uadd_b(u128 a, u128 b) {{
    return a + b;
}}

@boundary
@requires(b != 0 && !(a == {INT128_MIN} && b == -1) && a > -100000000000000000000000000000)
@ensures(return == a / b || return != a / b)
pub fn i128 sdiv_b(i128 a, i128 b) {{
    return a / b;
}}
""")
    r = run([STILL, "--emit-lean-challenge", str(out_lean), str(src)])
    assert r.returncode == 0, f"emit-lean-challenge failed:\n{r.stdout}\n{r.stderr}"
    txt = out_lean.read_text()
    assert "BitVec 128" in txt and "BitVec.slt" in txt and "BitVec.sdiv" in txt, txt
    assert ".toBitVec" not in txt, f"unexpected .toBitVec on BitVec 128:\n{txt}"
    if lean_bin:
        rl = run([lean_bin, "-DwarningAsError=true", str(out_lean)])
        assert rl.returncode == 0, f"Lean 4.37 rejected Challenge128.lean:\n{rl.stdout}\n{rl.stderr}\n---\n{txt}"
        print("PASS: lean_export 128-bit Challenge.lean verified by lean -DwarningAsError=true")
    else:
        print("PASS: lean_export 128-bit Challenge.lean emitted (lean binary absent; compile check skipped)")


def test_range_opt_128(tmp: Path):
    src = tmp / "range128.wky"
    ll = tmp / "range128.ll"
    src.write_text(f"""
pub fn u128 proved_u128(u128 x) {{
    if (x < 100000000000000000000000000000) {{
        u128 y = x + 42;
        u128 z = y / 7;
        return z;
    }}
    return 0;
}}

pub fn i128 proved_i128(i128 x, i128 d) {{
    if (x > -1000 && x < 1000 && d > 0 && d < 10) {{
        return (x * 100) / d;
    }}
    return 0;
}}

pub fn u128 unproved_u128(u128 a, u128 b) {{
    return a + b;
}}
""")
    r = run([STILL, "-O3", "--emit-mir-ir", str(ll), str(src)])
    assert r.returncode == 0, f"range128 compile failed:\n{r.stdout}\n{r.stderr}"
    ir = ll.read_text()

    def func_body(name: str) -> str:
        idx = ir.find(f"@{name}(")
        assert idx >= 0, f"missing @{name} in IR"
        end = ir.find("\n}", idx)
        return ir[idx:end]

    fu = func_body("proved_u128")
    fi = func_body("proved_i128")
    fb = func_body("unproved_u128")
    assert "with.overflow" not in fu and "wky_trap" not in fu, f"expected traps elided in proved_u128:\n{fu}"
    assert "with.overflow" not in fi and "wky_trap" not in fi, f"expected traps elided in proved_i128:\n{fi}"
    assert "with.overflow" in fb, f"expected unproved_u128 to keep overflow check:\n{fb}"
    print("PASS: mir_range_opt 128-bit trap elimination (proved elided, unproved retained)")


def test_loop_infer_and_ce_replay_128(tmp: Path):
    env = make_env()
    if not shutil.which("z3", path=env["PATH"]):
        print("SKIP: 128-bit loop-infer & counterexample replay (z3 not installed)")
        return
    ok_src = tmp / "loop128_ok.wky"
    ok_src.write_text("""
@no_abort
@requires(n <= 100000000000000000000)
@ensures(return == n * 2)
pub fn u128 loop_acc_u128(u128 n) {
    u128 acc = 0;
    for (u128 i = 0; i < n; i += 1) {
        acc = acc + 2;
    }
    return acc;
}
""")
    r = run([STILL, "--verify-contracts", "--no-vc-cache", str(ok_src)], env=env)
    assert r.returncode == 0, f"loop_acc_u128 failed:\n{r.stdout}\n{r.stderr}"

    # Counterexample formatting + replay on >64-bit values
    bad_src = tmp / "ce128_bad.wky"
    bad_src.write_text(f"""
@no_abort
@requires(a > {UINT128_MAX - 10})
pub fn u128 ov_big_u128(u128 a, u128 b) {{
    return a + b;
}}
""")
    rb = run([STILL, "--verify-contracts", "--no-vc-cache", str(bad_src)], env=env)
    out_b = rb.stdout + rb.stderr
    assert rb.returncode != 0, f"ov_big_u128 unexpectedly passed:\n{out_b}"
    assert "replayed counterexample: ov_big_u128(" in out_b and "overflows" in out_b, out_b
    assert "3402823669209384634633746074317682114" in out_b, f"expected full 128-bit value in CE:\n{out_b}"

    # Postcondition mismatch replay returning full 128-bit decimal
    bad_post = tmp / "ce128_post.wky"
    bad_post.write_text("""
@no_abort
@requires(a == 100000000000000000000000000000)
@ensures(return == 0)
pub fn u128 bad_post128(u128 a) {
    return a + 7;
}
""")
    rp = run([STILL, "--verify-contracts", "--no-vc-cache", str(bad_post)], env=env)
    out_p = rp.stdout + rp.stderr
    assert rp.returncode != 0, f"bad_post128 unexpectedly passed:\n{out_p}"
    assert "100000000000000000000000000007" in out_p, f"expected exact 128-bit replay output:\n{out_p}"
    print("PASS: 128-bit loop-accumulator inference and exact counterexample replay")


def test_negatives(tmp: Path):
    expect_compile_fail(tmp, "lit_ov", f"fn i32 main() {{ u128 x = {UINT128_MAX + 1}; println(\"{{x}}\"); return 0; }}",
                        substr="out of range")
    expect_compile_fail(tmp, "const_i128_ov", f"const i128 X = {INT128_MAX + 1}; fn i32 main() {{ return 0; }}",
                        substr="out of range")
    print("PASS: negative compile checks")


def main():
    with tempfile.TemporaryDirectory(prefix="wky_i128_") as td:
        tmp = Path(td)
        for opt in ("-O0", "-O3"):
            test_core_semantics(tmp, opt)
            test_traps(tmp, opt)
            test_c_abi(tmp, opt)
            test_atomics_128(tmp, opt)
            test_simd_128(tmp, opt)
            test_iter_sum_128(tmp, opt)
        test_mir_interp(tmp)
        test_lean_export_128(tmp)
        test_range_opt_128(tmp)
        test_scalarize_i128_vectors(tmp)
        test_contracts(tmp)
        test_loop_infer_and_ce_replay_128(tmp)
        test_negatives(tmp)
    print("ALL i128/u128 tests passed!")


if __name__ == "__main__":
    main()
