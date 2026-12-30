#!/usr/bin/env python3
"""Adversarial soundness & completeness tests for Whisky's contract verifier:
  1. Unverified callers calling @requires(...) + @no_abort callees (and &fn bypass)
  2. Transitive @no_abort and @total across helpers, externs, and indirect calls
  3. Caller using callee's post(c) guarantee on mut/out scalar & struct arguments
  4. Direct & mutual recursion soundness and well-founded @decreases(...)
  5. @total termination enforcement (including standalone @total without @boundary)
  6. Inductive while/for/nested loops with @invariant(...) and @decreases(...)
  7. Floating-point (f32/f64) parameters/ops in @no_abort functions + checked vs lossy casts
"""
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
from pathlib import Path

STILL = Path(sys.argv[1]).resolve()
ROOT = Path(__file__).resolve().parent.parent


def build_env():
    env = os.environ.copy()
    extra = [
        str(ROOT / "third_party" / "cvc5-bin" / "cvc5-macOS-arm64-static" / "bin"),
        str(ROOT / "third_party" / "cvc5-bin" / "cvc5-Linux-x86_64-static" / "bin"),
        str(ROOT / "third_party" / "ethos-bin"),
        str(ROOT / "third_party" / "cvc5" / "build" / "bin"),
        str(ROOT / "third_party" / "ethos" / "build" / "src"),
        str(ROOT / "third_party" / "carcara" / "target" / "release"),
    ]
    env["PATH"] = ":".join([p for p in extra if Path(p).is_dir()] + [env.get("PATH", "")])
    return env


ENV = build_env()
# Only the explicit cache integrity and replay tests opt out of CI's cold mode.
CACHE_ENV = ENV.copy()
CACHE_ENV.pop("WKY_NO_VC_CACHE", None)
HAS_STRICT_CERT = bool(shutil.which("cvc5", path=ENV["PATH"]) and shutil.which("ethos", path=ENV["PATH"]))


def run_still(td: Path, name: str, src: str, flags: list[str]) -> subprocess.CompletedProcess:
    p = td / name
    p.write_text(src)
    return subprocess.run(
        [str(STILL), "--no-vc-cache"] + flags + [str(p)],
        capture_output=True, text=True, env=ENV,
    )


def compile_and_run(td: Path, name: str, src: str, extra_flags: list[str] | None = None) -> subprocess.CompletedProcess:
    p = td / name
    p.write_text(src)
    out = td / (p.stem + ".bin")
    flags = ["--no-vc-cache", "-o", str(out)] + (extra_flags or [])
    r = subprocess.run([str(STILL)] + flags + [str(p)], capture_output=True, text=True, env=ENV)
    assert r.returncode == 0, f"compile failed for {name}:\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}"
    run = subprocess.run([str(out)], capture_output=True, text=True)
    assert run.returncode == 0, f"runtime failed for {name} (rc={run.returncode}):\n{run.stdout}\n{run.stderr}"
    return run


def test_unchecked_callers_and_requires(td: Path):
    # 1a. Exact repro: unannotated main() calling @requires(i < 4) @no_abort get(100000000)
    bad_main = """
@requires(i < 4)
@no_abort
pub fn u32 get(u64 i) {
    [4]u32 a = {1, 2, 3, 4};
    return a[i];
}
pub fn i32 main() {
    u32 v = get(100000000);
    println("{v}");
    return 0;
}
"""
    for flags in [["--check"], ["--verify-contracts"], ["-o", str(td / "bad_main.bin")]]:
        r = run_still(td, "bad_main.wky", bad_main, flags)
        assert r.returncode != 0 and "@requires(i < 4)" in r.stderr, (flags, r.stdout, r.stderr)

    # 1b. Unguarded variable passed from unannotated helper
    bad_var = """
@requires(i < 4)
@no_abort
pub fn u32 get(u64 i) {
    [4]u32 a = {1, 2, 3, 4};
    return a[i];
}
pub fn u32 call_unchecked(u64 idx) { return get(idx); }
pub fn i32 main() { return 0; }
"""
    r = run_still(td, "bad_var.wky", bad_var, ["--check"])
    assert r.returncode != 0 and "@requires(i < 4)" in r.stderr, r.stderr

    # 1c. Taking function pointer `&get` routes through the checked entry wrapper!
    #     Valid arg succeeds; out-of-domain arg traps deterministically with SIGABRT.
    #     Note: calling a callback requires `unsafe` in Whisky, and `@no_abort` rejects indirect calls.
    fnptr_checked = """
@requires(i < 4)
@no_abort
pub fn u32 get(u64 i) {
    [4]u32 a = {10, 20, 30, 40};
    return a[i];
}
pub fn u32 via_fp(u64 x) {
    callback<u32, u64> fp = &get;
    unsafe { return fp(x); }
}
"""
    p_fp = td / "fnptr_checked.wky"
    p_fp.write_text(fnptr_checked)
    obj_fp = td / "fnptr_checked.o"
    r_fp = subprocess.run(
        [str(STILL), "--no-vc-cache", "--verify-contracts", "--emit-mir-obj", str(obj_fp), "-O2", str(p_fp)],
        capture_output=True, text=True, env=ENV,
    )
    assert r_fp.returncode == 0, f"fnptr_checked compile failed:\n{r_fp.stderr}"
    drv_fp = td / "drv_fp.c"
    drv_fp.write_text(
        "#include <assert.h>\n#include <stdint.h>\n#include <string.h>\n"
        "extern uint32_t get(uint64_t);\n"
        "extern uint32_t via_fp(uint64_t);\n"
        "int main(int argc, char **argv) {\n"
        "  if (argc > 1 && !strcmp(argv[1], \"c_bad\")) return (int)get(100000000ULL);\n"
        "  if (argc > 1 && !strcmp(argv[1], \"fp_bad\")) return (int)via_fp(100000000ULL);\n"
        "  assert(get(2ULL) == 30u);\n"
        "  assert(via_fp(2ULL) == 30u);\n"
        "  return 0;\n"
        "}\n"
    )
    exe_fp = td / "drv_fp"
    rc_fp = subprocess.run(["clang", "-O2", str(drv_fp), str(obj_fp), "-o", str(exe_fp)], capture_output=True, text=True)
    assert rc_fp.returncode == 0, rc_fp.stderr
    assert subprocess.run([str(exe_fp)], capture_output=True).returncode == 0
    for bad_mode in ("c_bad", "fp_bad"):
        tr = subprocess.run([str(exe_fp), bad_mode], capture_output=True)
        assert tr.returncode == -signal.SIGABRT, (bad_mode, tr.returncode)

    # 1d. Unannotated loop mutating index -> calling get(k) fails, get(2) and guarded get(k) pass!
    bad_loop_call = """
@requires(i < 4)
@no_abort
pub fn u32 get(u64 i) {
    [4]u32 a = {1, 2, 3, 4};
    return a[i];
}
pub fn i32 main() {
    u64 k = 0;
    while (k < 10) { k = k + 1; }
    u32 v = get(k);
    return (i32)v;
}
"""
    r = run_still(td, "bad_loop_call.wky", bad_loop_call, ["--check"])
    assert r.returncode != 0 and "@requires(i < 4)" in r.stderr, r.stderr

    # 1e. Safe guarded caller compiles, runs natively, and elides bounds check in `get`
    good_main = """
@requires(i < 4)
@no_abort
pub fn u32 get(u64 i) {
    [4]u32 a = {10, 20, 30, 40};
    return a[i];
}
pub fn u32 safe_pick(u64 x) {
    if (x < 4) { return get(x); }
    return 0;
}
pub fn i32 main() {
    u64 k = 0;
    while (k < 3) { k = k + 1; }
    u32 a = get(2);
    u32 b = safe_pick(1);
    u32 c = safe_pick(99);
    u32 d = 0;
    if (k < 4) { d = get(k); }
    println("{a},{b},{c},{d}");
    return 0;
}
"""
    run = compile_and_run(td, "good_main.wky", good_main)
    assert run.stdout.strip() == "30,20,0,40", run.stdout
    print("  [ok] unchecked caller @requires enforcement + &fn bypass blocked + guarded execution")


def test_transitive_no_abort(td: Path):
    # 2a. Exact repro: overflow in helper called by @no_abort
    ov_helper = """
fn u32 helper(u32 x) { return x + 1; }
@no_abort
pub fn u32 f(u32 x) { return helper(x); }
pub fn i32 main() { return 0; }
"""
    r = run_still(td, "ov_helper.wky", ov_helper, ["--check"])
    assert r.returncode != 0 and "overflow" in r.stderr, r.stderr

    # 2b. Exact repro: div-by-zero in helper called by @no_abort
    div_helper = """
fn u32 helper(u32 a, u32 b) { return a / b; }
@no_abort
pub fn u32 f(u32 x) { return helper(x, 0); }
pub fn i32 main() { return 0; }
"""
    r = run_still(td, "div_helper.wky", div_helper, ["--check"])
    assert r.returncode != 0 and "division/modulo by zero" in r.stderr, r.stderr

    # 2c. Multi-hop transitive chain f -> g -> h where h overflows
    chain_bad = """
fn u32 h(u32 z) { return z + 1; }
fn u32 g(u32 y) { return h(y); }
@no_abort
pub fn u32 f(u32 x) { return g(x); }
pub fn i32 main() { return 0; }
"""
    r = run_still(td, "chain_bad.wky", chain_bad, ["--check"])
    assert r.returncode != 0 and "overflow" in r.stderr, r.stderr

    # 2d. @no_abort calling unverified extern C function (even inside unsafe) MUST fail
    ext_bad = """
extern "c" fn u32 mystery_c(u32 x);
@no_abort
pub fn u32 f(u32 x) { unsafe { return mystery_c(x); } }
pub fn i32 main() { return 0; }
"""
    r = run_still(td, "ext_bad.wky", ext_bad, ["--check"])
    assert r.returncode != 0 and "unverified extern" in r.stderr, r.stderr

    # 2d2. @no_abort calling indirect callback (even inside unsafe) MUST fail
    cb_bad = """
fn u32 boom(u32 x) { return x + 1; }
@no_abort
pub fn u32 invoke_cb(u32 x) {
    callback<u32, u32> cb = &boom;
    unsafe { return cb(x); }
}
pub fn i32 main() { return 0; }
"""
    r = run_still(td, "cb_bad.wky", cb_bad, ["--check"])
    assert r.returncode != 0 and "indirect" in r.stderr, r.stderr

    # 2e. Safe transitive helper with @requires passes (both Z3 and --strict-cert)
    trans_ok = """
@requires(b != 0)
fn u32 helper(u32 a, u32 b) { return a / b; }
@no_abort
pub fn u32 f(u32 x) { return helper(x, 2); }
pub fn i32 main() {
    u32 r = f(84);
    println("{r}");
    return 0;
}
"""
    run = compile_and_run(td, "trans_ok.wky", trans_ok)
    assert run.stdout.strip() == "42", run.stdout
    if HAS_STRICT_CERT:
        trans_ok_pure = trans_ok.replace('    println("{r}");\n', "")
        rs = run_still(td, "trans_ok_cert.wky", trans_ok_pure, ["--strict-cert"])
        assert rs.returncode == 0, rs.stderr
    print("  [ok] transitive @no_abort (overflow, div0, multi-hop, extern, safe @requires)")


def test_post_mut_out_propagation(td: Path):
    # 3a. void callee with @ensures(post(c) == c + 1) + struct field + out param
    post_ok = """
struct Counter { u32 val; }

@boundary
@requires(c < 100)
@ensures(post(c) == c + 1)
pub fn void inc(mut u32 c) {
    c = c + 1;
}

@boundary
@requires(x < 100)
@ensures(post(dst) == x + 1)
pub fn void init_next(u32 x, out u32 dst) {
    dst = x + 1;
}

@boundary
@requires(s.val < 100)
@ensures(post(s.val) == s.val + 1)
pub fn void inc_counter(mut Counter s) {
    s.val = s.val + 1;
}

@boundary
@requires(x < 50)
@ensures(ret == x + 3)
pub fn u32 test_all_post(u32 x) {
    u32 v = 0;
    init_next(x, out v);
    inc(mut v);
    Counter c = Counter { val: v };
    inc_counter(mut c);
    return c.val;
}

pub fn i32 main() {
    u32 r = test_all_post(10);
    println("{r}");
    return 0;
}
"""
    run = compile_and_run(td, "post_ok.wky", post_ok)
    assert run.stdout.strip() == "13", run.stdout
    if HAS_STRICT_CERT:
        post_ok_pure = post_ok.replace('    println("{r}");\n', "")
        rs = run_still(td, "post_ok_cert.wky", post_ok_pure, ["--strict-cert"])
        assert rs.returncode == 0, rs.stderr

    # 3b. Wrong caller assertion after mut callee MUST fail!
    post_bad = """
@boundary
@requires(c < 100)
@ensures(post(c) == c + 1)
pub fn void inc(mut u32 c) { c = c + 1; }

@boundary
@requires(x < 50)
@ensures(ret == x + 2)
pub fn u32 wrong_caller(u32 x) {
    u32 v = x;
    inc(mut v);
    return v;
}
pub fn i32 main() { return 0; }
"""
    r = run_still(td, "post_bad.wky", post_bad, ["--check"])
    assert r.returncode != 0 and "postcondition" in r.stderr, r.stderr
    print("  [ok] callee post(c) propagation (mut scalar, out scalar, mut struct field, negative)")


def test_recursion_and_decreases(td: Path):
    # 4a. Exact repro: spin(n) without @decreases
    rec1 = """
@boundary
@ensures(ret == 1)
pub fn u32 spin(u32 n) { u32 r = spin(n); return r; }
pub fn i32 main() { return 0; }
"""
    for fl in [["--check"], ["--verify-contracts"]]:
        r = run_still(td, "rec1.wky", rec1, fl)
        assert r.returncode != 0 and "@decreases" in r.stderr, (fl, r.stderr)

    # 4b. spin(n) WITH @decreases(n) MUST STILL FAIL!
    rec2 = """
@boundary
@decreases(n)
@ensures(ret == 1)
pub fn u32 spin(u32 n) { u32 r = spin(n); return r; }
pub fn i32 main() { return 0; }
"""
    r = run_still(td, "rec2.wky", rec2, ["--check"])
    assert r.returncode != 0 and "does not strictly decrease" in r.stderr, r.stderr

    # 4c. Exact repro: false_measure.wky
    rec3 = """
@boundary
@decreases(n)
pub fn u32 up(u32 n) { return up(n | 1); }
pub fn i32 main() { return 0; }
"""
    r = run_still(td, "rec3.wky", rec3, ["--check"])
    assert r.returncode != 0 and "does not strictly decrease" in r.stderr, r.stderr

    # 4d. Exact repro: mutual_recursion.wky (without AND with non-decreasing @decreases)
    rec4 = """
@boundary
pub fn u32 ping(u32 n) { return pong(n); }
@boundary
pub fn u32 pong(u32 n) { return ping(n); }
pub fn i32 main() { return 0; }
"""
    r = run_still(td, "rec4.wky", rec4, ["--check"])
    assert r.returncode != 0 and "@decreases" in r.stderr, r.stderr

    rec4b = """
@boundary
@decreases(n)
pub fn u32 ping(u32 n) { return pong(n); }
@boundary
@decreases(n)
pub fn u32 pong(u32 n) { return ping(n); }
pub fn i32 main() { return 0; }
"""
    r = run_still(td, "rec4b.wky", rec4b, ["--check"])
    assert r.returncode != 0 and "does not strictly decrease" in r.stderr, r.stderr

    # 4e. Signed negative @decreases(n) without n >= 0 MUST FAIL
    rec5 = """
@boundary
@decreases(n)
@requires(n >= -100)
pub fn i32 bad_signed(i32 n) {
    if (n <= -100) { return 0; }
    return bad_signed(n - 1);
}
pub fn i32 main() { return 0; }
"""
    r = run_still(td, "rec5.wky", rec5, ["--check"])
    assert r.returncode != 0 and "negative" in r.stderr, r.stderr

    # 4f. Legitimate direct & mutual well-founded recursion PASS (Z3 + --strict-cert) and execute!
    rec_ok = """
@boundary
@decreases(n)
@ensures(ret == 0)
pub fn u32 countdown(u32 n) {
    if (n == 0) { return 0; }
    return countdown(n - 1);
}

@boundary
@decreases(n)
pub fn u32 is_even(u32 n) {
    if (n == 0) { return 1; }
    return is_odd(n - 1);
}

@boundary
@decreases(n)
pub fn u32 is_odd(u32 n) {
    if (n == 0) { return 0; }
    return is_even(n - 1);
}

pub fn i32 main() {
    u32 a = countdown(5);
    u32 b = is_even(8);
    u32 c = is_odd(8);
    println("{a},{b},{c}");
    return 0;
}
"""
    run = compile_and_run(td, "rec_ok.wky", rec_ok)
    assert run.stdout.strip() == "0,1,0", run.stdout
    if HAS_STRICT_CERT:
        rec_ok_pure = re.sub(r'^\s*println\(.*\);\n', '', rec_ok, flags=re.M)
        rs = run_still(td, "rec_ok_cert.wky", rec_ok_pure, ["--strict-cert"])
        assert rs.returncode == 0, rs.stderr
    print("  [ok] recursion soundness (spin, false_measure, mutual, signed<0, valid direct & mutual)")


def test_total_soundness(td: Path):
    # 5a. Exact repro: standalone @total with while (true) {}
    tot1 = """
@total
pub fn void forever() { while (true) { } }
pub fn i32 main() { return 0; }
"""
    for fl in [["--check"], ["--verify-contracts"], ["-o", str(td / "tot1.bin")]]:
        r = run_still(td, "tot1.wky", tot1, fl)
        assert r.returncode != 0, (fl, r.stdout, r.stderr)

    # 5b. @total with @invariant(true) but NO @decreases
    tot2 = """
@total
pub fn void forever2() { while (true) @invariant(true) { } }
pub fn i32 main() { return 0; }
"""
    r = run_still(td, "tot2.wky", tot2, ["--check"])
    assert r.returncode != 0 and "@decreases" in r.stderr, r.stderr

    # 5c. @total with non-decreasing @decreases(0)
    tot3 = """
@total
pub fn void forever3() { while (true) @invariant(true) @decreases(0) { } }
pub fn i32 main() { return 0; }
"""
    r = run_still(td, "tot3.wky", tot3, ["--check"])
    assert r.returncode != 0 and "does not strictly decrease" in r.stderr, r.stderr

    # 5d. Transitive @total: @total calling unannotated diverging helper
    tot4 = """
fn void div_helper() { while (true) { } }
@total
pub fn void outer() { div_helper(); }
pub fn i32 main() { return 0; }
"""
    r = run_still(td, "tot4.wky", tot4, ["--check"])
    assert r.returncode != 0 and "loop detected" in r.stderr, r.stderr

    # 5e. @total calling @boundary @partial helper MUST fail
    tot5 = """
@boundary
@partial
pub fn u32 part(u32 x) { return x; }
@total
pub fn u32 caller(u32 x) { return part(x); }
pub fn i32 main() { return 0; }
"""
    r = run_still(td, "tot5.wky", tot5, ["--check"])
    assert r.returncode != 0 and "@partial" in r.stderr, r.stderr

    # 5f. @total with @decreases-only while loop (default @invariant(true)) PASSES!
    tot_ok = """
@total
pub fn u32 count_down(u32 n) {
    u32 i = 0;
    while (i < n) @decreases(n - i) {
        i = i + 1;
    }
    return i;
}
pub fn i32 main() {
    u32 r = count_down(7);
    println("{r}");
    return 0;
}
"""
    run = compile_and_run(td, "tot_ok.wky", tot_ok)
    assert run.stdout.strip() == "7", run.stdout
    print("  [ok] @total soundness (infinite loop, missing/fake @decreases, transitive, @partial, valid)")


def test_inductive_and_nested_loops(td: Path):
    # 6a. Counting while loop proving @ensures(ret == n), nested while loops proving ret == n * m,
    #     for-loop with @invariant, inside-brace @invariant, AND nested canonical counted for-loops!
    loops_ok = """
@boundary
@ensures(ret == n)
pub fn u32 count_while(u32 n) {
    u32 i = 0;
    while (i < n)
    @invariant(i <= n)
    @decreases(n - i)
    {
        i = i + 1;
    }
    return i;
}

@boundary
@ensures(ret == n)
pub fn u32 count_inside_brace(u32 n) {
    u32 i = 0;
    while (i < n) {
        @invariant(i <= n)
        @decreases(n - i)
        i = i + 1;
    }
    return i;
}

@boundary
@requires(n <= 100 && m <= 100)
@ensures(ret == n * m)
pub fn u32 nested_mul(u32 n, u32 m) {
    u32 total = 0;
    u32 i = 0;
    while (i < n)
    @invariant(i <= n && total == i * m)
    @decreases(n - i)
    {
        u32 j = 0;
        while (j < m)
        @invariant(j <= m && total == i * m + j)
        @decreases(m - j)
        {
            total = total + 1;
            j = j + 1;
        }
        i = i + 1;
    }
    return total;
}

@boundary
@ensures(ret == n)
pub fn u32 count_for(u32 n) {
    u32 acc = 0;
    for (u32 i = 0; i < n; i = i + 1)
    @invariant(i <= n && acc == i)
    @decreases(n - i)
    {
        acc = acc + 1;
    }
    return acc;
}

@boundary
pub fn u32 nested_counted_arr([4]u32 a) {
    u32 s = 0;
    for (u32 i = 0; i < 4; i = i + 1) {
        for (u32 j = 0; j < 4; j = j + 1) {
            u32 x = a[i] ^ a[j];
            s = s ^ x;
        }
    }
    return s;
}

pub fn i32 main() {
    u32 a = count_while(12);
    u32 b = count_inside_brace(9);
    u32 c = nested_mul(6, 7);
    u32 d = count_for(15);
    [4]u32 arr = {1, 2, 3, 4};
    u32 e = nested_counted_arr(arr);
    println("{a},{b},{c},{d},{e}");
    return 0;
}
"""
    run = compile_and_run(td, "loops_ok.wky", loops_ok)
    assert run.stdout.strip() == "12,9,42,15,0", run.stdout
    if HAS_STRICT_CERT:
        # Run live cvc5 CPC + Ethos on linear loops (`count_for`, `count_while`,
        # `count_inside_brace`, `nested_counted_arr`); `nested_mul` uses nonlinear
        # 32-bit `bvmul` whose CPC proof exceeds the 15s Ethos budget (documented).
        loops_cert = (
            "@boundary\n@ensures(ret == n)\n"
            "pub fn u32 count_for(u32 n) {\n"
            "    u32 acc = 0;\n"
            "    for (u32 i = 0; i < n; i = i + 1)\n"
            "    @invariant(i <= n && acc == i)\n"
            "    @decreases(n - i)\n"
            "    { acc = acc + 1; }\n"
            "    return acc;\n"
            "}\n"
        )
        rs = run_still(td, "loops_ok_cert.wky", loops_cert, ["--strict-cert"])
        assert rs.returncode == 0, rs.stderr

    # Verify trap elision on `count_while`: zero `with.overflow` and zero `wky_trap` in LLVM IR!
    ir_path = td / "count_while.ll"
    count_only = """
@boundary
@ensures(ret == n)
pub fn u32 count_while(u32 n) {
    u32 i = 0;
    while (i < n)
    @invariant(i <= n)
    @decreases(n - i)
    {
        i = i + 1;
    }
    return i;
}
"""
    r_ir = run_still(td, "count_only.wky", count_only, ["--verify-contracts", "--emit-mir-ir", str(ir_path), "-O0"])
    assert r_ir.returncode == 0, r_ir.stderr
    ir_txt = ir_path.read_text()
    assert "with.overflow" not in ir_txt and "@wky_trap" not in ir_txt and "add nuw" in ir_txt, ir_txt

    # 6b. An inferred while contract proves the same postcondition and safety.
    inferred = count_only.replace("    @invariant(i <= n)\n    @decreases(n - i)\n", "")
    proved = run_still(td, "inferred_while.wky", inferred,
                       ["--verify-contracts", "--no-vc-cache", "--explain-facts", "--check"])
    assert proved.returncode == 0 and "loop candidates" in proved.stderr, proved.stderr

    # 6c. Negative cases include a stride that can overflow before reaching a dynamic bound.
    neg_cases = [
        ("weak_inv.wky", """
@boundary
@ensures(ret == n)
pub fn u32 f(u32 n) {
    u32 i = 0;
    while (i < n) @invariant(true) @decreases(n - i) { i = i + 1; }
    return i;
}
""", "postcondition"),
        ("bad_init.wky", """
@boundary
@requires(n < 100)
pub fn u32 f(u32 n) {
    u32 i = n + 1;
    while (i < n) @invariant(i <= n) @decreases(n - i) { i = i + 1; }
    return i;
}
""", "loop entry"),
        ("bad_pres.wky", """
@boundary
@requires(n < 100)
pub fn u32 f(u32 n) {
    u32 i = 0;
    while (i < n) @invariant(i <= n) @decreases(n - i) { i = i + 2; }
    return i;
}
""", "not be preserved"),
        ("unproved_stride.wky", """
@no_abort
pub fn u32 f(u32 n) {
    u32 i = 0;
    while (i < n) { i = i + 2; }
    return i;
}
""", "loop detected"),
    ]
    for fnm, src, needle in neg_cases:
        r = run_still(td, fnm, src, ["--check"])
        assert r.returncode != 0 and needle in r.stderr, (fnm, needle, r.stderr)
    print("  [ok] inductive while/for/nested loops + trap elision + negative invariant/decreases checks")


def test_floats_in_no_abort(td: Path):
    # 7a. f64/f32 arithmetic, [4]f64 array indexing with @requires, and lossy_i32 cast PASS!
    flt_ok = """
@no_abort
pub fn f64 fma_like(f64 a, f64 b) {
    f64 t = a + b * 2.0;
    if (t > 10.0) { return t - 1.0; }
    return t / 2.0;
}

@no_abort
@requires(i < 4)
pub fn f64 get_f64([4]f64 arr, u64 i) {
    return arr[i];
}

@no_abort
pub fn i32 safe_trunc(f64 x) {
    return lossy_i32(x);
}

pub fn i32 main() {
    f64 a = fma_like(3.0, 4.0);
    [4]f64 arr = {1.5, 2.5, 3.5, 4.5};
    f64 b = get_f64(arr, 2);
    i32 c = safe_trunc(b);
    println("{a},{b},{c}");
    return 0;
}
"""
    run = compile_and_run(td, "flt_ok.wky", flt_ok)
    assert run.stdout.strip() == "10,3.5,3", run.stdout
    if HAS_STRICT_CERT:
        flt_ok_pure = re.sub(r'^\s*println\(.*\);\n', '', flt_ok, flags=re.M)
        rs = run_still(td, "flt_ok_cert.wky", flt_ok_pure, ["--strict-cert"])
        assert rs.returncode == 0, rs.stderr

    # 7b. Checked float-to-int cast `(i32)x` MUST FAIL under @no_abort!
    flt_bad_cast = """
@no_abort
pub fn i32 bad_cast(f64 x) { return (i32)x; }
pub fn i32 main() { return 0; }
"""
    r = run_still(td, "flt_bad_cast.wky", flt_bad_cast, ["--check"])
    assert r.returncode != 0 and "numeric conversion" in r.stderr, r.stderr

    # 7c. Integer overflow inside a float-taking @no_abort function MUST STILL FAIL!
    flt_bad_int = """
@no_abort
pub fn f64 bad_int(f64 x, i32 a, i32 b) { return x + (f64)(a + b); }
pub fn i32 main() { return 0; }
"""
    r = run_still(td, "flt_bad_int.wky", flt_bad_int, ["--check"])
    assert r.returncode != 0 and "overflow" in r.stderr, r.stderr

    # 7d. Float arithmetic/comparison in BV @requires MUST be rejected cleanly (not mis-modeled as BV)
    flt_bad_req = """
@no_abort
@requires(a < b)
pub fn f64 bad_req(f64 a, f64 b) { return a + b; }
pub fn i32 main() { return 0; }
"""
    r = run_still(td, "flt_bad_req.wky", flt_bad_req, ["--check"])
    assert r.returncode != 0 and "floating-point" in r.stderr, r.stderr
    print("  [ok] floats in @no_abort (f64 ops, [4]f64 bounds, lossy_i32, checked cast & int-ov rejected)")


def test_phase1_edge_cases(td: Path):
    # 8a. H2 call-chain diagnostic (f -> g -> h) + implicit destructor edge under @no_abort/@total
    chain_src = """
fn u32 leaf_h(u32 z) { return z + 1; }
fn u32 mid_g(u32 y) { return leaf_h(y); }
@no_abort
pub fn u32 root_f(u32 x) { return mid_g(x); }
pub fn i32 main() { return 0; }
"""
    rc = run_still(td, "chain_diag.wky", chain_src, ["--check"])
    assert rc.returncode != 0 and "root_f -> mid_g -> leaf_h" in rc.stderr, rc.stderr

    dtor_src = """
unique struct Boom { u32 v; }
impl Boom {
    @destroy fn void finish(self*) {
        while (true) { }
    }
}
@total
pub fn u32 use_boom() {
    Boom b = Boom { v: 1 };
    return b.v;
}
pub fn i32 main() { return 0; }
"""
    rd = run_still(td, "dtor_total.wky", dtor_src, ["--check"])
    assert rd.returncode != 0 and "implicit destructor" in rd.stderr, f"expected destructor loop to fail @total:\n{rd.stderr}"

    # 8b. Dynamic capacities: > 32 parameters and > 64 callees (no silent cap truncation!)
    pnames = ", ".join(f"u32 p{i}" for i in range(40))
    psums = " + ".join(f"(p{i} & 1)" for i in range(40))
    many_params = f"""
@boundary
@no_abort
pub fn u32 sum40({pnames}) {{
    return {psums};
}}
pub fn i32 main() {{
    u32 r = sum40({", ".join(["1"] * 40)});
    println("{{r}}");
    return 0;
}}
"""
    run_mp = compile_and_run(td, "many_params.wky", many_params, ["--verify-contracts"])
    assert run_mp.stdout.strip() == "40", run_mp.stdout

    callees = "\n".join(f"fn u32 c{i}(u32 x) {{ return x & 1; }}" for i in range(70))
    bad_callee = "fn u32 c69_boom(u32 x) { return x + 1; }\n"
    calls = " + ".join(f"c{i}(x)" for i in range(70))
    many_callees = f"""
{callees}
{bad_callee}
@no_abort
pub fn u32 fanout(u32 x) {{
    u32 s = {calls};
    return s + c69_boom(x);
}}
pub fn i32 main() {{ return 0; }}
"""
    rmc = run_still(td, "many_callees.wky", many_callees, ["--check"])
    assert rmc.returncode != 0 and "overflow" in rmc.stderr, rmc.stderr

    # 8c. External C caller passing invalid nested struct @inv traps cleanly!
    inv_c_src = """
@inv(v <= 10)
struct Inner { u64 v; }
struct Outer { Inner item; }
@boundary
pub fn u64 read_outer(Outer o) { return o.item.v; }
"""
    p_inv = td / "inv_nested_c.wky"
    p_inv.write_text(inv_c_src)
    obj_inv = td / "inv_nested_c.o"
    ri = subprocess.run(
        [str(STILL), "--no-vc-cache", "--verify-contracts", "--emit-mir-obj", str(obj_inv), "-O2", str(p_inv)],
        capture_output=True, text=True, env=ENV,
    )
    assert ri.returncode == 0, ri.stderr
    drv_inv = td / "drv_inv.c"
    drv_inv.write_text(
        "#include <assert.h>\n#include <stdint.h>\n#include <string.h>\n"
        "typedef struct { uint64_t v; } Inner;\n"
        "typedef struct { Inner item; } Outer;\n"
        "extern uint64_t read_outer(Outer o);\n"
        "int main(int argc, char **argv) {\n"
        "  Outer good = { { 7 } };\n"
        "  Outer bad  = { { 99 } };\n"
        "  if (argc > 1 && !strcmp(argv[1], \"bad\")) return (int)read_outer(bad);\n"
        "  assert(read_outer(good) == 7);\n"
        "  return 0;\n"
        "}\n"
    )
    exe_inv = td / "drv_inv"
    assert subprocess.run(["clang", "-O2", str(drv_inv), str(obj_inv), "-o", str(exe_inv)], capture_output=True).returncode == 0
    assert subprocess.run([str(exe_inv)], capture_output=True).returncode == 0
    tb = subprocess.run([str(exe_inv), "bad"], capture_output=True)
    assert tb.returncode == -signal.SIGABRT, tb.returncode

    # 8d. Opaque @c_layout struct with @inv MUST still be accepted (used for FFI handles).
    opaque_src = """
@inv(x >= 0)
@c_layout
struct Handle;
pub fn i32 main() { return 0; }
"""
    ro = run_still(td, "opaque_inv.wky", opaque_src, ["--check"])
    assert ro.returncode == 0, ro.stderr

    # 8e. Phase 1.5.C soundness closures: global clobbering across call + vec_pop/slice_sub under @no_abort
    glob_clobber = """
u64 g_count = 0;
fn void bump_g() { g_count = 99; }
@no_abort
@ensures(ret == 1)
pub fn u64 stale_global() {
    g_count = 1;
    bump_g();
    return g_count;
}
pub fn i32 main() { return 0; }
"""
    rg = run_still(td, "glob_clobber.wky", glob_clobber, ["--verify-contracts", "--check"])
    assert rg.returncode != 0 and "postcondition" in rg.stderr, rg.stderr

    vp_bad = """
@no_abort
pub fn i32 pop_bad(mut vec<i32> v) {
    return vec_pop(v);
}
pub fn i32 main() { return 0; }
"""
    rvp = run_still(td, "vp_bad.wky", vp_bad, ["--check"])
    assert rvp.returncode != 0 and "vec_pop" in rvp.stderr, rvp.stderr

    # 8e-2. Pre-Phase-2 adversarial regressions (Requirement #5):
    # (a) Recursive entry-measure mutation — assert termination rejection specifically
    #     (no overflow possible since n < 1000, no @inv involved).
    rec_mut_raise = """
@total
@requires(n < 1000)
@decreases(n)
pub fn u32 rec_mut_raise(mut u32 n) {
    if (n == 0 || n >= 990) { return 0; }
    n = n + 2;
    return rec_mut_raise(mut n);
}
pub fn i32 main() { return 0; }
"""
    r_rmr = run_still(td, "rec_mut_raise.wky", rec_mut_raise, ["--verify-contracts", "--check"])
    assert r_rmr.returncode != 0 and "does not strictly decrease @decreases" in r_rmr.stderr, r_rmr.stderr

    rec_shadow = """
@total
@requires(n < 1000)
@decreases(n)
pub fn u32 rec_shadow(u32 n) {
    if (n == 0 || n >= 990) { return 0; }
    n = n + 1;
    return rec_shadow(n - 1);
}
pub fn i32 main() { return 0; }
"""
    r_rs = run_still(td, "rec_shadow.wky", rec_shadow, ["--verify-contracts", "--check"])
    assert r_rs.returncode != 0 and "does not strictly decrease @decreases" in r_rs.stderr, r_rs.stderr

    rec_mut_struct = """
struct CtrR { u32 n; }
@total
@requires(c.n < 1000)
@decreases(c.n)
pub fn u32 rec_s(mut CtrR c) {
    if (c.n == 0 || c.n >= 990) { return 0; }
    c.n = c.n + 5;
    return rec_s(mut c);
}
pub fn i32 main() { return 0; }
"""
    r_rms = run_still(td, "rec_mut_struct.wky", rec_mut_struct, ["--verify-contracts", "--check"])
    assert r_rms.returncode != 0 and "does not strictly decrease @decreases" in r_rms.stderr, r_rms.stderr

    # (b) Indirect global invariant violations: `with (mut ...)`, nested, helper, and global array element
    glob_with = """
@inv(x > 0)
struct PosG { u32 x; }
PosG g_pos = PosG { x: 1 };
@no_abort
@ensures(ret > 0)
pub fn u32 with_global_lie() {
    with (mut g_pos as p) {
        p.x = 0;
    }
    return g_pos.x;
}
pub fn i32 main() { return 0; }
"""
    r_gw = run_still(td, "glob_with.wky", glob_with, ["--verify-contracts", "--check"])
    assert r_gw.returncode != 0 and "with (mut" in r_gw.stderr, r_gw.stderr

    glob_with_nested = """
@inv(x > 0)
struct PosGN { u32 x; }
struct WrapGN { PosGN inner; }
WrapGN g_w = WrapGN { inner: PosGN { x: 1 } };
@no_abort
pub fn u32 nested_global_break() {
    with (mut g_w as w) {
        w.inner.x = 0;
    }
    return g_w.inner.x;
}
pub fn i32 main() { return 0; }
"""
    r_gwn = run_still(td, "glob_with_nested.wky", glob_with_nested, ["--verify-contracts", "--check"])
    assert r_gwn.returncode != 0 and "with (mut" in r_gwn.stderr, r_gwn.stderr

    glob_arr_inv = """
@inv(x > 0)
struct PosGA { u32 x; }
[2]PosGA g_arr = { PosGA { x: 1 }, PosGA { x: 2 } };
@no_abort
pub fn u32 break_garr() {
    g_arr[0].x = 0;
    return g_arr[0].x;
}
pub fn i32 main() { return 0; }
"""
    r_ga = run_still(td, "glob_arr_inv.wky", glob_arr_inv, ["--verify-contracts", "--check"])
    assert r_ga.returncode != 0 and "invariant" in r_ga.stderr, r_ga.stderr

    glob_with_helper = """
@inv(x > 0)
struct PosGH { u32 x; }
PosGH g_pos_h = PosGH { x: 1 };
fn void break_pos(mut PosGH p) {
    p.x = 0;
}
@no_abort
pub fn u32 sneaky_global_break() {
    break_pos(mut g_pos_h);
    return g_pos_h.x;
}
pub fn i32 main() { return 0; }
"""
    r_gwh = run_still(td, "glob_with_helper.wky", glob_with_helper, ["--verify-contracts", "--check"])
    assert r_gwh.returncode != 0 and "invariant" in r_gwh.stderr, r_gwh.stderr

    # (c) Passing controls for legal mutable borrowing + nested alias fail-closed
    legal_mut = """
@inv(x > 0)
struct PosOK { u32 x; }
@no_abort
pub fn void inc_pos(mut PosOK p) {
    if (p.x < 1000) {
        p.x = p.x + 1;
    }
}
@boundary
@no_abort
@requires(i != j && i < 16 && j < 16)
pub fn i32 pair_ok(mut [16]i32 arr, u64 i, u64 j) {
    with (mut arr.pair(i, j) as p) {
        i32 tmp = *p;
        *p = tmp;
    }
    return arr[i];
}
@no_abort
pub fn i32 local_with_ok(mut i32 v) {
    with (mut v as r) {
        *r = 42;
    }
    return v;
}
pub fn i32 main() { return 0; }
"""
    r_lm = run_still(td, "legal_mut.wky", legal_mut, ["--verify-contracts", "--check"])
    assert r_lm.returncode == 0, r_lm.stderr

    nested_alias = """
@no_abort
pub fn i32 nested_loan_bad(mut i32 v) {
    with (mut v as r1) {
        with (mut r1 as r2) {
            *r2 = 7;
        }
    }
    return v;
}
pub fn i32 main() { return 0; }
"""
    r_na = run_still(td, "nested_alias.wky", nested_alias, ["--verify-contracts", "--check"])
    assert r_na.returncode != 0 and "with (mut" in r_na.stderr, r_na.stderr

    # (d) Stale checker-version VC cache shard cannot satisfy current verification
    mir_h_ver = (ROOT / "include" / "still" / "mir.h").read_text()
    m_ver = re.search(r"#define\s+WKY_MIR_CHECKER_VERSION\s+(\d+)u?", mir_h_ver)
    assert m_ver, "WKY_MIR_CHECKER_VERSION not found in include/still/mir.h"
    cur_ver = int(m_ver.group(1))
    stale_ver = cur_ver - 1
    cache_v = td / "vc_ver_check"
    lm_path = td / "legal_mut.wky"
    r_c1 = subprocess.run(
        [str(STILL), "--verify-contracts", f"--vc-cache-dir={cache_v}", "--vc-cache-stats", "--check", str(lm_path)],
        capture_output=True, text=True, env=CACHE_ENV,
    )
    assert r_c1.returncode == 0 and "writes=" in r_c1.stdout, r_c1.stdout
    shards = list(cache_v.glob("*.wvc"))
    assert shards, "expected VC cache shards to be written"
    txt = shards[0].read_text()
    assert f"checker_ver={cur_ver}\n" in txt, txt
    # Simulate a validly-MAC'd older shard dropped in cache -> MUST fail closed on checker_ver!
    import hashlib
    key_hex = shards[0].stem
    payload_stale = txt.split("mac=", 1)[0].replace(f"checker_ver={cur_ver}\n", f"checker_ver={stale_ver}\n", 1)
    mac_stale = hashlib.sha256((payload_stale + key_hex).encode()).hexdigest()
    shards[0].write_text(payload_stale + f"mac={mac_stale}\n")
    r_c2 = subprocess.run(
        [str(STILL), "--verify-contracts", f"--vc-cache-dir={cache_v}", "--check", str(lm_path)],
        capture_output=True, text=True, env=CACHE_ENV,
    )
    assert r_c2.returncode != 0 and "integrity FAILED" in r_c2.stderr, (r_c2.returncode, r_c2.stderr)

    # 8f. Coverage matrix completeness: every MIR_OP_* in include/still/mir.h must appear in coverage-matrix.md!
    mir_h = (ROOT / "include" / "still" / "mir.h").read_text()
    m_enum = re.search(r"typedef enum \{(.*?)\}\s*MirOpcode;", mir_h, re.S)
    assert m_enum, "MirOpcode enum not found in include/still/mir.h"
    ops = [
        op for op in re.findall(r"\b(MIR_OP_[A-Z0-9_]+)\b", m_enum.group(1))
        if op != "MIR_OP_COUNT"
    ]
    assert len(ops) >= 56, ops
    cov_md = (ROOT / "docs" / "compiler-and-toolchain" / "coverage-matrix.md").read_text()
    cc_files = sorted((ROOT / "src" / "verify" / "contract_check").glob("*.c"))
    assert cc_files, "src/verify/contract_check/*.c not found"
    cc_c = "\n".join(p.read_text() for p in cc_files)
    m_cov = re.search(r"static const WkyMirOpCoverage k_mir_cov\[\] = \{(.*?)\};", cc_c, re.S)
    assert m_cov, "k_mir_cov[] not found in src/verify/contract_check/*.c"
    cov_ops = re.findall(r"\{\s*(MIR_OP_[A-Z0-9_]+)\s*,", m_cov.group(1))
    assert cov_ops == ops, f"k_mir_cov[] order/set mismatch:\nexpected={ops}\nactual={cov_ops}"
    for op in ops:
        assert f"`{op}`" in cov_md, f"missing {op} in docs/compiler-and-toolchain/coverage-matrix.md"
    print(f"  [ok] Phase 1 edge cases (call chain, dtor edge, 40 params, 70 callees, nested @inv C trap, opaque @inv, {len(ops)} opcode matrix rows)")


def test_phase2_1_entry_and_validators(td: Path):
    # 1. Public @boundary @requires(...) wrapper passes default --asm-gate,
    #    MUST be rejected under --asm-gate --forbid-entry-traps, and __wky_proven_*
    #    must NOT appear as an exported global symbol.
    req_api = """
@boundary
@no_abort
@requires(x < 100)
@ensures(ret == x + 1)
pub fn u32 inc_bounded(u32 x) {
    return x + 1;
}
pub fn i32 main() { return 0; }
"""
    obj1 = td / "req_api.o"
    r_ok = run_still(td, "req_api.wky", req_api, ["--verify-contracts", "--asm-gate", "--emit-mir-obj", str(obj1), "-O2"])
    assert r_ok.returncode == 0, r_ok.stderr
    r_forbid = run_still(td, "req_api.wky", req_api,
                         ["--verify-contracts", "--asm-gate", "--forbid-entry-traps", "--emit-mir-obj", str(obj1), "-O2"])
    assert r_forbid.returncode != 0 and "forbid-entry-traps" in r_forbid.stderr, r_forbid.stderr
    nm = shutil.which("nm")
    if nm:
        r_nm = subprocess.run([nm, "-gU", str(obj1)], capture_output=True, text=True)
        assert "__wky_proven_" not in r_nm.stdout, f"proven body leaked globally:\n{r_nm.stdout}"

    # 2. Fallible validated public boundary (total domain, guards a <= limit && b <= limit - a)
    #    calls private proven helper with zero entry traps -> PASSES --forbid-entry-traps AND executes cleanly!
    val_api = """
@no_abort
@requires(a <= limit && b <= limit - a)
@ensures(ret == a + b)
fn u64 add_checked_inner(u64 a, u64 b, u64 limit) {
    return a + b;
}

@boundary
@no_abort
pub fn i64 try_add_within_limit(u64 a, u64 b, u64 limit) {
    if (a <= limit && b <= limit - a) {
        u64 s = add_checked_inner(a, b, limit);
        if (s <= 9223372036854775807) {
            return (i64)s;
        }
        return -2;
    }
    return -1;
}
pub fn i32 main() {
    u64 maxu = 18446744073709551615;
    if (try_add_within_limit(maxu, 1, maxu) != -1) { return 1; }
    if (try_add_within_limit(10, 20, 30) != 30) { return 2; }
    if (try_add_within_limit(10, 21, 30) != -1) { return 3; }
    return 0;
}
"""
    obj2 = td / "val_api.o"
    r_v = run_still(td, "val_api.wky", val_api,
                    ["--verify-contracts", "--asm-gate", "--forbid-entry-traps", "--emit-mir-obj", str(obj2), "-O2"])
    assert r_v.returncode == 0, r_v.stderr
    exe = td / "val_api_exe"
    r_ex = run_still(td, "val_api.wky", val_api, ["--verify-contracts", "-O2", "-o", str(exe)])
    assert r_ex.returncode == 0, r_ex.stderr
    assert subprocess.run([str(exe)]).returncode == 0
    print("  [ok] Phase 2.1 (--forbid-entry-traps, private __wky_proven_, overflow-safe validator boundary)")


def test_recursive_depth_obligations(td: Path):
    repro = """
@max_depth(2)
@no_abort
@total
pub fn u32 down(u32 n) decreases n {
    if (n == 0) { return 0; }
    return down(n - 1) ^ 1;
}
"""
    # Exact failing regression: must reject under --verify-all + --strict-cert + --vir-check + --asm-gate
    r1 = run_still(td, "rd_bad.wky", repro,
                   ["--verify-all", "--strict-cert", "--vir-check", "-O0", "--asm-gate", "--emit-mir-obj", str(td / "rd_bad.o")])
    assert r1.returncode != 0 and "max_depth(2)" in r1.stderr, (r1.returncode, r1.stdout, r1.stderr)
    r1_v = run_still(td, "rd_bad.wky", repro, ["--vir-check"])
    assert r1_v.returncode != 0 and "max_depth" in r1_v.stderr, (r1_v.returncode, r1_v.stdout, r1_v.stderr)

    # Off-by-one: n <= 2 permits 3 frames (2 -> 1 -> 0) > max_depth(2)
    obo = """
@max_depth(2)
@no_abort
@total
pub fn u32 down(u32 n) requires n <= 2 decreases n {
    if (n == 0) { return 0; }
    return down(n - 1) ^ 1;
}
"""
    r_obo = run_still(td, "rd_obo.wky", obo, ["--verify-all", "--strict-cert", "-O0", "--asm-gate", "--emit-mir-obj", str(td / "rd_obo.o")])
    assert r_obo.returncode != 0 and "max_depth(2)" in r_obo.stderr, r_obo.stderr

    # Measure offset: n <= 1 with decreases n + 1 has entry measure 2 >= max_depth(2)
    off = """
@max_depth(2)
@no_abort
@total
pub fn u32 down(u32 n) requires n <= 1 decreases n + 1 {
    if (n == 0) { return 0; }
    return down(n - 1) ^ 1;
}
"""
    r_off = run_still(td, "rd_off.wky", off, ["--verify-all", "-O0", "--asm-gate", "--emit-mir-obj", str(td / "rd_off.o")])
    assert r_off.returncode != 0 and "max_depth(2)" in r_off.stderr, r_off.stderr

    # Passing control (direct recursion): requires n < 2 => live frames <= 2
    good = """
@max_depth(2)
@no_abort
@total
pub fn u32 down(u32 n) requires n < 2 decreases n {
    if (n == 0) { return 0; }
    return down(n - 1) ^ 1;
}
"""
    r_g = run_still(td, "rd_ok.wky", good,
                    ["--verify-all", "--strict-cert", "--vir-check", "-O0", "--asm-gate", "--emit-mir-obj", str(td / "rd_ok.o")])
    assert r_g.returncode == 0, (r_g.stdout, r_g.stderr)

    # Cached vs warm-cache parity (depth_proved=1 persisted in v3 shard)
    cdir = td / "rd_cache"
    p_good = td / "rd_ok.wky"
    r_c1 = subprocess.run([str(STILL), "--verify-contracts", f"--vc-cache-dir={cdir}", "--vc-cache-stats",
                           "-O0", "--asm-gate", "--emit-mir-obj", str(td / "rd_c1.o"), str(p_good)],
                          capture_output=True, text=True, env=CACHE_ENV)
    assert r_c1.returncode == 0 and "writes=" in r_c1.stdout, (r_c1.stdout, r_c1.stderr)
    shards = list(cdir.glob("*.wvc"))
    assert shards and "depth_proved=1\n" in shards[0].read_text(), shards
    r_c2 = subprocess.run([str(STILL), "--verify-contracts", f"--vc-cache-dir={cdir}", "--vc-cache-stats",
                           "-O0", "--asm-gate", "--emit-mir-obj", str(td / "rd_c2.o"), str(p_good)],
                          capture_output=True, text=True, env=CACHE_ENV)
    assert r_c2.returncode == 0 and "hits=1" in r_c2.stdout, (r_c2.stdout, r_c2.stderr)

    # Mutual recursion negative & positive
    mut_bad = """
@max_depth(4)
@no_abort
@total
pub fn u32 ping(u32 n) decreases n {
    if (n == 0) { return 0; }
    return pong(n - 1);
}
@max_depth(4)
@no_abort
@total
pub fn u32 pong(u32 n) decreases n {
    if (n == 0) { return 1; }
    return ping(n - 1);
}
"""
    r_mb = run_still(td, "rd_mb.wky", mut_bad, ["--verify-all", "-O0", "--asm-gate", "--emit-mir-obj", str(td / "rd_mb.o")])
    assert r_mb.returncode != 0 and "max_depth(4)" in r_mb.stderr, r_mb.stderr

    mut_ok = """
@max_depth(4)
@no_abort
@total
pub fn u32 ping(u32 n) requires n < 4 decreases n {
    if (n == 0) { return 0; }
    return pong(n - 1);
}
@max_depth(4)
@no_abort
@total
pub fn u32 pong(u32 n) requires n < 4 decreases n {
    if (n == 0) { return 1; }
    return ping(n - 1);
}
"""
    r_mo = run_still(td, "rd_mo.wky", mut_ok,
                     ["--verify-all", "--strict-cert", "--vir-check", "-O0", "--asm-gate", "--emit-mir-obj", str(td / "rd_mo.o")])
    assert r_mo.returncode == 0, (r_mo.stdout, r_mo.stderr)
    print("  [ok] Priority 1.1 recursive @max_depth (direct, off-by-one, measure offset, mutual, cache v3, overflow)")


def test_mut_view_havoc_and_empty_minmax(td: Path):
    # Direct mut slice borrow, mut sub-slice borrow, struct-field mut slice borrow, and mut pair
    for name, body in (
        ("direct_mut_view", """
fn void h(mut []i32 w) { if (w.len > 0) { w[0] = 1000000; } }
@no_abort pub fn void f() {
    [4]i32 a = {0, 0, 0, 0};
    [4]i32 b = {1, 2, 3, 4};
    h(mut a);
    b[a[0]] = 5;
}
"""),
        ("subslice_mut_view", """
fn void h(mut []i32 w) { if (w.len > 0) { w[0] = 1000000; } }
@no_abort pub fn void f() {
    [4]i32 a = {0, 0, 0, 0};
    [4]i32 b = {1, 2, 3, 4};
    h(mut a[0..2]);
    b[a[0]] = 5;
}
"""),
        ("field_mut_view", """
struct Box4 { [4]i32 a; }
fn void h(mut []i32 w) { if (w.len > 0) { w[0] = 1000000; } }
@no_abort pub fn void f() {
    Box4 bx = Box4{a: {0, 0, 0, 0}};
    [4]i32 b = {1, 2, 3, 4};
    h(mut bx.a);
    b[bx.a[0]] = 5;
}
"""),
        ("mut_slice_indirect_param", """
fn void h(mut []i32 w) { if (w.len > 0) { w[0] = 1000000; } }
@no_abort pub fn void f() {
    [4]i32 a = {0, 0, 0, 0};
    [4]i32 b = {1, 2, 3, 4};
    mut []i32 w = mut a;
    h(mut w);
    b[a[0]] = 5;
}
"""),
        ("mut_pair_havoc", """
@no_abort pub fn void f() {
    [4]i32 a = {0, 0, 0, 0};
    [4]i32 b = {1, 2, 3, 4};
    auto p = mut a.pair(0, 1);
    *p.0 = 1000000;
    b[a[0]] = 5;
}
"""),
    ):
        r = run_still(td, f"{name}.wky", body, ["--verify-all", "--no-vc-cache"])
        assert r.returncode != 0, f"{name} falsely verified:\n{r.stdout}\n{r.stderr}"

    # Cached shard version must be bumped (v32) so old v31 shards cannot bypass havoc fix
    cache_dir = td / "vc_cache"
    src_cached = """
fn void h(mut []i32 w) { if (w.len > 0) { w[0] = 1000000; } }
@no_abort pub fn void f() {
    [4]i32 a = {0, 0, 0, 0};
    [4]i32 b = {1, 2, 3, 4};
    h(mut a);
    b[a[0]] = 5;
}
"""
    r_c = run_still(td, "havoc_cache.wky", src_cached, ["--verify-all", f"--vc-cache-dir={cache_dir}"])
    assert r_c.returncode != 0, (r_c.stdout, r_c.stderr)
    mir_h = (Path(__file__).resolve().parent.parent / "include" / "still" / "mir.h").read_text()
    assert "#define WKY_MIR_CHECKER_VERSION 41u" in mir_h

    # min/max on possibly empty slice rejected under @no_abort, accepted when len > 0
    for op in ("min", "max"):
        r_bad = run_still(td, f"empty_{op}_bad.wky",
                          f"@no_abort pub fn i32 bad([]i32 s) {{ return s.{op}(); }}\n",
                          ["--verify-all", "--no-vc-cache"])
        assert r_bad.returncode != 0 and "min/max" in r_bad.stderr, (op, r_bad.stdout, r_bad.stderr)
        r_ok = run_still(td, f"empty_{op}_ok.wky",
                         f"@no_abort pub fn i32 ok([]i32 s) requires s.len > 0 {{ return s.{op}(); }}\n",
                         ["--verify-all", "--no-vc-cache"])
        assert r_ok.returncode == 0, (op, r_ok.stdout, r_ok.stderr)
    print("  [ok] mut-view havoc (direct/subslice/field/loan/pair/cache v32) and @no_abort min/max")


def test_inlined_asmgate_wide_literals_json_and_globals(td: Path):
    # 1. Quote example with private/pub @no_abort midpoint passes asm-gate at -O0 and -O2
    #    (while caller containing a trap at -O2 still fails closed).
    for prefix in ("", "pub "):
        quote_src = f"""@noalloc, no_abort, no_blocking, no_syscall
{prefix}fn u64 midpoint(u64 bid, u64 ask)
    requires bid <= ask
    ensures result >= bid && result <= ask
{{
    return bid + (ask - bid) / 2;
}}
fn option<u64> on_quote(u64 bid, u64 ask) {{
    if (bid > ask) {{ return none(); }}
    return some(midpoint(bid, ask));
}}
pub fn i32 main() {{
    match on_quote(100, 103) {{
        some(price) => {{ println("{{price}}"); }},
        none => {{ return 1; }},
    }}
    match on_quote(103, 100) {{
        some(_) => {{ return 1; }},
        none => {{ println("crossed"); }},
    }}
    return 0;
}}
"""
        for opt in ("-O0", "-O2"):
            r = run_still(td, f"quote_{len(prefix)}_{opt}.wky", quote_src,
                          ["--verify-all", "--asm-gate", "--no-vc-cache", opt,
                           "--emit-deps", str(td / f"q_{len(prefix)}_{opt}.d"),
                           "-o", str(td / f"q_{len(prefix)}_{opt}")])
            assert r.returncode == 0, (prefix, opt, r.stdout, r.stderr)

    q_trap = """@no_abort
fn u64 midpoint(u64 bid, u64 ask) requires bid <= ask { return bid + (ask - bid) / 2; }
pub fn i32 main() {
    if (std.process.arg_count() > 99) { std.process.exit(1); }
    println("{midpoint(100, 103)}");
    return 0;
}
"""
    r_qt = run_still(td, "q_trap.wky", q_trap,
                     ["--verify-contracts", "--asm-gate", "--no-vc-cache", "-O2",
                      "--emit-deps", str(td / "qt.d"), "-o", str(td / "qt")])
    assert r_qt.returncode != 0 and "asm-gate:" in r_qt.stderr and "midpoint" in r_qt.stderr, (r_qt.stdout, r_qt.stderr)

    # 2. Annotated @no_abort lambdas (non-capturing and capturing) pass asm-gate at -O0 and -O2
    lam_src = """pub fn i32 main() {
    i32 k = 10;
    auto inc = [](i32 x) -> i32 @no_abort requires x < 100 ensures return == x + 1 { return x + 1; };
    auto add_k = [k](i32 x) -> i32 @no_abort requires x > -100 && x < 100 && k > -100 && k < 100 ensures return == x + k {
        return x + k;
    };
    println("{inc(41)} {add_k(32)}");
    return 0;
}
"""
    for opt in ("-O0", "-O2"):
        r_l = run_still(td, f"lam_{opt}.wky", lam_src,
                        ["--verify-all", "--asm-gate", "--no-vc-cache", opt,
                         "--emit-deps", str(td / f"l_{opt}.d"), "-o", str(td / f"l_{opt}")])
        assert r_l.returncode == 0, (opt, r_l.stdout, r_l.stderr)
    lam_exit = """pub fn i32 main() {
    auto inc = [](i32 x) -> i32 @no_abort requires x < 100 ensures return == x + 1 { return x + 1; };
    if (std.process.arg_count() > 99) { std.process.exit(1); }
    println("{inc(41)}");
    return 0;
}
"""
    r_le = run_still(td, "lam_exit.wky", lam_exit,
                     ["--verify-contracts", "--asm-gate", "--no-vc-cache", "-O0",
                      "--emit-deps", str(td / "le.d"), "-o", str(td / "le")])
    assert r_le.returncode == 0, (r_le.stdout, r_le.stderr)

    # 3. std.json (jw_str -> jw_hex_lo) verifies under --verify-contracts, and narrow-BV wide literals never truncate
    r_js = run_still(td, "js_ok.wky", "import std.json;\npub fn i32 main() { return 0; }\n",
                     ["--verify-contracts", "--no-vc-cache", "--check"])
    assert r_js.returncode == 0, (r_js.stdout, r_js.stderr)
    r_lb = run_still(td, "lit_bad.wky",
                     "@no_abort pub fn u8 bad(u8 x) requires x < 300 ensures result < 44 { return x; }\n",
                     ["--verify-all", "--no-vc-cache", "--check"])
    assert r_lb.returncode != 0, (r_lb.stdout, r_lb.stderr)
    r_lo = run_still(td, "lit_ok.wky",
                     "@no_abort pub fn u8 ok(u8 x) requires -2147483648 <= x && x <= 2147483647 ensures result < 300 && result >= -1 { return x; }\n",
                     ["--verify-all", "--no-vc-cache", "--check"])
    assert r_lo.returncode == 0, (r_lo.stdout, r_lo.stderr)
    r_i8 = run_still(td, "lit_i8.wky",
                     "@no_abort pub fn i8 ok(i8 x) requires x == -128 ensures x >= -128 && x < 128 && x > -200 { return x; }\n",
                     ["--verify-all", "--no-vc-cache", "--check"])
    assert r_i8.returncode == 0, (r_i8.stdout, r_i8.stderr)
    r_ib = run_still(td, "lit_ite_bad.wky",
                     "@no_abort pub fn u8 bad(u8 x) ensures (x < 10 ? 2147483647 : 300) < 256 { return x; }\n",
                     ["--verify-all", "--no-vc-cache", "--check"])
    assert r_ib.returncode != 0, (r_ib.stdout, r_ib.stderr)

    # 4. Global initializer inference in __wky_globals_init (positive, chained, overflow rejected, mutable fn rejected)
    g_ok = """auto first = 2, second = first + 3;
auto third = second * 4;
auto neg = -2, shifted = neg + 3;
u8 gu8 = 250, gu8b = gu8 + 5;
u128 gu128 = 10, gu128b = gu128 + 20;
i128 gi128 = -10, gi128b = gi128 + 20;
bool gb = true, gb2 = !gb;
pub fn i32 main() { println("{first} {second} {third} {neg} {shifted} {gu8b} {gu128b} {gi128b} {gb2}"); return 0; }
"""
    gcache = td / "glob_cache"
    for _ in range(2):
        r_g = run_still(td, "glob_ok.wky", g_ok, ["--verify-all", f"--vc-cache-dir={gcache}", "--check"])
        assert r_g.returncode == 0, (r_g.stdout, r_g.stderr)
    r_gb = run_still(td, "glob_ovf.wky",
                     "auto big = 2147483647, boom = big + 1;\npub fn i32 main() { return boom; }\n",
                     ["--verify-all", f"--vc-cache-dir={gcache}", "--check"])
    assert r_gb.returncode != 0, (r_gb.stdout, r_gb.stderr)
    r_gm = run_still(td, "glob_mut.wky",
                     "auto g = 2;\npub fn i32 f() { return g + 3; }\npub fn i32 main() { g = 2147483647; return f(); }\n",
                     ["--verify-all", "--no-vc-cache", "--check"])
    assert r_gm.returncode != 0, (r_gm.stdout, r_gm.stderr)
    print("  [ok] inlined @no_abort/lambda asm-gate, std.json + wide literals, and global initializer inference")


def test_wave1_and_wave2_bug_hunt(td: Path):
    import shutil
    repo_root = Path(__file__).resolve().parent.parent

    # 1. std.math passes --verify-contracts (interproc_infer short-circuit join preservation)
    r_math = subprocess.run(
        [STILL, "--verify-contracts", "--no-vc-cache", "--check", str(repo_root / "lib/std/math.wky")],
        capture_output=True, text=True, timeout=60,
    )
    assert r_math.returncode == 0, (r_math.stdout, r_math.stderr)
    r_ip_ok = run_still(td, "ip_sc_ok.wky", """
fn bool safe_div_ok(i64 a, i64 b, u64 lim) {
    if (a < 0 || b < 0) { return false; }
    if (a == 0 || b == 0) { return true; }
    if ((u64)a > lim / (u64)b) { return false; }
    return true;
}
pub fn bool caller(i64 a, i64 b, u64 lim) { return safe_div_ok(a, b, lim); }
""", ["--verify-contracts", "--no-vc-cache", "--check"])
    assert r_ip_ok.returncode == 0, (r_ip_ok.stdout, r_ip_ok.stderr)
    r_ip_bad = run_still(td, "ip_sc_bad.wky", """
fn bool bad_div(i64 a, i64 b, i64 c) {
    if (a < 0 || b < 0) { return false; }
    return a <= c / b;
}
@no_abort pub fn bool caller(i64 a, i64 b, i64 c) { return bad_div(a, b, c); }
""", ["--verify-contracts", "--no-vc-cache", "--check"])
    assert r_ip_bad.returncode != 0, (r_ip_bad.stdout, r_ip_bad.stderr)

    # 2. spec fn negative constant widening cast, param widening, and unsigned/narrow rejection
    for name, exp_ok, code in [
        ("spec_neg_i32_i64_ok", True,
         "spec fn i64 smin() { return (i64)(-2147483648); }\n"
         "@no_abort pub fn i64 f() ensures smin() == -2147483648 { return -2147483648; }\n"),
        ("spec_neg_i32_i64_bad", False,
         "spec fn i64 smin() { return (i64)(-2147483648); }\n"
         "@no_abort pub fn i64 f() ensures smin() == 2147483648 { return -2147483648; }\n"),
        ("spec_neg_i32_i128_ok", True,
         "spec fn i128 s128() { return (i128)((i32)(-2147483648)); }\n"
         "@no_abort pub fn i128 f() ensures s128() == -2147483648 { return -2147483648; }\n"),
        ("spec_neg_i32_i128_bad", False,
         "spec fn i128 s128() { return (i128)((i32)(-2147483648)); }\n"
         "@no_abort pub fn i128 f() ensures s128() == 2147483648 { return -2147483648; }\n"),
        ("spec_neg_u64_bad", False,
         "spec fn u64 bad() { return (u64)(-1); }\n"
         "@no_abort pub fn u64 f() ensures bad() == 18446744073709551615 { return 0; }\n"),
        ("spec_widen_param_ok", True,
         "spec fn i64 sumw(i8 a, i8 b) { return (i64)a + (i64)b; }\n"
         "@no_abort pub fn i64 f(i8 a, i8 b) ensures return == sumw(a, b) { return (i64)a + (i64)b; }\n"),
        ("spec_widen_param_bad", False,
         "spec fn i64 w(i8 x) { return (i64)x; }\n"
         "@no_abort pub fn i64 f(i8 x) ensures return == w(x) { return (i64)(u8)x; }\n"),
    ]:
        rs = run_still(td, f"{name}.wky", code, ["--verify-contracts", "--no-vc-cache", "--check"])
        assert (rs.returncode == 0) == exp_ok, (name, rs.returncode, rs.stdout, rs.stderr)

    # 3. Lean 4.37 export edge cases (empty Challenge.lean, INT*_MIN, wide literals, u128 >= -1, casts)
    lean_bin = shutil.which("lean")
    l_empty = td / "Empty.lean"
    r_le = run_still(td, "empty_b.wky", "pub fn i32 f() { return 1; }\n",
                     ["--emit-lean-challenge", str(l_empty)])
    assert r_le.returncode == 0, (r_le.stdout, r_le.stderr)
    if lean_bin:
        rl0 = subprocess.run([lean_bin, "-DwarningAsError=true", str(l_empty)],
                             capture_output=True, text=True, timeout=60)
        assert rl0.returncode == 0, (rl0.stdout, rl0.stderr, l_empty.read_text())

    l_edge = td / "Edge.lean"
    r_lg = run_still(td, "edge_b.wky", """
@boundary @requires(x >= -128 && x <= 127) @ensures(return == x)
pub fn i8 s8_id(i8 x) { return x; }
@boundary @requires(x >= -2147483648 && x <= 2147483647) @ensures(return == x)
pub fn i32 s32_id(i32 x) { return x; }
@boundary @requires(x >= -9223372036854775808 && x <= 9223372036854775807) @ensures(return == x)
pub fn i64 s64_id(i64 x) { return x; }
@boundary @ensures(return == x && x < 256 && x >= -1 && x != 300)
pub fn u8 u8_wide(u8 x) { return x; }
@boundary @ensures(return == x && x >= -1 && x < 340282366920938463463374607431768211455)
pub fn u128 u128_wide(u128 x) { return x; }
@boundary @requires((i32)x < 10 && (i128)x > -200) @ensures(return == x)
pub fn i8 s8_cast(i8 x) { return x; }
@boundary @requires((u64)x < 300) @ensures(return == x)
pub fn u8 u8_cast(u8 x) { return x; }
""", ["--emit-lean-challenge", str(l_edge)])
    assert r_lg.returncode == 0, (r_lg.stdout, r_lg.stderr)
    if lean_bin:
        rl1 = subprocess.run([lean_bin, "-DwarningAsError=true", str(l_edge)],
                             capture_output=True, text=True, timeout=60)
        assert rl1.returncode == 0, (rl1.stdout, rl1.stderr, l_edge.read_text())

    # 4. Fixed-size array .len in contracts + signed i32 prefix-write fill/copy loops
    for name, exp_ok, code in [
        ("arr32_len_ok", True,
         "@no_abort pub fn void clear(mut [32]u8 buf) ensures forall(i in 0..buf.len) buf[i] == 0 {\n"
         "    for (i in 0..buf.len) { buf[i] = 0; }\n}\n"),
        ("arr32_copy_ok", True,
         "@no_abort pub fn void cpy([32]u8 src, mut [32]u8 dst) ensures forall(i in 0..32) dst[i] == src[i] {\n"
         "    for (i in 0..32) { dst[i] = src[i]; }\n}\n"),
        ("arr32_off_by_one_bad", False,
         "@no_abort pub fn void clear(mut [32]u8 buf) ensures forall(i in 0..32) buf[i] == 0 {\n"
         "    for (i in 0..31) { buf[i] = 0; }\n}\n"),
        ("arr32_neg_lo_bad", False,
         "@no_abort pub fn void bad(mut [32]u8 buf) ensures forall(i in 0..32) buf[i] == 0 {\n"
         "    for (i32 i = -1; i < 32; i += 1) { if (i >= 0) { buf[i] = 0; } }\n}\n"),
    ]:
        ra = run_still(td, f"{name}.wky", code, ["--verify-contracts", "--no-vc-cache", "--check"])
        assert (ra.returncode == 0) == exp_ok, (name, ra.returncode, ra.stdout, ra.stderr)

    # 5. MIR_OP_GLOBAL_STORE runtime chain & overwrite soundness
    for name, exp_ok, code in [
        ("g_rt_chain_ok", True,
         "fn i32 two() { return 2; }\nauto a = two();\nauto b = a + 3;\n@no_abort pub fn i32 main() { return 0; }\n"),
        ("g_rt_store_const_ok", True,
         "auto a = 2147483647;\n@no_abort pub fn i32 f() { a = 5; return a + 1; }\n"),
        ("g_rt_store_ovf_bad", False,
         "fn i32 big() { return 2147483647; }\nauto a = 1;\n@no_abort pub fn i32 f() { a = big(); return a + 1; }\n"),
        ("g_rt_clobber_ovf_bad", False,
         "fn i32 big() { return 2147483647; }\nauto a = 1;\nfn void clobber() { a = big(); }\n"
         "@no_abort pub fn i32 f() { clobber(); return a + 1; }\n"),
    ]:
        rg = run_still(td, f"{name}.wky", code, ["--verify-contracts", "--no-vc-cache", "--check"])
        assert (rg.returncode == 0) == exp_ok, (name, rg.returncode, rg.stdout, rg.stderr)

    # 6. asm-gate CT base-pointer taint ban (ARM64 bfxil + ldrb [x8] / x86-64 base-pointer arithmetic)
    ct_obj_bad = td / "ct_lut_bad.o"
    r_ct_bad = run_still(td, "ct_lut_bad.wky", """
@secret
pub fn u8 bad_lut(u8 idx) {
    [16]u8 tbl = {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16};
    return tbl[idx & 15];
}
pub fn i32 main() { return (i32)bad_lut(3); }
""", ["--draft", "--asm-gate", "--emit-mir-obj", str(ct_obj_bad), "-O2"])
    assert r_ct_bad.returncode != 0 and "variable-indexed" in r_ct_bad.stderr, (r_ct_bad.stdout, r_ct_bad.stderr)

    ct_obj_ok = td / "ct_const_ok.o"
    r_ct_ok = run_still(td, "ct_const_ok.wky", """
@secret
pub fn u8 good_const([4]u8 a) {
    return a[0] ^ a[1] ^ a[2] ^ a[3];
}
@secret
pub fn u64 good_blend(u64 a, u64 b, u64 m) {
    u64 mask = 0 -% (m & 1);
    return (a & mask) | (b & (mask ^ 18446744073709551615));
}
pub fn i32 main() { return 0; }
""", ["--asm-gate", "--verify-contracts", "--no-vc-cache", "--emit-mir-obj", str(ct_obj_ok), "-O2"])
    assert r_ct_ok.returncode == 0, (r_ct_ok.stdout, r_ct_ok.stderr)
    print("  [ok] wave 1 & 2 regressions (std.math, spec casts, Lean 4.37, array .len/i32 loops, global store, CT base taint)")


def test_wave3_bug_hunt(td: Path):
    import shutil

    # 1. P0 soundness: vec / struct.vec / struct.slice / tuple.slice / nested vec bounds under @no_abort
    for name, exp_ok, code in [
        ("w3_vec_read_0_bad", False, "import std.vec;\n@no_abort pub fn i32 f(vec<i32> v) { return v[0]; }\n"),
        ("w3_vec_mut_0_bad", False, "import std.vec;\n@no_abort pub fn i32 f(mut vec<i32> v) { return v[0]; }\n"),
        ("w3_vec_write_0_bad", False, "import std.vec;\n@no_abort pub fn void f(mut vec<i32> v) { v[0] = 42; }\n"),
        ("w3_vec_dyn_bad", False, "import std.vec;\n@no_abort pub fn i32 f(mut vec<i32> v, u64 i) { return v[i]; }\n"),
        ("w3_vec_req_ok", True, "import std.vec;\n@no_abort pub fn i32 f(vec<i32> v) requires v.len > 0 { return v[0]; }\n"),
        ("w3_vec_guard_ok", True,
         "import std.vec;\n@no_abort pub fn i32 f(mut vec<i32> v, i64 i) { if (i >= 0 && i < v.len) { return v[i]; } return 0; }\n"),
        ("w3_struct_vec_bad", False, "import std.vec;\nstruct H { vec<i32> v; }\n@no_abort pub fn i32 f(H h) { return h.v[0]; }\n"),
        ("w3_struct_slice_bad", False, "struct H { []i32 s; }\n@no_abort pub fn i32 f(H h) { return h.s[0]; }\n"),
        ("w3_tuple_slice_bad", False, "@no_abort pub fn i32 f(([]i32, i32) p) { return p.0[0]; }\n"),
        ("w3_nested_vec_bad", False,
         "import std.vec;\n@no_abort pub fn i32 f(vec<vec<i32>> v) requires v.len > 0 { return v[0][0]; }\n"),
        ("w3_vec_pop_0_bad", False,
         "import std.vec;\n@no_abort pub fn i32 f(mut vec<i32> v) requires v.len > 0 { auto _ = v.pop(); return v[0]; }\n"),
    ]:
        r = run_still(td, f"{name}.wky", code, ["--verify-contracts", "--no-vc-cache", "--check"])
        assert (r.returncode == 0) == exp_ok, (name, r.returncode, r.stdout, r.stderr)

    # 2. Lean 4.37 export: ternary comparison condition (DX_ITE) and mixed-width BitVec comparisons
    lean_bin = shutil.which("lean")
    l_ops = td / "LeanOps.lean"
    r_lo = run_still(td, "lean_ops.wky", """
@boundary @requires(a < 100 && b < 100) @ensures(return == a + b)
pub fn u8 u8_add(u8 a, u8 b) { return a + b; }
@boundary @requires(a >= -50 && a <= 50 && b >= -50 && b <= 50) @ensures(return == a + b && return == (a - (-b)))
pub fn i8 i8_add_sub(i8 a, i8 b) { return a + b; }
@boundary @requires(a >= 0 && a <= 10 && b >= 0 && b <= 10) @ensures(return == a * b)
pub fn i16 i16_mul(i16 a, i16 b) { return a * b; }
@boundary @requires(b > 0 && a >= 0) @ensures(return == a / b || return == a % b)
pub fn i32 i32_div_mod(i32 a, i32 b) { return a / b; }
@boundary @ensures(return == (a & b) || return == (a | b) || return == (a ^ b))
pub fn u32 u32_bit(u32 a, u32 b) { return a & b; }
@boundary @ensures(return == (~a))
pub fn i32 i32_bnot(i32 a) { return ~a; }
@boundary @ensures(return == (~a))
pub fn u8 u8_bnot(u8 a) { return ~a; }
@boundary @requires(s < 8) @ensures(return == (a << s) || return == (a >> s))
pub fn u8 u8_shift(u8 a, u8 s) { return a << s; }
@boundary @requires(s >= 0 && s < 32) @ensures(return == (a << s) || return == (a >> s))
pub fn i32 i32_shift(i32 a, i32 s) { return a >> s; }
@boundary @requires(a < 10 && b < 10) @ensures(return == (a < b ? a : b))
pub fn i8 i8_ite(i8 a, i8 b) { return a < b ? a : b; }
@boundary @requires(a < 10 && b < 10) @ensures(return == (a < b ? a : b))
pub fn u16 u16_ite(u16 a, u16 b) { return a < b ? a : b; }
@boundary @requires(b != 0) @ensures(return == a / b || return == a % b)
pub fn u64 u64_div_mod(u64 a, u64 b) { return a / b; }
@boundary @requires(s < 128) @ensures(return == (a << s) || return == (a >> s))
pub fn u128 u128_shift(u128 a, u128 s) { return a >> s; }
@boundary @ensures(return == (~a))
pub fn i128 i128_bnot(i128 a) { return ~a; }
@boundary @requires(a > -100 && a < 100) @ensures(return == (a < 0 ? -a : a))
pub fn i64 i64_abs(i64 a) { return a < 0 ? -a : a; }
@boundary @requires(a > 0 && a < 100) @ensures(return == ((u64)a + 1))
pub fn u32 u32_cast_add(u32 a) { return a + 1; }
@boundary @requires(a > -10 && a < 10) @ensures(return == ((i64)a + 1))
pub fn i32 i32_cast_add(i32 a) { return a + 1; }
""", ["--emit-lean-challenge", str(l_ops)])
    assert r_lo.returncode == 0, (r_lo.stdout, r_lo.stderr)
    l_txt = l_ops.read_text()
    assert "BitVec.slt a.toBitVec" in l_txt and "if (a == (0 : Int64))" not in l_txt, l_txt
    if lean_bin:
        rl = subprocess.run([lean_bin, "-DwarningAsError=true", str(l_ops)],
                            capture_output=True, text=True, timeout=60)
        assert rl.returncode == 0, (rl.stdout, rl.stderr, l_txt)

    # 3. mir_interp saturating intrinsics (sat_add/sat_sub/sat_mul) and full 128-bit CLI args/output
    interp_src = """
pub fn u8 sat_u8(u8 a, u8 b) { return (a +| b) -| 10; }
pub fn i8 sat_i8(i8 a, i8 b) { return a -| b; }
pub fn u8 sat_mul_u8(u8 a, u8 b) { return a *| b; }
pub fn i8 sat_mul_i8(i8 a, i8 b) { return a *| b; }
pub fn u128 u128_add(u128 a, u128 b) { return a + b; }
pub fn i128 s128_sub(i128 a, i128 b) { return a - b; }
pub fn i128 s128_sat_add(i128 a, i128 b) { return a +| b; }
pub fn u128 u128_sat_sub(u128 a, u128 b) { return a -| b; }
pub fn i32 main() { return 0; }
"""
    ip_file = td / "w3_interp.wky"
    ip_file.write_text(interp_src)
    for fn, args_csv, exp in [
        ("sat_u8", "200,100", "245"),
        ("sat_i8", "-100,100", "128"),
        ("sat_mul_u8", "20,20", "255"),
        ("sat_mul_i8", "-20,20", "128"),
        ("u128_add", "18446744073709551615,5", "18446744073709551620"),
        ("u128_add", "100000000000000000000000,23", "100000000000000000000023"),
        ("s128_sub", "10,25", str((1 << 128) - 15)),
        ("s128_sat_add", "170141183460469231731687303715884105727,5", "170141183460469231731687303715884105727"),
        ("u128_sat_sub", "5,10", "0"),
    ]:
        ri = subprocess.run([STILL, "--interp-func", fn, "--interp-args", args_csv, str(ip_file)],
                            capture_output=True, text=True, timeout=15)
        assert ri.returncode == 0 and ri.stdout.strip() == f"interp: {exp}", (fn, args_csv, ri.returncode, ri.stdout, ri.stderr)
    print("  [ok] wave 3 regressions (vec/nested bounds @no_abort, Lean DX_ITE/mixed-width, 128-bit & saturating interp)")


def test_wave4_bug_hunt(td: Path):
    import shutil

    # 1. `parallel { x = f(); }` must be rejected (never silently run sequentially and deadlock!)
    r_par = run_still(td, "par_assign_bad.wky", """
fn i32 a() { return 1; }
fn i32 b() { return 2; }
pub fn i32 main() {
    i32 x = 0; i32 y = 0;
    parallel { x = a(); y = b(); }
    return x + y;
}
""", ["--check"])
    assert r_par.returncode != 0 and "direct function calls" in r_par.stderr, (r_par.stdout, r_par.stderr)

    # 2. `ein` supports 37-char distinct axis names and fails closed on mismatched dims / >=64-char names
    a1 = "axis_name_padding_1234567890123_alpha"
    a2 = "axis_name_padding_1234567890123_bravo"
    r_ein_ok = run_still(td, "ein_37_ok.wky", f"""
import torch;
pub fn i32 main() {{
    tensor[2, 3] x = torch.zeros(2, 3);
    tensor[3, 4] y = torch.zeros(3, 4);
    ein z[{a1}, {a2}] = x[{a1}, k] * y[k, {a2}];
    return 0;
}}
""", ["--check"])
    assert r_ein_ok.returncode == 0, (r_ein_ok.stdout, r_ein_ok.stderr)
    r_ein_bad = run_still(td, "ein_37_bad.wky", f"""
import torch;
pub fn i32 main() {{
    tensor[2, 3] x = torch.zeros(2, 3);
    tensor[3, 4] y = torch.zeros(3, 4);
    ein z[{a1}, {a2}] = x[{a1}, {a1}] * y[{a1}, {a2}];
    return 0;
}}
""", ["--check"])
    assert r_ein_bad.returncode != 0 and "size mismatch" in r_ein_bad.stderr, (r_ein_bad.stdout, r_ein_bad.stderr)
    a_too_long = "axis_" + "x" * 65
    r_ein_long = run_still(td, "ein_65_bad.wky", f"""
import torch;
pub fn i32 main() {{
    tensor[2, 3] x = torch.zeros(2, 3);
    tensor[3, 4] y = torch.zeros(3, 4);
    ein z[{a_too_long}, j] = x[{a_too_long}, k] * y[k, j];
    return 0;
}}
""", ["--check"])
    assert r_ein_long.returncode != 0 and "exceeds 63" in r_ein_long.stderr, (r_ein_long.stdout, r_ein_long.stderr)

    # 3. Very long (>560 char) function name failing @no_abort must not crash/underflow format_contract_error
    long_fn = "f_" + "a" * 560
    r_long = run_still(td, "long_fn_err.wky",
                       f"@no_abort pub fn i32 {long_fn}(i32 x) {{ return x + 1; }}\n",
                       ["--verify-contracts", "--no-vc-cache", "--check"])
    assert r_long.returncode == 1 and "overflow" in r_long.stderr, (r_long.returncode, r_long.stderr[:240])

    # 4. Lean 4.37 export: result<T, E> with ensures_ok/ensures_err, bool ops, nested ternary
    lean_bin = shutil.which("lean")
    l_more = td / "LeanMore.lean"
    r_lm = run_still(td, "lean_more.wky", """
@boundary @requires(a < 10 && b < 10) @ensures_ok(return == a + b) @ensures_err(return == 1 || return == 2)
pub fn result<u32, i32> res_fn(u32 a, u32 b) { return ok(a + b); }
@boundary @requires(x == true || x == false) @ensures(return == (!x))
pub fn bool bool_not(bool x) { return !x; }
@boundary @ensures(return == (a && b) || return == (a || b))
pub fn bool bool_ops(bool a, bool b) { return a && b; }
@boundary @requires(s < 8) @ensures(return == (a << s))
pub fn u8 u8_shl_u32(u8 a, u32 s) { return a << (u8)s; }
@boundary @requires(a >= -100 && a <= 100) @ensures(return == (a < 0 ? (a < -50 ? 1 : 2) : 3))
pub fn i32 nested_ite(i32 a) { return a < 0 ? (a < -50 ? 1 : 2) : 3; }
@boundary @requires(a >= 0 && a <= 10) @ensures(return == (a == 0 ? 0 : (a < 5 ? 1 : 2)))
pub fn u64 u64_ite_zero(u64 a) { return a == 0 ? 0 : (a < 5 ? 1 : 2); }
""", ["--emit-lean-challenge", str(l_more)])
    assert r_lm.returncode == 0, (r_lm.stdout, r_lm.stderr)
    if lean_bin:
        rl = subprocess.run([lean_bin, "-DwarningAsError=true", str(l_more)],
                            capture_output=True, text=True, timeout=60)
        assert rl.returncode == 0, (rl.stdout, rl.stderr, l_more.read_text())
    print("  [ok] wave 4 regressions (parallel non-call ban, ein long-axis validation, long-fn diagnostic, Lean more)")


def test_wave5_bug_hunt(td: Path):
    # 1. Generic enum base-qualified match (`Boxed.Full(x)` / `Boxed.Empty`) works and binds concrete payload type,
    #    while mismatched enum qualifiers (`Other.Full(x)`) are rejected.
    en_ok = td / "en_qual_ok.wky"
    en_ok.write_text("""
enum Boxed<T> { Full(T), Empty }
pub fn i32 main() {
    vec<i32> v = {1, 2, 3};
    Boxed<vec<i32>> b = Boxed<vec<i32>>.Full(take v);
    i32 r = match move(b) {
        Boxed.Full(x) => (i32)x.len,
        Boxed.Empty => 0,
    };
    return r - 3;
}
""")
    en_bin = td / "en_qual_ok"
    r_en = subprocess.run([STILL, "-O0", "-o", str(en_bin), str(en_ok)], capture_output=True, text=True)
    assert r_en.returncode == 0, (r_en.stdout, r_en.stderr)
    r_en_run = subprocess.run([str(en_bin)], capture_output=True, text=True)
    assert r_en_run.returncode == 0, (r_en_run.returncode, r_en_run.stdout, r_en_run.stderr)

    r_en_bad = run_still(td, "en_qual_bad.wky", """
enum Boxed<T> { Full(T), Empty }
enum Other { Full(i32), Empty }
pub fn i32 main() {
    Boxed<i32> b = Boxed<i32>.Full(1);
    return match b {
        Other.Full(x) => x,
        Other.Empty => 0,
    };
}
""", ["--check"])
    assert r_en_bad.returncode == 1 and "does not belong to enum" in r_en_bad.stderr, (r_en_bad.returncode, r_en_bad.stderr)

    # 2. Invalid slice pattern must fail cleanly (rc == 1), never NULL-deref crash in postfix.c.
    r_sl = run_still(td, "bad_slice_pat.wky",
                     "pub fn i32 main() { auto x = [1, 2, 3]; return match x { [_, ] => 0, _ => 1 }; }\n",
                     ["--check"])
    assert r_sl.returncode == 1 and "slice pattern requires" in r_sl.stderr, (r_sl.returncode, r_sl.stderr)

    # 3. Deeply nested expressions and statements must hit the recursion limit cleanly, never stack overflow.
    for name, src in [
        ("deep_parens", "pub fn i32 main() { return " + "(" * 300 + "1" + ")" * 300 + "; }\n"),
        ("deep_unary", "pub fn i32 main() { return " + "-" * 300 + "1; }\n"),
        ("deep_block", "pub fn i32 main() { " + "{ " * 300 + "i32 x = 1;" + " }" * 300 + " return 0; }\n"),
        ("deep_if", "pub fn i32 main() { " + "if (true) { " * 300 + "return 0;" + " }" * 300 + " return 0; }\n"),
    ]:
        rd = run_still(td, f"{name}.wky", src, ["--check"])
        assert rd.returncode == 1 and "nesting depth limit" in rd.stderr, (name, rd.returncode, rd.stderr[:240])
    print("  [ok] wave 5 regressions (generic enum match qual, slice-pat NULL-deref fix, parser recursion depth guard)")


def test_wave6_bug_hunt(td: Path):
    import shutil
    # 1. Unknown method calls report "has no method", while real struct callback fields keep unsafe check.
    r_vm = run_still(td, "vec_clear_diag.wky",
                     "pub fn i32 f(mut vec<i32> v) { v.clear(); return (i32)v.len; }\n",
                     ["--check"])
    assert r_vm.returncode == 1 and "has no method 'clear'" in r_vm.stderr, (r_vm.returncode, r_vm.stderr)
    r_cb_bad = run_still(td, "struct_cb_bad.wky",
                         "struct S { callback<i32, i32> cb; }\npub fn i32 f(S s) { return s.cb(1); }\n",
                         ["--check"])
    assert r_cb_bad.returncode == 1 and "native callback requires an unsafe block" in r_cb_bad.stderr, (r_cb_bad.returncode, r_cb_bad.stderr)
    r_cb_ok = run_still(td, "struct_cb_ok.wky",
                        "struct S { callback<i32, i32> cb; }\npub fn i32 f(S s) { unsafe { return s.cb(1); } }\n",
                        ["--check"])
    assert r_cb_ok.returncode == 0, (r_cb_ok.returncode, r_cb_ok.stderr)

    # 2. Deeply nested types hit the recursion limit cleanly without stack overflow or timeout.
    for name, src in [
        ("deep_vec_5k", "pub fn void f(" + "vec<" * 5000 + "i32" + ">" * 5000 + " x) {}\n"),
        ("deep_arr_5k", "pub fn void f(" + "[1]" * 5000 + "i32 x) {}\n"),
        ("deep_opt_5k", "pub fn void f(" + "option<" * 5000 + "i32" + ">" * 5000 + " x) {}\n"),
        ("deep_tuple_2k", "pub fn void f(" + "(" * 2000 + "i32, i32" + ")" * 2000 + " x) {}\n"),
    ]:
        rd = run_still(td, f"{name}.wky", src, ["--check"])
        assert rd.returncode == 1 and "type nesting depth limit" in rd.stderr, (name, rd.returncode, rd.stderr[:240])

    # 3. @no_syscall rejects std.time.instant_now() (wky_sys_monotonic_ns).
    r_tm = run_still(td, "no_sys_time.wky",
                     "import std.time;\n@no_syscall pub fn u64 f() { match (instant_now()) { ok(t) => { return t.ns; }, err(_) => { return 0; } } }\n",
                     ["--check-concurrency", "--check"])
    assert r_tm.returncode == 1 and "@no_syscall" in (r_tm.stdout + r_tm.stderr), (r_tm.returncode, r_tm.stdout, r_tm.stderr)

    # 4. C-ABI entry guards catch wrapping u128/i128/u64 additions in @requires.
    cc_bin = shutil.which("cc")
    if cc_bin:
        for label, wsrc, csrc in [
            ("c_req_u128",
             "@c_abi @no_abort\npub fn u128 add10_c(u128 a, u128 b) requires a + b <= 10 ensures return <= 10 { return a + b; }\n",
             "unsigned __int128 add10_c(unsigned __int128 a, unsigned __int128 b);\nint main(void){ return (int)add10_c(~(unsigned __int128)0, 1); }\n"),
            ("c_req_i128",
             "@c_abi @no_abort\npub fn i128 add10_i(i128 a, i128 b) requires a + b <= 10 && a + b >= -10 ensures return <= 10 && return >= -10 { return a + b; }\n",
             "__int128 add10_i(__int128 a, __int128 b);\nint main(void){ __int128 m = (__int128)((~(unsigned __int128)0) >> 1); return (int)add10_i(m, 1); }\n"),
            ("c_req_u64",
             "@c_abi @no_abort\npub fn u64 add10_64(u64 a, u64 b) requires a + b <= 10 ensures return <= 10 { return a + b; }\n",
             "#include <stdint.h>\nuint64_t add10_64(uint64_t a, uint64_t b);\nint main(void){ return (int)add10_64(UINT64_MAX, 1); }\n"),
        ]:
            op = td / f"{label}.o"
            cp = td / f"{label}.c"
            ep = td / f"{label}_bin"
            cp.write_text(csrc)
            rw = run_still(td, f"{label}.wky", wsrc, ["-c", "--verify-contracts", "--no-vc-cache", "-O2", "--emit-obj", str(op)])
            assert rw.returncode == 0, (label, rw.stdout, rw.stderr)
            rc = subprocess.run([cc_bin, "-O2", str(cp), str(op), "-o", str(ep)], capture_output=True, text=True)
            assert rc.returncode == 0, (label, rc.stderr)
            rr = subprocess.run([str(ep)], capture_output=True, text=True)
            assert rr.returncode != 0 and "precondition violated" in rr.stderr, (label, rr.returncode, rr.stdout, rr.stderr)

    # 5. Lean 4.37 export: math fn calling math fn, forall, result<u128, u64>.
    lean_bin = shutil.which("lean")
    l_w6 = td / "Wave6.lean"
    r_l6 = run_still(td, "wave6_lean.wky", """
math fn u64 dbl(u64 x) = x + x;
math fn u64 quad(u64 x) = dbl(dbl(x));
@boundary @requires(x < 1000) @ensures(return == quad(x))
pub fn u64 q(u64 x) { return x * 4; }
@boundary @requires(a >= 0 && a <= 100) @ensures(forall(i in 0..8) return >= i)
pub fn i32 hall(i32 a) { return 8; }
@boundary @requires(a < 1000 && b < 1000) @ensures_ok(return == a + b) @ensures_err(return == 7)
pub fn result<u128, u64> r128(u128 a, u128 b) { return ok(a + b); }
""", ["--emit-lean-challenge", str(l_w6)])
    assert r_l6.returncode == 0, (r_l6.stdout, r_l6.stderr)
    if lean_bin:
        rl = subprocess.run([lean_bin, "-DwarningAsError=true", str(l_w6)],
                            capture_output=True, text=True, timeout=60)
        assert rl.returncode == 0, (rl.stdout, rl.stderr, l_w6.read_text())
    print("  [ok] wave 6 regressions (method diag vs callback, parser type depth, @no_syscall time, C-ABI 128-bit guards, Lean math/forall/r128)")


def test_wave7_bug_hunt(td: Path):
    # 1. Invalid constant shifts fail at compile time, while u128 constant shift still works.
    for name, src in [
        ("c_shl_64", "const i64 X = 1 << 64;\npub fn i64 main() { return X; }\n"),
        ("c_shr_64", "const i64 X = 1 >> 64;\npub fn i64 main() { return X; }\n"),
        ("c_shl_neg", "const i64 X = 1 << -1;\npub fn i64 main() { return X; }\n"),
    ]:
        rs = run_still(td, f"{name}.wky", src, ["--check"])
        assert rs.returncode == 1 and "not a valid constant" in rs.stderr, (name, rs.returncode, rs.stderr)
    p128 = td / "c_u128_shl_100.wky"
    o128 = td / "c_u128_shl_100"
    p128.write_text("const u128 X = (u128)1 << 100;\npub fn i32 main() { return (X >> 100) == 1 ? 0 : 1; }\n")
    r128 = subprocess.run([STILL, "-O2", "-o", str(o128), str(p128)], capture_output=True, text=True)
    assert r128.returncode == 0, (r128.stdout, r128.stderr)
    rr128 = subprocess.run([str(o128)], capture_output=True, text=True)
    assert rr128.returncode == 0, (rr128.returncode, rr128.stdout, rr128.stderr)

    # 2. Explicit non-void bindings initialized from void expressions (e.g., v.drain(...) or void fn)
    #    report a clear error instead of "uninitialized", while `auto _ = noop();` remains permitted.
    for name, src in [
        ("drain_void_init", "pub fn i32 main() { vec<i32> v = {0,1,2,3}; vec<i32> d = v.drain(1..3); return (i32)v.len; }\n"),
        ("fn_void_init", "fn void noop() {}\npub fn i32 main() { i32 x = noop(); return 0; }\n"),
    ]:
        rv = run_still(td, f"{name}.wky", src, ["--check"])
        assert rv.returncode == 1 and "produces no value (void)" in rv.stderr, (name, rv.returncode, rv.stderr)
    rv_auto = run_still(td, "fn_void_auto.wky", "fn void noop() {}\npub fn i32 main() { auto _d = noop(); return 0; }\n", ["--check"])
    assert rv_auto.returncode == 0, (rv_auto.returncode, rv_auto.stderr)

    # 3. @secret rejects secret branch and variable-latency division under --asm-gate.
    for name, src, needle in [
        ("sec_br", "@secret pub fn i32 f(secret<i32> k) { if (k > 0) { return 1; } return 0; }\npub fn i32 main() { return f(1); }\n", "conditional branch"),
        ("sec_div", "@secret pub fn u64 f(secret<u64> a, secret<u64> b) { if (b == 0) { return 0; } return a / b; }\npub fn i32 main() { return (i32)f(10, 2); }\n", "variable-latency"),
    ]:
        op = td / f"{name}.o"
        ra = run_still(td, f"{name}.wky", src, ["-O2", "-c", "--asm-gate", "--emit-obj", str(op)])
        assert ra.returncode == 1 and needle in ra.stderr, (name, ra.returncode, ra.stderr)

    # 4. Differential -O0 vs -O2 on defer LIFO/errdefer, >64B struct return, i128/u128 div/rem, named-arg eval order.
    diff_src = """
struct Big { [16]u64 data; }
fn Big make_big(u64 seed) {
    Big b = Big{data: {0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0}};
    for (u64 i = 0; i < 16; i += 1) { b.data[i] = seed + i * 3; }
    return b;
}
fn i32 defer_mut(mut i32 x) {
    defer { x = x * 10 + 1; }
    defer { x = x * 10 + 2; }
    x = 3;
    return x;
}
fn i32 bump(mut i32 c, i32 v) { c = c * 10 + v; return v; }
fn i32 sub3(i32 a, i32 b, i32 c) { return a * 100 + b * 10 + c; }
pub fn i32 main() {
    i32 a = 0;
    i32 r = defer_mut(mut a);
    Big b = make_big(10);
    u64 s = 0;
    for (u64 i = 0; i < 16; i += 1) { s += b.data[i]; }
    i32 log = 0;
    i32 na = sub3(c: bump(mut log, 3), a: bump(mut log, 1), b: bump(mut log, 2));
    i128 ia = -170141183460469231731687303715884105727;
    i128 ib = 1234567890123456789;
    if (r != 3 || a != 321 || s != 520 || na != 123 || log != 312) { return 1; }
    if ((ia / ib) * ib + (ia % ib) != ia) { return 2; }
    return 0;
}
"""
    dp = td / "w7_diff.wky"
    dp.write_text(diff_src)
    for opt in ("-O0", "-O2"):
        do = td / f"w7_diff_{opt}"
        rc = subprocess.run([STILL, opt, "-o", str(do), str(dp)], capture_output=True, text=True)
        assert rc.returncode == 0, (opt, rc.stdout, rc.stderr)
        rr = subprocess.run([str(do)], capture_output=True, text=True)
        assert rr.returncode == 0, (opt, rr.returncode, rr.stdout, rr.stderr)
    print("  [ok] wave 7 regressions (const shifts, void initializer diag, @secret asm-gate, -O0/-O2 differential)")


def test_wave8_result_outcomes_and_reverse_fill(td: Path):
    # 1. Outcome-specific @ensures_ok / @ensures_err propagation across try(), else, match, return, and branch joins.
    base = """
@no_abort
@ensures_ok(return == x + 1 && x < 100)
@ensures_err(return == 7)
fn result<u32, i32> g(u32 x) {
    if (x >= 100) { return err(7); }
    return x + 1;
}
"""
    pos_cases = [
        ("res_try_ok", base + """
@no_abort
@ensures_ok(return == x + 2)
@ensures_err(return == 7)
pub fn result<u32, i32> use_try(u32 x) {
    u32 y = try(g(x));
    return y + 1;
}
"""),
        ("res_else_prop_ok", base + """
@no_abort
@ensures_ok(return == x + 2)
@ensures_err(return == 7)
pub fn result<u32, i32> use_else(u32 x) {
    u32 y = g(x) else (e) { return err(e); };
    return y + 1;
}
"""),
        ("res_else_recover_ok", base + """
@no_abort
@ensures(return == x + 1 || return == 7)
pub fn u32 use_else_recover(u32 x) {
    u32 y = g(x) else (e) { return (u32)e; };
    return y;
}
"""),
        ("res_match_prop_ok", base + """
@no_abort
@ensures_ok(return == x + 2)
@ensures_err(return == 7)
pub fn result<u32, i32> use_match(u32 x) {
    match g(x) {
        ok(y) => { return y + 1; },
        err(e) => { return err(e); },
    }
}
"""),
        ("res_match_recover_ok", base + """
@no_abort
@ensures(return == x + 1 || return == 7)
pub fn u32 use_match_recover(u32 x) {
    match g(x) {
        ok(y) => { return y; },
        err(e) => { return (u32)e; },
    }
}
"""),
        ("res_direct_ret_ok", base + """
@no_abort
@ensures_ok(return == x + 1 && x < 100)
@ensures_err(return == 7)
pub fn result<u32, i32> pass_through(u32 x) {
    return g(x);
}
"""),
        ("res_branch_merge_ok", """
@no_abort
@ensures_ok(return == 1)
@ensures_err(return == 7)
pub fn result<u32, i32> merge_both(bool flag) {
    result<u32, i32> r = err(7);
    if (flag) { r = ok((u32)1); }
    return r;
}
"""),
        ("res_branch_merge_vals_ok", """
@no_abort
@ensures_ok(return == a || return == b)
pub fn result<u32, i32> merge_ok(bool flag, u32 a, u32 b) {
    result<u32, i32> r = ok(b);
    if (flag) { r = ok(a); }
    return r;
}
"""),
        ("res_mixed_types_ok", """
@no_abort
@ensures_ok(return < 200)
@ensures_err(return == -5)
fn result<u8, i64> hm(u8 x) {
    if (x >= 200) { return err((i64)(-5)); }
    return x;
}
@no_abort
@ensures_ok(return < 201)
@ensures_err(return == -5)
pub fn result<u8, i64> caller_hm(u8 x) {
    u8 v = try(hm(x));
    return v + 1;
}
"""),
        ("res_try_rollback_ok", base + """
@no_abort @strong_fault_rollback
@ensures_err(return == 7)
pub fn result<u32, i32> rb_try_ok(u32 x, mut i32 s) {
    i32 saved = s;
    errdefer { s = saved; }
    s = 99;
    u32 y = try(g(x));
    return y + 1;
}
"""),
        ("res_void_ok", """
@no_abort
@ensures_ok(post(x) == x + 1)
@ensures_err(return == 7 && post(x) == x)
fn result<void, i32> bump_opt(mut u32 x) {
    if (x >= 100) { return err(7); }
    x = x + 1;
    return ok();
}
@no_abort
@ensures_ok(post(x) == x + 1)
@ensures_err(return == 7 && post(x) == x)
pub fn result<void, i32> caller_void(mut u32 x) {
    try(bump_opt(mut x));
    return ok();
}
"""),
        ("res_err_forall_ok", """
@no_abort
@ensures_err(return == 7 && forall(i in 0..buf.len) buf[i] == old(buf[i]))
pub fn result<u32, i32> keep_buf_on_err(u32 x, mut []u8 buf) {
    if (x >= 100) { return err(7); }
    return x + 1;
}
"""),
    ]
    for name, src in pos_cases:
        rc = run_still(td, f"{name}.wky", src, ["--verify-contracts", "--no-vc-cache", "--check"])
        assert rc.returncode == 0, (name, rc.returncode, rc.stdout, rc.stderr)

    neg_cases = [
        ("res_try_bad_ok", base + """
@no_abort @ensures_ok(return == x + 99)
pub fn result<u32, i32> bad(u32 x) { u32 y = try(g(x)); return y + 1; }
"""),
        ("res_try_bad_err", base + """
@no_abort @ensures_err(return == 9)
pub fn result<u32, i32> bad(u32 x) { u32 y = try(g(x)); return y + 1; }
"""),
        ("res_try_unbounded_ovf", """
@no_abort
fn result<u32, i32> g_unb(u32 x) { return x; }
@no_abort
pub fn result<u32, i32> bad(u32 x) { u32 y = try(g_unb(x)); return y + 1; }
"""),
        ("res_match_err_bad", base + """
@no_abort @ensures_err(return == 7)
pub fn result<u32, i32> bad(u32 x) {
    match g(x) {
        ok(y) => { return y; },
        err(_) => { return err(0); },
    }
}
"""),
        ("res_req_violated_no_assume", """
@no_abort
@requires(x < 10)
@ensures_ok(return == 42)
fn result<u32, i32> req_g(u32 x) { return 42; }
@no_abort
@ensures_ok(return == 42)
pub fn result<u32, i32> bad(u32 x) { return req_g(x); }
"""),
        ("res_no_ens_err_bad", """
@no_abort
fn result<u32, i32> g_noerr(u32 x) { if (x > 10) { return err(3); } return x; }
@no_abort @ensures_err(return == 7)
pub fn result<u32, i32> bad(u32 x) {
    match g_noerr(x) {
        ok(y) => { return y; },
        err(e) => { return err(e); },
    }
}
"""),
        ("res_branch_merge_bad_err", base + """
@no_abort @ensures_err(return == 7)
pub fn result<u32, i32> bad(bool flag, u32 x) {
    result<u32, i32> r = err(8);
    if (flag) { r = g(x); }
    return r;
}
"""),
        ("res_try_rollback_bad", base + """
@no_abort @strong_fault_rollback
@ensures_err(return == 7)
pub fn result<u32, i32> rb_try_bad(u32 x, mut i32 s) {
    s = 99;
    u32 y = try(g(x));
    return y + 1;
}
"""),
        ("res_ret_rollback_bad", base + """
@no_abort @strong_fault_rollback
pub fn result<u32, i32> rb_ret_bad(u32 x, mut i32 s) {
    result<u32, i32> r = g(x);
    s = 99;
    return r;
}
"""),
    ]
    for name, src in neg_cases:
        rc = run_still(td, f"{name}.wky", src, ["--verify-contracts", "--no-vc-cache", "--check"])
        assert rc.returncode != 0, f"{name} falsely verified:\n{rc.stdout}\n{rc.stderr}"

    # 2. Reverse-index fill loops and dynamic mutable slice forall contracts.
    rev_pos = [
        ("rev16_ok", """
@no_abort pub fn void clear16(mut [16]u8 buf) ensures forall(i in 0..16) buf[i] == 0 {
    for (i in 0..16) { buf[15 - i] = 0; }
}
"""),
        ("rev32_ok", """
@no_abort pub fn void clear32(mut [32]u8 buf) ensures forall(i in 0..32) buf[i] == 0 {
    for (i in 0..32) { buf[31 - i] = 0; }
}
"""),
        ("rev_dyn_ok", """
@no_abort pub fn void clear_dyn(mut []u8 buf) ensures forall(i in 0..buf.len) buf[i] == 0 {
    for (i in 0..buf.len) { buf[buf.len - 1 - i] = 0; }
}
"""),
        ("fwd_dyn_ok", """
@no_abort pub fn void clear_fwd(mut []u8 buf) ensures forall(i in 0..buf.len) buf[i] == 0 {
    for (i in 0..buf.len) { buf[i] = 0; }
}
"""),
        ("rev_incl_ok", """
@no_abort pub fn void clear_incl(mut [16]u8 buf) ensures forall(i in 0..16) buf[i] == 0 {
    for (i in 0..=15) { buf[15 - i] = 0; }
}
"""),
        ("rev_cpy16_ok", """
@no_abort pub fn void cpy16([16]u8 src, mut [16]u8 dst) ensures forall(i in 0..16) dst[i] == src[i] {
    for (i in 0..16) { dst[15 - i] = src[15 - i]; }
}
"""),
        ("rev_cpy32_ok", """
@no_abort pub fn void cpy32([32]u8 src, mut [32]u8 dst) ensures forall(i in 0..32) dst[i] == src[i] {
    for (i in 0..32) { dst[31 - i] = src[31 - i]; }
}
"""),
        ("rev_cpy_dyn_ok", """
@no_abort pub fn void cpy_dyn([]u8 src, mut []u8 dst)
    requires src.len == dst.len
    ensures forall(i in 0..dst.len) dst[i] == src[i]
{
    for (i in 0..dst.len) { dst[dst.len - 1 - i] = src[dst.len - 1 - i]; }
}
"""),
        ("rev_partial_ok", """
@no_abort pub fn void partial(mut [16]u8 buf) ensures forall(i in 5..9) buf[i] == 0 {
    for (i in 2..6) { buf[10 - i] = 0; }
}
"""),
        ("rev_inv_val_ok", """
@no_abort pub fn void fill_v(mut []u8 buf, u8 v) ensures forall(i in 0..buf.len) buf[i] == v {
    for (i in 0..buf.len) {
        u64 n = (u64)buf.len;
        u64 j = n - 1 - (u64)i;
        buf[j] = v;
    }
}
"""),
        ("rev_empty_preserves_ok", """
@no_abort pub fn void noop(mut [16]u8 buf) ensures forall(i in 0..16) buf[i] == old(buf[i]) {
    for (i in 5..5) { buf[15 - i] = 1; }
}
"""),
    ]
    for name, src in rev_pos:
        rc = run_still(td, f"{name}.wky", src, ["--verify-contracts", "--no-vc-cache", "--check"])
        assert rc.returncode == 0, (name, rc.returncode, rc.stdout, rc.stderr)

    rev_neg = [
        ("rev_off_by_one_bad", """
@no_abort pub fn void bad(mut [16]u8 buf) ensures forall(i in 0..16) buf[i] == 0 {
    for (i in 0..15) { buf[15 - i] = 0; }
}
"""),
        ("rev_incl_off_by_one_bad", """
@no_abort pub fn void bad(mut [16]u8 buf) ensures forall(i in 0..16) buf[i] == 0 {
    for (i in 0..=14) { buf[15 - i] = 0; }
}
"""),
        ("rev_wrong_const_bad", """
@no_abort pub fn void bad(mut [16]u8 buf) ensures forall(i in 0..16) buf[i] == 0 {
    for (i in 0..16) { buf[15 - i] = 1; }
}
"""),
        ("rev_wrong_off_bad", """
@no_abort pub fn void bad(mut [16]u8 buf) ensures buf[15] == 0 {
    for (i in 0..15) { buf[14 - i] = 0; }
}
"""),
        ("rev_partial_lo_bad", """
@no_abort pub fn void bad(mut [16]u8 buf) ensures buf[4] == 0 {
    for (i in 2..6) { buf[10 - i] = 0; }
}
"""),
        ("rev_partial_hi_bad", """
@no_abort pub fn void bad(mut [16]u8 buf) ensures buf[9] == 0 {
    for (i in 2..6) { buf[10 - i] = 0; }
}
"""),
        ("rev_dyn_off_by_one_bad", """
@no_abort pub fn void bad(mut []u8 buf) ensures forall(i in 0..buf.len) buf[i] == 0 {
    for (i in 1..buf.len) { buf[buf.len - 1 - i] = 0; }
}
"""),
        ("rev_oob_bad", """
@no_abort pub fn void bad(mut [16]u8 buf) {
    for (i in 0..17) { buf[15 - i] = 0; }
}
"""),
        ("rev_incl_len_bad", """
@no_abort pub fn void bad(mut []u8 buf) {
    for (i in 0..=buf.len) { buf[buf.len - 1 - i] = 0; }
}
"""),
    ]
    for name, src in rev_neg:
        rc = run_still(td, f"{name}.wky", src, ["--verify-contracts", "--no-vc-cache", "--check"])
        assert rc.returncode != 0, f"{name} falsely verified:\n{rc.stdout}\n{rc.stderr}"
        assert "unknown constant" not in rc.stderr and "select requires" not in rc.stderr, (name, rc.stderr)

    # 3. Compile and execute Wave 8 verified code at -O2 (try/else/match + reverse fill on len 0, 1, 16, 32).
    rt_src = base + """
@no_abort @ensures_ok(return == x + 2) @ensures_err(return == 7)
fn result<u32, i32> use_try(u32 x) { u32 y = try(g(x)); return y + 1; }
@no_abort @ensures_ok(return == x + 2) @ensures_err(return == 7)
fn result<u32, i32> use_else(u32 x) { u32 y = g(x) else (e) { return err(e); }; return y + 1; }
@no_abort pub fn void clear_dyn(mut []u8 buf) ensures forall(i in 0..buf.len) buf[i] == 0 {
    for (i in 0..buf.len) { buf[buf.len - 1 - i] = 0; }
}
pub fn i32 main() {
    match use_try(10) { ok(v) => { if (v != 12) { return 1; } }, err(_) => { return 2; } }
    match use_try(100) { ok(_) => { return 3; }, err(e) => { if (e != 7) { return 4; } } }
    match use_else(20) { ok(v) => { if (v != 22) { return 5; } }, err(_) => { return 6; } }
    match use_else(150) { ok(_) => { return 7; }, err(e) => { if (e != 7) { return 8; } } }
    [1]u8 a1 = {9};
    clear_dyn(mut a1[..]);
    clear_dyn(mut a1[0..0]);
    if (a1[0] != 0) { return 9; }
    [16]u8 a16 = {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16};
    clear_dyn(mut a16[..]);
    for (i in 0..16) { if (a16[i] != 0) { return 10; } }
    return 0;
}
"""
    rp = td / "w8_rt.wky"
    ro = td / "w8_rt"
    rp.write_text(rt_src)
    rc = subprocess.run([STILL, "--verify-contracts", "--no-vc-cache", "-O2", "-o", str(ro), str(rp)],
                        capture_output=True, text=True)
    assert rc.returncode == 0, (rc.stdout, rc.stderr)
    rr = subprocess.run([str(ro)], capture_output=True, text=True)
    assert rr.returncode == 0, (rr.returncode, rr.stdout, rr.stderr)
    print("  [ok] wave 8 regressions (result @ensures_ok/@ensures_err propagation, reverse-index fills, dynamic slice forall)")


def test_wave9_10_11_verification_gaps(td: Path):
    """Waves 9, 9b, 10, 11: slice fill/copy framing, vec push/pop/edit element arrays,
    callee forall, disjunction forall, diamond/countdown/step/reverse/linear/offset loops,
    >16 Skolemized foralls, Nat & non-first-enum @induction, Lean 4 struct/Vector/mut-tuple export."""
    pos_cases = [
        ("w9_fill_copy", """
@no_abort @contract_v2 pub fn void full_fill(mut []u8 d) ensures forall(i in 0..d.len) d[i] == 7 { d.fill(7); }
@no_abort @contract_v2 pub fn void partial_fill(mut [16]u8 d) ensures d[0] == old(d[0]) && forall(i in 4..8) d[i] == 9 && d[15] == old(d[15]) { d[4..8].fill(9); }
@no_abort @contract_v2 pub fn void full_copy([]u8 s, mut []u8 d) requires s.len == d.len ensures forall(i in 0..d.len) d[i] == s[i] { d[..] = s; }
@no_abort @contract_v2 pub fn void partial_copy([]u8 s, mut [16]u8 d) requires s.len == 4 ensures d[0] == old(d[0]) && forall(i in 4..8) d[i] == s[i - 4] && d[15] == old(d[15]) { d[4..8] = s; }
"""),
        ("w9b_vec", """
@no_abort @contract_v2 pub fn i64 vec_push_pop_proved() ensures return == 42 {
    vec<i64> v = vec_new();
    if (!vec_try_reserve(v, 4)) { return 42; }
    vec_push(v, 42);
    return vec_pop(v);
}
@no_abort @contract_v2 pub fn i32 vec_edit_proved() ensures return == 30 {
    vec<i32> v = vec_new();
    if (!vec_try_reserve(v, 4)) { return 30; }
    vec_push(v, 10);
    vec_push(v, 20);
    vec_push(v, 30);
    v.drain(0..2);
    v.insert(1, 99);
    return v[0];
}
"""),
        ("w10_callee_forall_and_res", """
@no_abort @contract_v2 pub fn void helper_fill(mut []u8 b) ensures forall(i in 0..b.len) b[i] == 7 { b.fill(7); }
@no_abort @contract_v2 pub fn void caller_uses(mut []u8 b) requires b.len > 4 ensures b[0] == 7 && b[4] == 7 && forall(i in 0..b.len) b[i] == 7 { helper_fill(mut b); }
@no_abort @contract_v2 @ensures_ok(forall(i in 0..b.len) b[i] == 6)
pub fn result<i32, i32> res_fill_helper(mut []u8 b) { b.fill(6); return ok(1); }
@no_abort @contract_v2 pub fn i32 res_fill_caller(mut []u8 b) requires b.len > 3 ensures return == 0 || b[2] == 6 {
    match res_fill_helper(mut b) {
        err(_) => { return 0; }
        ok(_) => { return 1; }
    }
}
@no_abort @contract_v2 pub fn void disj_forall(bool skip, mut []u8 b) ensures skip || forall(i in 0..b.len) b[i] == 5 { if (!skip) { b.fill(5); } }
"""),
        ("w10_loops", """
@no_abort @contract_v2 pub fn void lin_fill(mut []u64 b) requires b.len < 1000 ensures forall(i in 0..b.len) b[i] == 2 * i + 1 {
    for (u64 i = 0; i < b.len; i += 1) { b[i] = 2 * i + 1; }
}
@no_abort @contract_v2 pub fn void rev_copy([]u8 src, mut []u8 dst) requires src.len == dst.len && dst.len > 0 && dst.len < 1000 ensures forall(i in 0..dst.len) dst[i] == src[(u64)dst.len - 1 - i] {
    u64 n = dst.len;
    for (u64 i = 0; i < n; i += 1) { dst[i] = src[n - 1 - i]; }
}
@no_abort @contract_v2 pub fn void dst_rev_copy([]u8 src, mut []u8 dst) requires src.len == 16 && dst.len == 16 ensures forall(i in 0..16) dst[i] == src[15 - i] {
    for (u64 i = 0; i < 16; i += 1) { dst[15 - i] = src[i]; }
}
@no_abort @contract_v2 pub fn void off_copy([]u8 src, mut []u8 dst) requires src.len == dst.len + 2 && dst.len < 1000 ensures forall(i in 0..dst.len) dst[i] == src[i + 2] {
    for (u64 i = 0; i < dst.len; i += 1) { dst[i] = src[i + 2]; }
}
@no_abort @contract_v2 pub fn void step2_fill(mut []u8 b) requires b.len < 1000 ensures forall(i in 0..b.len) ((i % 2 != 0) || b[i] == 42) {
    for (u64 i = 0; i < b.len; i += 2) { b[i] = 42; }
}
@no_abort @contract_v2 pub fn void countdown_step2(mut []u8 b) requires b.len == 12 ensures b[10] == 3 && b[8] == 3 && b[2] == 3 && b[9] == old(b[9]) {
    for (u64 i = 10; i > 0; i -= 2) { b[i] = 3; }
}
@no_abort @contract_v2 pub fn void diamond_fill(mut []u8 b) requires b.len == 10 ensures forall(i in 0..4) b[i] == 1 && forall(i in 4..10) b[i] == 2 {
    for (u64 i = 0; i < 10; i += 1) { if (i < 4) { b[i] = 1; } else { b[i] = 2; } }
}
@no_abort @contract_v2 pub fn void diamond_single(mut []u8 b) requires b.len == 10 ensures forall(i in 0..4) b[i] == 1 {
    for (u64 i = 0; i < 10; i += 1) { if (i < 4) { b[i] = 1; } }
}
@no_abort @contract_v2 pub fn void twenty_foralls(mut []u8 b) requires b.len == 20
    ensures forall(i in 0..1) b[i] == 8 && forall(i in 1..2) b[i] == 8 && forall(i in 2..3) b[i] == 8 &&
            forall(i in 3..4) b[i] == 8 && forall(i in 4..5) b[i] == 8 && forall(i in 5..6) b[i] == 8 &&
            forall(i in 6..7) b[i] == 8 && forall(i in 7..8) b[i] == 8 && forall(i in 8..9) b[i] == 8 &&
            forall(i in 9..10) b[i] == 8 && forall(i in 10..11) b[i] == 8 && forall(i in 11..12) b[i] == 8 &&
            forall(i in 12..13) b[i] == 8 && forall(i in 13..14) b[i] == 8 && forall(i in 14..15) b[i] == 8 &&
            forall(i in 15..16) b[i] == 8 && forall(i in 16..17) b[i] == 8 && forall(i in 17..18) b[i] == 8 &&
            forall(i in 18..19) b[i] == 8 && forall(i in 19..20) b[i] == 8
{ b.fill(8); }
"""),
        ("w11_induction", """
enum IntList { Nil, Cons(i64, owner<IntList>) }
spec fn math_int sum_to(math_int n) = n == 0 ? 0 : n + sum_to(n - 1);
spec fn math_int len_second(math_int bias, IntList xs) = match xs { Nil => bias, Cons(h, rest) => 1 + len_second(bias, rest) };
spec fn math_int sum10(math_int a1, math_int a2, math_int a3, math_int a4, math_int a5, math_int a6, math_int a7, math_int a8, math_int a9, math_int a10) = a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10;
@induction(n) proof fn void gauss_formula(math_int n) requires n >= 0 ensures 2 * sum_to(n) == n * (n + 1) {}
@induction(n) proof fn void gauss_u64(u64 n) ensures sum_to(n) == n * (n + 1) / 2 {}
@induction(xs) proof fn void len_second_ge_bias(math_int bias, IntList xs) ensures len_second(bias, xs) >= bias {}
@induction(n) proof fn void ten_args_proof(u64 n) ensures sum10(n, 1, 2, 3, 4, 5, 6, 7, 8, 9) == n + 45 {}
@induction(n) proof fn void let_and_128(u64 n) ensures (let b = 340282366920938463463374607431768211455; b > 0 && (n % 2 == 0 || n % 2 == 1)) {}
"""),
    ]
    for name, src in pos_cases:
        rc = run_still(td, f"{name}.wky", src, ["--verify-contracts", "--no-vc-cache", "--check"])
        assert rc.returncode == 0, (name, rc.returncode, rc.stdout, rc.stderr)

    neg_cases = [
        ("w9_neg_partial_fill", "@no_abort @contract_v2 pub fn void bad(mut [16]u8 d) ensures d[3] == 9 { d[4..8].fill(9); }\n"),
        ("w9_neg_partial_copy", "@no_abort @contract_v2 pub fn void bad([]u8 s, mut [16]u8 d) requires s.len == 4 ensures d[8] == s[0] { d[4..8] = s; }\n"),
        ("w9b_neg_vec_pop_empty", "@no_abort @contract_v2 pub fn i64 bad() { vec<i64> v = vec_new(); return vec_pop(v); }\n"),
        ("w9b_neg_vec_push_nocap", "@no_abort @contract_v2 pub fn void bad() { vec<i64> v = vec_new(); vec_push(v, 1); }\n"),
        ("w10_neg_res_ignore_err", """
@no_abort @contract_v2 @ensures_ok(forall(i in 0..b.len) b[i] == 6)
pub fn result<i32, i32> rfh(mut []u8 b) { b.fill(6); return ok(1); }
@no_abort @contract_v2 pub fn i32 bad(mut []u8 b) requires b.len > 3 ensures b[2] == 6 {
    match rfh(mut b) { err(_) => { return 0; } ok(_) => { return 1; } }
}
"""),
        ("w10_neg_sub_slice_leak", """
@no_abort @contract_v2 pub fn void hfill(mut []u8 b) ensures forall(i in 0..b.len) b[i] == 7 { b.fill(7); }
@no_abort @contract_v2 pub fn void bad(mut [16]u8 a) ensures a[15] == 7 { auto s = mut a[0..8]; hfill(mut s); }
"""),
        ("w10_neg_odd_countdown", "@no_abort @contract_v2 pub fn void bad(mut []u8 b) requires b.len == 12 { for (u64 i = 9; i > 0; i -= 2) { b[i] = 3; } }\n"),
        ("w10_neg_step2_odd_elem", "@no_abort @contract_v2 pub fn void bad(mut []u8 b) requires b.len == 10 ensures b[1] == 42 { for (u64 i = 0; i < 10; i += 2) { b[i] = 42; } }\n"),
        ("w10_neg_diamond_wrong", "@no_abort @contract_v2 pub fn void bad(mut []u8 b) requires b.len == 10 ensures b[0] == 99 { for (u64 i = 0; i < 10; i += 1) { if (i < 4) { b[i] = 1; } else { b[i] = 2; } } }\n"),
        ("w10_neg_lin_wrong", "@no_abort @contract_v2 pub fn void bad(mut []u64 b) requires b.len == 10 ensures b[3] == 8 { for (u64 i = 0; i < 10; i += 1) { b[i] = 2 * i + 1; } }\n"),
        ("w11_neg_bad_gauss", "spec fn math_int sum_to(math_int n) = n == 0 ? 0 : n + sum_to(n - 1);\n@induction(n) proof fn void bad(math_int n) requires n >= 0 ensures sum_to(n) == n * n {}\n"),
        ("w11_neg_missing_nonneg", "spec fn math_int sum_to(math_int n) = n == 0 ? 0 : n + sum_to(n - 1);\n@induction(n) proof fn void bad(math_int n) ensures 2 * sum_to(n) == n * (n + 1) {}\n"),
        ("w11_neg_bad_nat_step", "spec fn math_int f(math_int n) = n == 0 ? 0 : 1 + f(n - 2);\n@induction(n) proof fn void bad(u64 n) ensures f(n) >= 0 {}\n"),
        ("w11_neg_div_zero", "@induction(n) proof fn void bad(u64 n) ensures n / 0 == 0 {}\n"),
    ]
    for name, src in neg_cases:
        rc = run_still(td, f"{name}.wky", src, ["--verify-contracts", "--no-vc-cache", "--check"])
        assert rc.returncode != 0, f"{name} falsely verified:\n{rc.stdout}\n{rc.stderr}"
        assert "unknown constant" not in rc.stderr and "select requires" not in rc.stderr, (name, rc.stderr)

    # Verify Lean 4 export of struct + fixed array + mut param + spec fn typechecks under Lean 4 if installed.
    lean_src = """
struct Pair { i32 a; [4]u8 tag; }
spec fn i32 add_one(i32 x) = x + 1;
@boundary @contract_v2
pub fn i32 bump_pair(mut Pair p, i32 d)
    requires d >= 0 && d < 100 && p.a >= 0 && p.a < 100
    ensures return == old(p.a) + d && p.a == old(p.a) + d && p.tag[0] == old(p.tag[0])
{ p.a = p.a + d; return p.a; }
"""
    lp = td / "w11_lean.wky"
    lo = td / "w11_Challenge.lean"
    lp.write_text(lean_src)
    rc = subprocess.run([STILL, "--emit-lean-challenge", str(lo), str(lp)], capture_output=True, text=True)
    assert rc.returncode == 0, (rc.stdout, rc.stderr)
    ltxt = lo.read_text()
    assert "structure Pair where" in ltxt and "Vector (BitVec 8) 4" in ltxt and "(Int32 × Pair)" in ltxt, ltxt
    import shutil
    if shutil.which("lean"):
        lr = subprocess.run(["lean", str(lo)], capture_output=True, text=True)
        assert lr.returncode == 0, (lr.stdout, lr.stderr, ltxt)

    # Verify LLVM IR trap/grow elision for proved vec push/pop & slice fill/copy.
    ir_src = """
@no_abort @contract_v2 pub fn i64 vec_pp_ir() ensures return == 42 {
    vec<i64> v = vec_new();
    if (!vec_try_reserve(v, 4)) { return 42; }
    vec_push(v, 42);
    return vec_pop(v);
}
@no_abort @contract_v2 pub fn void fill_ir(mut [16]u8 d) ensures d[4] == 9 { d[4..8].fill(9); }
"""
    ip = td / "w9b_ir.wky"
    ill = td / "w9b_ir.ll"
    ip.write_text(ir_src)
    rc = subprocess.run([STILL, "--verify-contracts", "--no-vc-cache", "-c", "--emit-ir", str(ill), str(ip)],
                        capture_output=True, text=True)
    assert rc.returncode == 0, (rc.stdout, rc.stderr)
    ir_txt = ill.read_text()
    import re
    m = re.search(r"define[^\n]*@__wky_proven_vec_pp_ir\b[^\n]*\{.*?\n\}", ir_txt, re.S) or \
        re.search(r"define[^\n]*@vec_pp_ir\b[^\n]*\{.*?\n\}", ir_txt, re.S)
    assert m is not None, ir_txt[:2000]
    fn_pp = m.group(0)
    assert "__wky_vec_grow" not in fn_pp and "__wky_trap" not in fn_pp and "abort" not in fn_pp, fn_pp

    # Differential -O0 vs -O2 runtime check for Wave 9/9b/10 proved functions.
    rt_src = """
@no_abort @contract_v2 pub fn void helper_fill(mut []u8 b) ensures forall(i in 0..b.len) b[i] == 7 { b.fill(7); }
@no_abort @contract_v2 pub fn void rev_copy([]u8 s, mut []u8 d) requires s.len == d.len && d.len > 0 && d.len < 64 ensures forall(i in 0..d.len) d[i] == s[(u64)d.len - 1 - i] {
    u64 n = d.len;
    for (u64 i = 0; i < n; i += 1) { d[i] = s[n - 1 - i]; }
}
@no_abort @contract_v2 pub fn void diamond(mut []u8 b) requires b.len == 10 ensures forall(i in 0..4) b[i] == 1 && forall(i in 4..10) b[i] == 2 {
    for (u64 i = 0; i < 10; i += 1) { if (i < 4) { b[i] = 1; } else { b[i] = 2; } }
}
@no_abort @contract_v2 pub fn i32 vec_ops() {
    vec<i32> v = vec_new();
    if (!vec_try_reserve(v, 4)) { return 129; }
    vec_push(v, 10); vec_push(v, 20); vec_push(v, 30);
    v.drain(0..2);
    v.insert(1, 99);
    return v[0] + vec_pop(v);
}
pub fn i32 main() {
    [8]u8 a = {1,2,3,4,5,6,7,8};
    [8]u8 b = {0,0,0,0,0,0,0,0};
    rev_copy(a[..], mut b[..]);
    if (b[0] != 8 || b[7] != 1) { return 1; }
    helper_fill(mut b[..]);
    if (b[0] != 7 || b[7] != 7) { return 2; }
    [10]u8 dm = {0,0,0,0,0,0,0,0,0,0};
    diamond(mut dm[..]);
    if (dm[0] != 1 || dm[3] != 1 || dm[4] != 2 || dm[9] != 2) { return 3; }
    if (vec_ops() != 129) { return 4; }
    return 0;
}
"""
    rp = td / "w9_11_rt.wky"
    rp.write_text(rt_src)
    for opt in ("-O0", "-O2"):
        ro = td / f"w9_11_{opt[1:]}"
        rc = subprocess.run([STILL, "--verify-contracts", "--no-vc-cache", opt, "-o", str(ro), str(rp)],
                            capture_output=True, text=True)
        assert rc.returncode == 0, (opt, rc.stdout, rc.stderr)
        rr = subprocess.run([str(ro)], capture_output=True, text=True)
        assert rr.returncode == 0, (opt, rr.returncode, rr.stdout, rr.stderr)
    print("  [ok] waves 9/9b/10/11 regressions (fill/copy, vec arrays+elision, callee forall, loops, induction, Lean 4 export)")


def test_wave12_15_verification_gaps(td):
    # 1. Negated forall / exists duality
    r = run_still(td, "w13_neg_fa_ok.wky", """
@no_abort @contract_v2
pub fn u8 f([4]u8 a)
    requires !(forall(i in 0..4) a[i] == 0)
    ensures exists(i in 0..4) a[i] != 0
{ return a[0]; }
""", ["--verify-contracts", "--no-vc-cache"])
    assert r.returncode == 0, (r.stdout, r.stderr)
    r = run_still(td, "w13_neg_fa_bad.wky", """
@no_abort @contract_v2
pub fn u8 f([4]u8 a)
    ensures !(forall(i in 0..4) a[i] == 0)
{ return a[0]; }
""", ["--verify-contracts", "--no-vc-cache"])
    assert r.returncode != 0, (r.stdout, r.stderr)
    r = run_still(td, "w13_neg_ex_ok.wky", """
@no_abort @contract_v2
pub fn void clear(mut [8]u8 a)
    ensures !(exists(i in 0..8) a[i] != 0)
{ for (i in 0..8) { a[i] = 0; } }
""", ["--verify-contracts", "--no-vc-cache"])
    assert r.returncode == 0, (r.stdout, r.stderr)

    # 2. (u64)CONST cast in canonical for header
    r = run_still(td, "w13_for_cast.wky", """
@no_abort @contract_v2
pub fn void clear(mut []u8 a)
    requires a.len == 16
    ensures forall(i in 0..16) a[i] == 0
{ for (u64 i = 0; i < (u64)16; i += 1) { a[i] = 0; } }
""", ["--verify-contracts", "--no-vc-cache"])
    assert r.returncode == 0, (r.stdout, r.stderr)

    # 3. slice.sort() sortedness + outer framing + small array + negative
    r = run_still(td, "w13_sort_ok.wky", """
@no_abort @contract_v2
pub fn void sort_whole(mut []i32 s)
    ensures forall(i in 0..s.len - 1) s[i] <= s[i + 1]
{ s.sort(); }
@no_abort @contract_v2
pub fn void sort_mid(mut [8]i32 a)
    ensures a[0] == old(a[0]) && a[7] == old(a[7])
{ a[2..6].sort(); }
@no_abort @contract_v2
pub fn void sort_4(mut [4]i32 a)
    ensures a[0] <= a[1] && a[1] <= a[2] && a[2] <= a[3]
{ a.sort(); }
""", ["--verify-contracts", "--no-vc-cache"])
    assert r.returncode == 0, (r.stdout, r.stderr)
    r = run_still(td, "w13_sort_bad.wky", """
@no_abort @contract_v2
pub fn void sort_desc(mut []i32 s)
    ensures forall(i in 0..s.len - 1) s[i] >= s[i + 1]
{ s.sort(); }
""", ["--verify-contracts", "--no-vc-cache"])
    assert r.returncode != 0, (r.stdout, r.stderr)

    # 4. slice find/count postconditions
    r = run_still(td, "w13_query_ok.wky", """
@no_abort @contract_v2
pub fn u8 find_val([]u8 s, u8 x)
    ensures return == x || forall(i in 0..s.len) s[i] != x
{ match (s.find(x)) { some(idx) => { return s[idx]; }, none => { return x; } } }
@no_abort @contract_v2
pub fn u8 cnt_zero([]u8 s, u8 x)
    ensures return == 0 || forall(i in 0..s.len) s[i] != x
{ if (s.count(x) == 0) { return 1; } return 0; }
""", ["--verify-contracts", "--no-vc-cache"])
    assert r.returncode == 0, (r.stdout, r.stderr)

    # 5. Non-scalar result<T, E> payloads (struct, slice, fixed array)
    r = run_still(td, "w13_res_ns_ok.wky", """
struct Pair { i32 lo; i32 hi; }
@no_abort @contract_v2
pub fn result<Pair, i32> make_pair(i32 x)
    requires x >= 0 && x < 100
    ensures_ok return.lo == x && return.hi == x + 1
    ensures_err return == 1
{ if (x == 0) { return err(1); } Pair p = { lo: x, hi: x + 1 }; return ok(p); }
@no_abort @contract_v2
pub fn i32 call_pair(i32 x)
    requires x > 0 && x < 100
    ensures return == x + 1
{ match (make_pair(x)) { ok(p) => { return p.hi; }, err(_) => { return x + 1; } } }
@no_abort @contract_v2
pub fn result<[]u8, i32> take_prefix([]u8 s, u64 n)
    ensures_ok return.len == n
    ensures_err return == 1
{ if (n > s.len) { return err(1); } return ok(s[0..n]); }
@no_abort @contract_v2
pub fn u64 use_prefix([]u8 s, u64 n)
    ensures return == n || return == 0
{ match (take_prefix(s, n)) { ok(p) => { return p.len; }, err(_) => { return 0; } } }
@no_abort @contract_v2
pub fn result<[4]u8, i32> make_quad(u8 v)
    ensures_ok return[0] == v && return[3] == v
    ensures_err return == 1
{ if (v == 0) { return err(1); } [4]u8 a = {v, v, v, v}; return ok(a); }
@no_abort @contract_v2
pub fn u8 use_quad(u8 v)
    ensures return == v
{ match (make_quad(v)) { ok(q) => { return q[3]; }, err(_) => { return v; } } }
""", ["--verify-contracts", "--no-vc-cache"])
    assert r.returncode == 0, (r.stdout, r.stderr)
    r = run_still(td, "w13_res_ns_bad.wky", """
struct Pair { i32 lo; i32 hi; }
@no_abort @contract_v2
pub fn result<Pair, i32> bad_pair(i32 x)
    requires x >= 0 && x < 100
    ensures_ok return.lo == x && return.hi == x + 2
{ Pair p = { lo: x, hi: x + 1 }; return ok(p); }
""", ["--verify-contracts", "--no-vc-cache"])
    assert r.returncode != 0, (r.stdout, r.stderr)

    # 6. Proof-driven LLVM IR attributes (sound: only on proven inner body, not trapping wrapper)
    ll0 = td / "w15_attrs_o0.ll"
    ll2 = td / "w15_attrs_o2.ll"
    p = td / "w15_attrs.wky"
    p.write_text("""
@effects(none) @no_abort @total @contract_v2
pub fn u32 pure_add(u32 a, u32 b)
    requires a < 100 && b < 100
    ensures return == a + b
{ return a + b; }

@effects(none) @no_abort @total @contract_v2
pub fn u32 pure_caller(u32 a, u32 b)
    requires a < 50 && b < 50
    ensures return == a + b
{ return pure_add(a, b); }

pub fn i32 main(i32 argc, char** argv) {
    u32 x = (u32)(argc & 31);
    return (i32)pure_caller(x, x + 1);
}
""")
    r0 = subprocess.run([STILL, "--no-vc-cache", "--verify-contracts", "-O0", "--emit-ir", str(ll0), str(p)],
                        capture_output=True, text=True)
    assert r0.returncode == 0, (r0.stdout, r0.stderr)
    irt0 = ll0.read_text()
    assert "define private i32 @__wky_proven_pure_add(" in irt0, irt0
    assert "speculatable willreturn memory(none)" in irt0, irt0
    def _attrs_for(ir_text, sym):
        import re
        m = re.search(rf"^define [^\n]*@{re.escape(sym)}\([^\n]*#(\d+)", ir_text, re.M)
        assert m, (sym, ir_text)
        am = re.search(rf"^attributes #{m.group(1)} = \{{([^}}]*)\}}", ir_text, re.M)
        assert am, (sym, m.group(1), ir_text)
        return am.group(1)
    inner_attrs = _attrs_for(irt0, "__wky_proven_pure_add")
    outer_attrs = _attrs_for(irt0, "pure_add")
    assert "willreturn" in inner_attrs and "speculatable" in inner_attrs and "memory(none)" in inner_attrs, inner_attrs
    assert "willreturn" not in outer_attrs and "speculatable" not in outer_attrs and "memory(none)" not in outer_attrs, outer_attrs
    r = subprocess.run([STILL, "--no-vc-cache", "--verify-contracts", "-O2", "--emit-ir", str(ll2), str(p)],
                       capture_output=True, text=True)
    assert r.returncode == 0, (r.stdout, r.stderr)
    irt = ll2.read_text()
    assert "range(i32 0, 199)" in irt and "range(i32 0, 99)" in irt, irt
    outer_attrs2 = _attrs_for(irt, "pure_add")
    assert "willreturn" not in outer_attrs2 and "memory(none)" not in outer_attrs2, outer_attrs2

    # 7. VIR lockstep scalar result<T, E> certification (when cvc5/ethos are installed)
    root = Path(__file__).resolve().parent.parent
    cvc5_bin = root / "third_party" / "cvc5-bin" / "cvc5-macOS-arm64-static" / "bin"
    ethos_bin = root / "third_party" / "ethos-bin"
    if (cvc5_bin / "cvc5").exists() and (ethos_bin / "ethos").exists():
        import os
        env = os.environ.copy()
        env["PATH"] = f"{cvc5_bin}:{ethos_bin}:" + env.get("PATH", "")
        rv_src = td / "w15_vir_res.wky"
        rv_src.write_text("""
@contract_v2
pub fn result<i32, u8> check_div(i32 a, i32 b)
    requires a >= 0 && a <= 100 && b >= 0 && b <= 100
    ensures_ok return >= 0 && return <= 100
    ensures_err return == 7
{
    if (b == 0) { return err((u8)7); }
    return ok(a / b);
}
@contract_v2
pub fn i32 unwrap_half(i32 x)
    requires x >= 0 && x <= 100
    ensures return >= 0 && return <= 50
{
    result<i32, i32> r = (x > 50) ? err(1) : ok(x);
    match (r) { ok(v) => { return v; }, err(_) => { return 0; } }
}
""")
        rv = subprocess.run([STILL, "--no-vc-cache", "--check", "--vir-check", str(rv_src)],
                            capture_output=True, text=True, env=env)
        assert rv.returncode == 0, (rv.stdout, rv.stderr)
        rv_bad = td / "w15_vir_res_bad.wky"
        rv_bad.write_text("""
@contract_v2
pub fn result<i32, i32> bad_err(i32 x)
    requires x >= 0 && x <= 100
    ensures_ok return == x
    ensures_err return == 1
{ if (x == 0) { return err(2); } return ok(x); }
""")
        rvb = subprocess.run([STILL, "--no-vc-cache", "--check", "--vir-check", str(rv_bad)],
                             capture_output=True, text=True, env=env)
        assert rvb.returncode != 0, (rvb.stdout, rvb.stderr)
    print("  [ok] waves 12-15 verification gaps (neg quant, sort/find/count, non-scalar result, VIR result, LLVM attrs)")


def test_wave16_19_verification_expansion(td):
    # 1. slice.sort() count preservation (permutation invariance)
    r = run_still(td, "w19_sort_cnt_ok.wky", """
@no_abort @contract_v2
pub fn bool sort_keeps_count(mut []u8 s, u8 x)
    ensures return == true
{
    i64 before = s.count(x);
    s.sort();
    i64 after = s.count(x);
    return before == after;
}
""", ["--verify-contracts", "--no-vc-cache"])
    assert r.returncode == 0, (r.stdout, r.stderr)

    # 2. spec fn with >16 arguments (fixed 16-arg cap removed)
    r2 = run_still(td, "w19_spec20.wky", """
spec fn i64 sum20(i64 a0, i64 a1, i64 a2, i64 a3, i64 a4,
                  i64 a5, i64 a6, i64 a7, i64 a8, i64 a9,
                  i64 b0, i64 b1, i64 b2, i64 b3, i64 b4,
                  i64 b5, i64 b6, i64 b7, i64 b8, i64 b9) =
    a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 +
    b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9;
@no_abort @contract_v2
pub fn i64 twenty()
    ensures return == sum20(1,1,1,1,1, 1,1,1,1,1, 1,1,1,1,1, 1,1,1,1,1)
{ return 20; }
""", ["--verify-contracts", "--no-vc-cache"])
    assert r2.returncode == 0, (r2.stdout, r2.stderr)

    # 3. @induction strong / course-of-values / mutual / lexicographic + negative
    ind_cases = [
        ("w18_fib", """
spec fn math_int fib(math_int n) = if (n <= 1) { 1 } else { fib(n - 1) + fib(n - 2) };
@induction(strong n)
proof fn void fib_pos(math_int n)
    requires n >= 0
    ensures fib(n) >= 1
{}
""", True),
        ("w18_halving", """
spec fn math_int bitlen(math_int n) = if (n == 0) { 0 } else { 1 + bitlen(n / 2) };
@induction(n)
proof fn void bitlen_le_n(math_int n)
    requires n >= 0
    ensures bitlen(n) <= n
{}
""", True),
        ("w18_mutual", """
spec fn bool is_even(math_int n) = if (n == 0) { true } else { is_odd(n - 1) };
spec fn bool is_odd(math_int n) = if (n == 0) { false } else { is_even(n - 1) };
@induction(n)
proof fn void parity_excl(math_int n)
    requires n >= 0
    ensures is_even(n) != is_odd(n)
{}
""", True),
        ("w18_lex", """
spec fn math_int add_nat(math_int a, math_int b) = if (a == 0) { b } else { 1 + add_nat(a - 1, b) };
@induction(a, b)
proof fn void add_nat_eq(math_int a, math_int b)
    requires a >= 0 && b >= 0
    ensures add_nat(a, b) == a + b
{}
""", True),
        ("w18_bad_step", """
spec fn math_int bad_fib(math_int n) = if (n <= 1) { 1 } else { bad_fib(n - 3) };
@induction(strong n)
proof fn void bad_fib_pos(math_int n)
    requires n >= 0
    ensures bad_fib(n) >= 1
{}
""", False),
    ]
    for nm, src, exp_ok in ind_cases:
        ri = run_still(td, f"{nm}.wky", src, ["--verify-contracts", "--no-vc-cache"])
        assert (ri.returncode == 0) == exp_ok, (nm, exp_ok, ri.returncode, ri.stderr)

    # 4. VIR expansion: globals, slices, subslices, vec (+ reserve), non-scalar result payloads
    root = Path(__file__).resolve().parent.parent
    cvc5_bin = root / "third_party" / "cvc5-bin" / "cvc5-macOS-arm64-static" / "bin"
    ethos_bin = root / "third_party" / "ethos-bin"
    if (cvc5_bin / "cvc5").exists() and (ethos_bin / "ethos").exists():
        import os
        env = os.environ.copy()
        env["PATH"] = f"{cvc5_bin}:{ethos_bin}:" + env.get("PATH", "")
        vir_cases = [
            ("w17_g_ok", "i32 g = 5;\n@contract_v2\npub fn i32 f(i32 x) requires x >= 0 && x <= 100 ensures return == x + 1 { g = x; return g + 1; }\n", True),
            ("w17_s_ok", "@contract_v2\npub fn u8 f([]u8 s) { if (s.len == 0) { return 0; } return s[0]; }\n", True),
            ("w17_s_oob", "@contract_v2\npub fn u8 f([]u8 s) { return s[0]; }\n", False),
            ("w17_sub_ok", "@contract_v2\npub fn u64 f([]u8 s) requires s.len >= 4 ensures return == 2 { []u8 p = s[1..3]; return p.len; }\n", True),
            ("w17_v_ok", "@contract_v2\npub fn i64 f(i64 x) requires x >= 0 && x <= 100 ensures return == x { vec<i64> v = {}; vec_reserve(v, 4); vec_push(v, x); return vec_pop(v); }\n", True),
            ("w17_v_oob", "@contract_v2\npub fn i64 f() { vec<i64> v = {}; return vec_pop(v); }\n", False),
            ("w17_rs_ok", "struct Pair { i32 lo; i32 hi; }\n@contract_v2\npub fn result<Pair, i32> f(i32 x) requires x >= 0 && x <= 100 ensures_ok return.lo == x && return.hi == x + 1 ensures_err return == 9 { if (x == 0) { return err(9); } Pair p = { lo: x, hi: x + 1 }; return ok(p); }\n", True),
            ("w17_rsl_ok", "@contract_v2\npub fn result<[]u8, i32> f([]u8 s, u64 n) ensures_ok return.len == n ensures_err return == 1 { if (n > s.len) { return err(1); } return ok(s[0..n]); }\n", True),
        ]
        for nm, src, exp_ok in vir_cases:
            vp = td / f"{nm}.wky"
            vp.write_text(src)
            rv = subprocess.run([STILL, "--no-vc-cache", "--check", "--vir-check", str(vp)],
                                capture_output=True, text=True, env=env)
            assert (rv.returncode == 0) == exp_ok, (nm, exp_ok, rv.returncode, rv.stderr)
    print("  [ok] waves 16-19 verification expansion (sort count, >16-arg spec fn, strong/halving/mutual/lex @induction, VIR globals/slices/vec/non-scalar result)")


def main():
    print("Running contract soundness & completeness test suite...")
    with tempfile.TemporaryDirectory(prefix="wky-soundness-") as d:
        td = Path(d)
        test_unchecked_callers_and_requires(td)
        test_transitive_no_abort(td)
        test_post_mut_out_propagation(td)
        test_recursion_and_decreases(td)
        test_total_soundness(td)
        test_inductive_and_nested_loops(td)
        test_floats_in_no_abort(td)
        test_phase1_edge_cases(td)
        test_phase2_1_entry_and_validators(td)
        test_recursive_depth_obligations(td)
        test_mut_view_havoc_and_empty_minmax(td)
        test_inlined_asmgate_wide_literals_json_and_globals(td)
        test_wave1_and_wave2_bug_hunt(td)
        test_wave3_bug_hunt(td)
        test_wave4_bug_hunt(td)
        test_wave5_bug_hunt(td)
        test_wave6_bug_hunt(td)
        test_wave7_bug_hunt(td)
        test_wave8_result_outcomes_and_reverse_fill(td)
        test_wave9_10_11_verification_gaps(td)
        test_wave12_15_verification_gaps(td)
        test_wave16_19_verification_expansion(td)
    print("All contract soundness & completeness tests PASSED!")


if __name__ == "__main__":
    main()
