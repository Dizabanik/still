#!/usr/bin/env python3
"""Regression suite for pre-Phase-6 verification fixes (reproduce.sh findings 1-4, 6):
  1. D2 exact non-overflowing math-int arithmetic in specs + explicit wrap_add/wrap_sub/wrap_mul
  2. Bare contextual ensures / ensures_ok / ensures_err always use v2 (post) meaning
  3. Arbitrary-size scalar arrays (> 16 elements) via QF_AUFBV (params, mut, struct fields, calls, loops, rollback)
  4. User loop invariant hints strictly conjoin with inferred canonical loop bounds and accumulators
  6. Human-readable counterexample formatting (decimal u32, signed i32, bool, struct fields, array elements)
"""
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile

STILL = pathlib.Path(sys.argv[1]).resolve()
ROOT = pathlib.Path(__file__).resolve().parent.parent


def build_env():
    env = dict(os.environ)
    extra_bins = []
    for rel in [
        "third_party/cvc5-bin/cvc5-macOS-arm64-static/bin",
        "third_party/ethos-bin",
    ]:
        p = ROOT / rel
        if p.is_dir():
            extra_bins.append(str(p))
    if extra_bins:
        env["PATH"] = ":".join(extra_bins) + ":" + env.get("PATH", "")
    cpc = ROOT / "third_party/cvc5/proofs/eo/cpc/Cpc.eo"
    if cpc.is_file():
        env["WKY_ETHOS_CPC_SIG"] = str(cpc)
    return env


ENV = build_env()
HAS_STRICT = (shutil.which("cvc5", path=ENV["PATH"]) is not None and
              shutil.which("ethos", path=ENV["PATH"]) is not None and
              "WKY_ETHOS_CPC_SIG" in ENV)


def run_check(td: pathlib.Path, name: str, src: str, strict: bool = False):
    p = td / f"{name}.wky"
    p.write_text(src + "\npub fn i32 main() { return 0; }\n")
    cmd = [str(STILL), "--verify-contracts", "--no-vc-cache"]
    if strict and HAS_STRICT:
        cmd.append("--strict-cert")
    cmd.extend(["--check", str(p)])
    return subprocess.run(cmd, capture_output=True, text=True, env=ENV)


def expect_ok(td, name, src, strict=False):
    r = run_check(td, name, src, strict=strict)
    assert r.returncode == 0, f"{name} unexpectedly failed (strict={strict}):\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}"


def expect_fail(td, name, src, needle=None, strict=False):
    r = run_check(td, name, src, strict=strict)
    assert r.returncode != 0, f"{name} unexpectedly passed (strict={strict}):\n{r.stdout}"
    if needle is not None:
        assert needle in r.stderr, f"{name} missing {needle!r} in stderr:\n{r.stderr}"
    return r.stderr


def main():
    with tempfile.TemporaryDirectory(prefix="wky-pre-p6-") as d:
        td = pathlib.Path(d)

        # 1. D2 exact non-overflowing math-int arithmetic + explicit wrap_*
        err = expect_fail(
            td, "d2_wrap_reject",
            "fn u32 g(u32 a) requires a == 4294967295 ensures ret + 1 == 0 { return a; }\n",
            "a = 4294967295", strict=True,
        )
        assert "#x" not in err and "define-fun" not in err, err
        expect_ok(
            td, "d2_wrap_add_ok",
            "fn u32 g(u32 a) requires a == 4294967295 ensures wrap_add(ret, 1) == 0 { return a; }\n",
            strict=True,
        )
        expect_ok(
            td, "d2_midpoint_z3",
            "fn u64 mid(u64 lo, u64 hi) requires lo <= hi ensures ret == (lo + hi) / 2 { return lo + (hi - lo) / 2; }\n",
            strict=False,
        )
        expect_ok(
            td, "d2_midpoint_strict",
            "fn u64 mid(u64 lo, u64 hi) requires lo <= hi ensures ret == (lo + hi) / 2 { return lo + (hi - lo) / 2; }\n",
            strict=True,
        )
        expect_ok(
            td, "d2_sub_neg_and_wrap",
            "fn u32 f(u32 a, u32 b) requires a == 0 && b == 1 ensures a - b < 0 && wrap_sub(a, b) == 4294967295 { return a; }\n",
            strict=True,
        )
        expect_ok(
            td, "d2_mul_wide_and_wrap",
            "fn u32 f(u32 a, u32 b) requires a == 65536 && b == 65536 ensures a * b == 4294967296 && wrap_mul(a, b) == 0 { return a; }\n",
            strict=True,
        )
        expect_ok(
            td, "d2_u64_add_gt",
            "fn u64 f(u64 a) requires a == 18446744073709551615 ensures a + 1 > a { return a; }\n",
            strict=True,
        )
        # Ensure signed INT_MIN / -1 spec definedness remains fail-closed.
        expect_fail(
            td, "d2_sdiv_def_guard",
            "fn i32 f(i32 a, i32 d) requires a == -2147483647 - 1 && d == -1 ensures a / d == 2147483648 { return 0; }\n",
            "INT_MIN / -1", strict=False,
        )
        print("  [ok] D2 math-int spec arithmetic + wrap_add/wrap_sub/wrap_mul + midpoint")

        # 2. Bare contextual ensures / ensures_ok / ensures_err always use v2 (post) meaning
        expect_fail(
            td, "v2_bare_scalar_rej",
            "fn void f(mut u32 x) requires x < 5 ensures x < 5 { x = 100; }\n",
            "postcondition", strict=True,
        )
        expect_ok(
            td, "v2_bare_scalar_old_ok",
            "fn void f(mut u32 x) requires x < 5 ensures old(x) < 5 && x == 100 { x = 100; }\n",
            strict=True,
        )
        expect_fail(
            td, "v2_bare_ok_rej",
            "fn i32 f(mut u32 x) requires x < 5 ensures_ok x < 5 { x = 100; return 0; }\n",
            "ensures_ok", strict=False,
        )
        expect_ok(
            td, "v2_bare_ok_old",
            "fn i32 f(mut u32 x) requires x < 5 ensures_ok old(x) < 5 && x == 100 { x = 100; return 0; }\n",
            strict=False,
        )
        expect_fail(
            td, "v2_bare_err_rej",
            "fn i32 f(mut u32 x) requires x < 5 ensures_err x < 5 { x = 100; return Err(1); }\n",
            "ensures_err", strict=False,
        )
        expect_ok(
            td, "v2_bare_err_old",
            "fn i32 f(mut u32 x) requires x < 5 ensures_err old(x) < 5 && x == 100 { x = 100; return Err(1); }\n",
            strict=False,
        )
        expect_fail(
            td, "v2_bare_struct_rej",
            "struct S { u32 len; }\nfn void f(mut S s) requires s.len < 5 ensures s.len < 5 { s.len = 100; }\n",
            "postcondition", strict=False,
        )
        expect_ok(
            td, "v2_bare_struct_old",
            "struct S { u32 len; }\nfn void f(mut S s) requires s.len < 5 ensures old(s.len) < 5 && s.len == 100 { s.len = 100; }\n",
            strict=False,
        )
        expect_fail(
            td, "v2_bare_arr17_rej",
            "fn void f(mut [17]u32 a) requires a[0] < 5 ensures a[0] < 5 { a[0] = 100; }\n",
            "postcondition", strict=False,
        )
        expect_ok(
            td, "v2_bare_arr17_old",
            "fn void f(mut [17]u32 a) requires a[0] < 5 ensures old(a[0]) < 5 && a[0] == 100 { a[0] = 100; }\n",
            strict=False,
        )
        print("  [ok] bare ensures/ensures_ok/ensures_err always use v2 (post) semantics")

        # 3. Arbitrary-size arrays (> 16 elements) via QF_AUFBV
        expect_ok(
            td, "arr17_get_z3",
            "fn u32 get([17]u32 a, u64 i) requires i < 17 && a[i] < 5 ensures ret < 5 { return a[i]; }\n",
            strict=False,
        )
        expect_ok(
            td, "arr17_get_strict",
            "fn u32 get([17]u32 a, u64 i) requires i < 17 && a[i] < 5 ensures ret < 5 { return a[i]; }\n",
            strict=True,
        )
        expect_ok(
            td, "arr17_mut_frame_ok",
            "fn void set1(mut [17]u32 a, u64 i, u64 j) requires i < 17 && j < 17 && i != j ensures a[i] == 42 && a[j] == old(a[j]) { a[i] = 42; }\n",
            strict=True,
        )
        expect_fail(
            td, "arr17_mut_frame_bad",
            "fn void set1(mut [17]u32 a, u64 i, u64 j) requires i < 17 && j < 17 ensures a[j] == old(a[j]) { a[i] = 42; }\n",
            "postcondition", strict=False,
        )
        expect_ok(
            td, "arr256_get_ok",
            "fn u8 get([256]u8 a, u64 i) requires i < 256 && a[i] == 7 ensures ret == 7 { return a[i]; }\n",
            strict=True,
        )
        expect_ok(
            td, "arr17_struct_field_ok",
            "struct Big { [20]u32 data; }\nfn u32 get(Big b, u64 i) requires i < 20 && b.data[i] < 9 ensures ret < 9 { return b.data[i]; }\n",
            strict=False,
        )
        expect_ok(
            td, "arr17_call_ok",
            "fn u32 id17([17]u32 a, u64 i) requires i < 17 ensures ret == a[i] { return a[i]; }\n"
            "fn u32 caller([17]u32 a, u64 i) requires i < 17 && a[i] == 3 ensures ret == 3 { return id17(a, i); }\n",
            strict=False,
        )
        expect_ok(
            td, "arr17_loop_zero_ok",
            "@no_abort pub fn void zero17(mut [17]u32 a) { for (u64 i = 0; i < 17; i += 1) { a[i] = 0; } }\n",
            strict=False,
        )
        expect_ok(
            td, "arr17_rollback_ok",
            "@strong_fault_rollback fn i32 f(mut [17]u32 a, u64 i) requires i < 17 {\n"
            "    u32 oldv = a[i];\n"
            "    errdefer { a[i] = oldv; }\n"
            "    a[i] = 99;\n"
            "    return Err(1);\n"
            "}\n",
            strict=False,
        )
        expect_fail(
            td, "arr17_rollback_bad",
            "@strong_fault_rollback fn i32 f(mut [17]u32 a, u64 i) requires i < 17 {\n"
            "    a[i] = 99;\n"
            "    return Err(1);\n"
            "}\n",
            "rollback", strict=False,
        )
        print("  [ok] arbitrary-size arrays (>16 elems) via QF_AUFBV incl. rollback/calls/struct fields/loops")

        # 4. Loop invariant hints conjoining with canonical loop bounds & inferred accumulators
        expect_ok(
            td, "loop_no_hint",
            "fn u64 count(u64 n) ensures ret == n { u64 acc = 0; for (u64 i = 0; i < n; i += 1) { acc += 1; } return acc; }\n",
            strict=True,
        )
        expect_ok(
            td, "loop_true_hint_eq",
            "fn u64 count(u64 n) ensures ret == n { u64 acc = 0; for (u64 i = 0; i < n; i += 1) invariant acc == i { acc += 1; } return acc; }\n",
            strict=True,
        )
        expect_ok(
            td, "loop_true_hint_trivial",
            "fn u64 count(u64 n) ensures ret == n { u64 acc = 0; for (u64 i = 0; i < n; i += 1) invariant true { acc += 1; } return acc; }\n",
            strict=True,
        )
        expect_ok(
            td, "loop_true_hint_weak",
            "fn u64 count(u64 n) ensures ret == n { u64 acc = 0; for (u64 i = 0; i < n; i += 1) invariant acc <= n { acc += 1; } return acc; }\n",
            strict=False,
        )
        expect_ok(
            td, "loop_hint_const_hi",
            "fn u64 count10() ensures ret == 10 { u64 acc = 0; for (u64 i = 0; i < 10; i += 1) invariant acc == i { acc += 1; } return acc; }\n",
            strict=False,
        )
        expect_ok(
            td, "loop_hint_step2",
            "fn u64 count5() ensures ret == 5 { u64 acc = 0; for (u64 i = 0; i < 10; i += 2) invariant acc == i / 2 { acc += 1; } return acc; }\n",
            strict=False,
        )
        expect_ok(
            td, "loop_hint_cond_acc",
            "@no_abort fn u64 cap10(u64 n) ensures ret <= 10 { u64 acc = 0; for (u64 i = 0; i < n; i += 1) invariant acc <= 10 { if (acc < 10) { acc += 1; } } return acc; }\n",
            strict=False,
        )
        expect_fail(
            td, "loop_false_hint_1",
            "fn u64 count(u64 n) ensures ret == n { u64 acc = 0; for (u64 i = 0; i < n; i += 1) invariant acc == i + 1 { acc += 1; } return acc; }\n",
            "invariant", strict=False,
        )
        expect_fail(
            td, "loop_false_hint_2",
            "fn u64 count(u64 n) ensures ret == n { u64 acc = 0; for (u64 i = 0; i < n; i += 1) invariant acc == 2 * i { acc += 1; } return acc; }\n",
            "invariant", strict=False,
        )
        print("  [ok] loop invariant hints strictly add to canonical bounds and inferred accumulators")

        # 6. Human-readable counterexamples
        for name, src, expected in [
            ("ce_i32_neg", "fn i32 f(i32 x) requires x < 0 ensures x >= 0 { return x; }\n", "x = -1"),
            ("ce_bool", "fn bool f(bool flag) ensures ret == true { return flag; }\n", "flag = false"),
            ("ce_struct", "struct S { u32 len; }\nfn u32 f(S s) ensures ret < 5 { return s.len; }\n", "s.len = 5"),
            ("ce_arr_el", "fn u32 f([4]u32 a) ensures ret < 5 { return a[0]; }\n", "a[0] = 5"),
        ]:
            err = expect_fail(td, name, src, expected, strict=False)
            assert "#x" not in err and "define-fun" not in err, err
        print("  [ok] human-readable counterexamples (u32, signed i32, bool, struct field, array element)")

    print(f"ALL pre-Phase-6 regression checks passed (strict_cert={HAS_STRICT})")


if __name__ == "__main__":
    main()
