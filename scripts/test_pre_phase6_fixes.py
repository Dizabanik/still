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
import signal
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


def run_c_caller_case(td: pathlib.Path, name: str, wky_src: str, c_src: str, opt: str,
                      expect_trap=None, expect_stdout=None, expect_rc=0, extra_flags=()):
    wf = td / f"{name}_{opt[1:]}.wky"
    of = td / f"{name}_{opt[1:]}.o"
    cf = td / f"{name}_{opt[1:]}.c"
    exe = td / f"{name}_{opt[1:]}.bin"
    wf.write_text(wky_src)
    cf.write_text(c_src)
    cmd = [str(STILL), "--verify-contracts", "--no-vc-cache", *extra_flags,
           opt, "--emit-mir-obj", str(of), str(wf)]
    r = subprocess.run(cmd, capture_output=True, text=True, env=ENV)
    assert r.returncode == 0, f"{name} {opt} compile failed:\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}"
    cc = subprocess.run(["cc", opt, str(cf), str(of), "-o", str(exe)], capture_output=True, text=True)
    assert cc.returncode == 0, f"{name} {opt} link failed:\n{cc.stderr}"
    run = subprocess.run([str(exe)], capture_output=True, text=True)
    if expect_trap is not None:
        assert run.returncode != -signal.SIGSEGV, f"{name} {opt} SEGFAULTED!"
        assert run.returncode != 0, f"{name} {opt} failed to trap! stdout={run.stdout!r}"
        assert expect_trap in run.stderr, (
            f"{name} {opt} wrong trap (rc={run.returncode}): {run.stderr!r}"
        )
    else:
        assert run.returncode == expect_rc, (
            f"{name} {opt} bad rc={run.returncode} want={expect_rc} stderr={run.stderr!r}"
        )
        if expect_stdout is not None:
            assert run.stdout == expect_stdout, (
                f"{name} {opt} bad stdout={run.stdout!r} want={expect_stdout!r}"
            )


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
            "fn i32 f(mut u32 x) requires x < 5 ensures_err x < 5 { x = 100; return err(1); }\n",
            "ensures_err", strict=False,
        )
        expect_ok(
            td, "v2_bare_err_old",
            "fn i32 f(mut u32 x) requires x < 5 ensures_err old(x) < 5 && x == 100 { x = 100; return err(1); }\n",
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
            "    return err(1);\n"
            "}\n",
            strict=False,
        )
        expect_fail(
            td, "arr17_rollback_bad",
            "@strong_fault_rollback fn i32 f(mut [17]u32 a, u64 i) requires i < 17 {\n"
            "    a[i] = 99;\n"
            "    return err(1);\n"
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

        # 7. Mut field / array / element havoc soundness regressions
        expect_fail(
            td, "havoc_mut_s_big",
            "struct S { [17]u32 big; }\n"
            "fn void clobber(mut [17]u32 a) { a[0] = 999; }\n"
            "fn void test(mut S s) requires s.big[0] == 1 ensures s.big[0] == 1 { clobber(mut s.big); }\n",
            "postcondition", strict=False,
        )
        expect_fail(
            td, "havoc_mut_s_small",
            "struct S { [4]u32 small; }\n"
            "fn void clobber(mut [4]u32 a) { a[0] = 999; }\n"
            "fn void test(mut S s) requires s.small[0] == 1 ensures s.small[0] == 1 { clobber(mut s.small); }\n",
            "postcondition", strict=False,
        )
        expect_fail(
            td, "havoc_mut_arr_elem",
            "fn void clobber(mut u32 x) { x = 999; }\n"
            "fn void test(mut [17]u32 a) requires a[0] == 1 ensures a[0] == 1 { clobber(mut a[0]); }\n",
            "postcondition", strict=False,
        )
        expect_ok(
            td, "havoc_mut_s_big_post_ok",
            "struct S { [17]u32 big; u32 keep; }\n"
            "fn void set0(mut [17]u32 a) ensures a[0] == 42 { a[0] = 42; }\n"
            "fn void test(mut S s) requires s.keep == 7 ensures s.big[0] == 42 && s.keep == 7 { set0(mut s.big); }\n",
            strict=False,
        )
        expect_ok(
            td, "havoc_mut_s_small_post_ok",
            "struct S { [4]u32 small; u32 keep; }\n"
            "fn void set0(mut [4]u32 a) ensures a[0] == 42 { a[0] = 42; }\n"
            "fn void test(mut S s) requires s.keep == 7 ensures s.small[0] == 42 && s.keep == 7 { set0(mut s.small); }\n",
            strict=False,
        )
        expect_fail(
            td, "havoc_mut_nested_struct",
            "struct Inner { u32 x; }\n"
            "struct Outer { Inner inner; }\n"
            "fn void clobber(mut Inner i) { i.x = 999; }\n"
            "fn void test(mut Outer o) requires o.inner.x == 1 ensures o.inner.x == 1 { clobber(mut o.inner); }\n",
            strict=False,
        )
        print("  [ok] mut struct array / element / nested-struct call havoc soundness")

        # 8. Live C-caller runtime-guard tests matching D2 math-int semantics (-O0 and -O3)
        wky_sum_na = (
            "@no_abort pub fn u32 read_sum(u32 a, u32 b) requires a + b <= 10 {\n"
            "    [11]u32 arr = {0,1,2,3,4,5,6,7,8,9,10};\n"
            "    return arr[a + b];\n"
            "}\n"
        )
        # Verify @no_abort actually elided body overflow/bounds traps while keeping the D2 entry guard.
        ir_wf = td / "read_sum_na.wky"
        ir_ll = td / "read_sum_na.ll"
        ir_wf.write_text(wky_sum_na)
        ir_r = subprocess.run(
            [str(STILL), "--verify-contracts", "--no-vc-cache", "-O3",
             "--emit-mir-ir", str(ir_ll), str(ir_wf)],
            capture_output=True, text=True, env=ENV,
        )
        assert ir_r.returncode == 0, ir_r.stderr
        ir_txt = ir_ll.read_text()
        fn_pos = ir_txt.find("define i32 @read_sum(")
        assert fn_pos >= 0, "missing @read_sum in IR"
        fn_end = ir_txt.find("\n}\n", fn_pos)
        fn_ir = ir_txt[fn_pos:fn_end]
        assert "with.overflow" not in fn_ir and "@wky_trap" not in fn_ir, fn_ir
        assert "add nuw i33" in fn_ir and "@__wky_precond_trap" in fn_ir, fn_ir

        for opt in ("-O0", "-O3"):
            run_c_caller_case(
                td, "rt_u32_sum_ok", wky_sum_na,
                '#include <stdio.h>\n#include <stdint.h>\n'
                'extern uint32_t read_sum(uint32_t, uint32_t);\n'
                'int main(){ printf("%u\\n", read_sum(3u, 4u)); return 0; }\n',
                opt, expect_stdout="7\n",
            )
            run_c_caller_case(
                td, "rt_u32_sum_wrap1", wky_sum_na,
                '#include <stdint.h>\nextern uint32_t read_sum(uint32_t, uint32_t);\n'
                'int main(){ return (int)read_sum(0xFFFFFFFFu, 1u); }\n',
                opt, expect_trap="precondition violated",
            )
            run_c_caller_case(
                td, "rt_u32_sum_wrap2", wky_sum_na,
                '#include <stdint.h>\nextern uint32_t read_sum(uint32_t, uint32_t);\n'
                'int main(){ return (int)read_sum(0xFFFFFFFFu, 2u); }\n',
                opt, expect_trap="precondition violated",
            )
            run_c_caller_case(
                td, "rt_u64_sum_wrap",
                "@no_abort pub fn u64 read_u64(u64 a, u64 b) requires a + b <= 10 {\n"
                "    [11]u64 arr = {0,1,2,3,4,5,6,7,8,9,10};\n"
                "    return arr[a + b];\n"
                "}\n",
                '#include <stdint.h>\nextern uint64_t read_u64(uint64_t, uint64_t);\n'
                'int main(){ return (int)read_u64(UINT64_MAX, 1ULL); }\n',
                opt, expect_trap="precondition violated",
            )
            run_c_caller_case(
                td, "rt_i32_add_wrap",
                "pub fn i32 f_i32(i32 a, i32 b) requires a + b <= 10 { return 1; }\n",
                '#include <stdint.h>\nextern int32_t f_i32(int32_t, int32_t);\n'
                'int main(){ return f_i32(INT32_MAX, 1); }\n',
                opt, expect_trap="precondition violated",
            )
            run_c_caller_case(
                td, "rt_i32_sub_wrap",
                "pub fn i32 f_i32s(i32 a, i32 b) requires a - b >= 0 { return 1; }\n",
                '#include <stdint.h>\nextern int32_t f_i32s(int32_t, int32_t);\n'
                'int main(){ return f_i32s(INT32_MIN, 1); }\n',
                opt, expect_trap="precondition violated",
            )
            run_c_caller_case(
                td, "rt_u32_mul_wrap",
                "pub fn u32 f_mul(u32 a, u32 b) requires a * b <= 10 { return 1; }\n",
                '#include <stdint.h>\nextern uint32_t f_mul(uint32_t, uint32_t);\n'
                'int main(){ return (int)f_mul(65536u, 65536u); }\n',
                opt, expect_trap="precondition violated",
            )
            run_c_caller_case(
                td, "rt_u32_sub_neg_trap",
                "pub fn u32 f_usub1(u32 a, u32 b) requires a - b >= 0 && a - b <= 10 { return 1; }\n",
                '#include <stdint.h>\nextern uint32_t f_usub1(uint32_t, uint32_t);\n'
                'int main(){ return (int)f_usub1(0u, 1u); }\n',
                opt, expect_trap="precondition violated",
            )
            run_c_caller_case(
                td, "rt_u32_sub_neg_ok",
                "pub fn u32 f_usub2(u32 a, u32 b) requires a - b <= 10 { return 42; }\n",
                '#include <stdio.h>\n#include <stdint.h>\n'
                'extern uint32_t f_usub2(uint32_t, uint32_t);\n'
                'int main(){ printf("%u\\n", f_usub2(0u, 1u)); return 0; }\n',
                opt, expect_stdout="42\n",
            )
            run_c_caller_case(
                td, "rt_sub_lt_add_mix_ok",
                "pub fn u32 f_smix(u32 a, u32 b, u32 c, u32 d) requires (a - b) < (c + d) { return 7; }\n",
                '#include <stdio.h>\n#include <stdint.h>\n'
                'extern uint32_t f_smix(uint32_t, uint32_t, uint32_t, uint32_t);\n'
                'int main(){ printf("%u %u\\n", f_smix(10u, 0u, 0xFFFFFFFFu, 1u), f_smix(0u, 1u, 0u, 0u)); return 0; }\n',
                opt, expect_stdout="7 7\n",
            )
            run_c_caller_case(
                td, "rt_sub_lt_add_mix_trap",
                "pub fn u32 f_smix2(u32 a, u32 b, u32 c, u32 d) requires (a - b) < (c + d) { return 7; }\n",
                '#include <stdint.h>\n'
                'extern uint32_t f_smix2(uint32_t, uint32_t, uint32_t, uint32_t);\n'
                'int main(){ return (int)f_smix2(0xFFFFFFFFu, 0u, 0xFFFFFFFFu, 0u); }\n',
                opt, expect_trap="precondition violated",
            )
            run_c_caller_case(
                td, "rt_wrap_add_body_traps",
                "pub fn u32 f_wrap(u32 a, u32 b) requires wrap_add(a, b) <= 10 {\n"
                "    [11]u32 arr = {0,1,2,3,4,5,6,7,8,9,10};\n"
                "    return arr[a + b];\n"
                "}\n",
                '#include <stdint.h>\nextern uint32_t f_wrap(uint32_t, uint32_t);\n'
                'int main(){ return (int)f_wrap(0xFFFFFFFFu, 1u); }\n',
                opt, expect_trap="Whisky: trap:",
            )
            run_c_caller_case(
                td, "rt_pow2",
                "pub fn u64 f_pow2(u64 cap) requires cap > 0 && (cap & (cap - 1)) == 0 { return cap; }\n",
                '#include <stdio.h>\n#include <stdint.h>\n'
                'extern uint64_t f_pow2(uint64_t);\n'
                'int main(){ printf("%llu\\n", (unsigned long long)f_pow2(8ULL)); return 0; }\n',
                opt, expect_stdout="8\n",
            )
            run_c_caller_case(
                td, "rt_pow2_bad",
                "pub fn u64 f_pow2b(u64 cap) requires cap > 0 && (cap & (cap - 1)) == 0 { return cap; }\n",
                '#include <stdint.h>\nextern uint64_t f_pow2b(uint64_t);\n'
                'int main(){ return (int)f_pow2b(6ULL); }\n',
                opt, expect_trap="precondition violated",
            )
            run_c_caller_case(
                td, "rt_neg_i32_min",
                "pub fn i32 f_neg(i32 x) requires -x >= 0 { return 9; }\n",
                '#include <stdio.h>\n#include <stdint.h>\n'
                'extern int32_t f_neg(int32_t);\n'
                'int main(){ printf("%d\\n", f_neg(INT32_MIN)); return 0; }\n',
                opt, expect_stdout="9\n",
            )
            run_c_caller_case(
                td, "rt_div64_guarded_trap",
                "pub fn i64 f_dg64(i64 a, i64 d) requires d != 0 && !(a == -9223372036854775807 - 1 && d == -1) && a / d <= 10 { return 9; }\n",
                '#include <stdint.h>\nextern int64_t f_dg64(int64_t, int64_t);\n'
                'int main(){ return (int)f_dg64(INT64_MIN, -1LL); }\n',
                opt, expect_trap="precondition violated",
            )
            run_c_caller_case(
                td, "rt_struct_inv_ptr_ok",
                "@inv(lo + len <= 10)\npub struct span { u32 lo; u32 len; }\n"
                "@no_abort pub fn u32 use_span(mut span s) { [11]u32 arr = {0,1,2,3,4,5,6,7,8,9,10}; return arr[s.lo + s.len]; }\n",
                '#include <stdio.h>\n#include <stdint.h>\n'
                'typedef struct { uint32_t lo; uint32_t len; } span;\n'
                'extern uint32_t use_span(span*);\n'
                'int main(){ span s = {3u, 5u}; printf("%u\\n", use_span(&s)); return 0; }\n',
                opt, expect_stdout="8\n",
            )
            run_c_caller_case(
                td, "rt_struct_inv_ptr_wrap",
                "@inv(lo + len <= 10)\npub struct span { u32 lo; u32 len; }\n"
                "@no_abort pub fn u32 use_span(mut span s) { [11]u32 arr = {0,1,2,3,4,5,6,7,8,9,10}; return arr[s.lo + s.len]; }\n",
                '#include <stdint.h>\n'
                'typedef struct { uint32_t lo; uint32_t len; } span;\n'
                'extern uint32_t use_span(span*);\n'
                'int main(){ span s = {0xFFFFFFFFu, 1u}; return (int)use_span(&s); }\n',
                opt, expect_trap="struct invariant violated",
            )
            run_c_caller_case(
                td, "rt_refinement_wrap",
                "type Small = u32 where it + 1 <= 10;\n"
                "pub fn u32 use_small(Small x) { [11]u32 arr = {0,1,2,3,4,5,6,7,8,9,10}; return arr[x + 1]; }\n",
                '#include <stdint.h>\nextern uint32_t use_small(uint32_t);\n'
                'int main(){ return (int)use_small(0xFFFFFFFFu); }\n',
                opt, expect_trap="refinement predicate violated",
            )
            run_c_caller_case(
                td, "rt_wide_req_keeps_body_traps",
                "pub fn u64 f_wide(u64 a, u64 b, u64 c) "
                "requires (a == 1 && b == 1 && c == 1) || (a <= 2 && b <= 2 && c <= 2 && a * b * c <= 10) {\n"
                "    [11]u64 arr = {0,1,2,3,4,5,6,7,8,9,10};\n"
                "    return arr[a * b * c];\n"
                "}\n",
                '#include <stdint.h>\nextern uint64_t f_wide(uint64_t, uint64_t, uint64_t);\n'
                'int main(){ return (int)f_wide(1ULL<<32, 1ULL<<32, 1ULL); }\n',
                opt, expect_trap="Whisky: trap:",
            )
            run_c_caller_case(
                td, "rt_arr17_exec",
                "pub fn u32 set_and_read(mut [17]u32 a, u64 i) requires i < 17 { a[i] = 77; return a[i]; }\n",
                '#include <stdio.h>\n#include <stdint.h>\n'
                'extern uint32_t set_and_read(uint32_t*, uint64_t);\n'
                'int main(){ uint32_t a[17]={0}; uint32_t r=set_and_read(a, 16); printf("%u %u\\n", r, a[16]); return 0; }\n',
                opt, expect_stdout="77 77\n",
            )
        print("  [ok] live C-caller D2 runtime-guard matrix (-O0 and -O3) + @no_abort trap elision")

        # 9. D3 canonical `return` keyword in postconditions (including param literally named `ret`)
        expect_ok(
            td, "d3_return_bare",
            "fn u32 inc(u32 x) requires x < 10 ensures return == x + 1 { return x + 1; }\n",
            strict=True,
        )
        expect_ok(
            td, "d3_return_param_named_ret",
            "fn u32 f(u32 ret) requires ret < 10 ensures return == ret + 1 { return ret + 1; }\n",
            strict=True,
        )
        expect_fail(
            td, "d3_return_param_named_ret_bad",
            "fn u32 f(u32 ret) requires ret < 10 ensures return == ret { return ret + 1; }\n",
            "postcondition", strict=False,
        )
        expect_ok(
            td, "d3_return_ok_err",
            "fn i32 f(u32 x) requires x < 10 ensures_ok return == 0 ensures_err return == 1 {\n"
            "    if (x == 0) { return err(1); }\n"
            "    return 0;\n"
            "}\n",
            strict=False,
        )
        expect_ok(
            td, "d3_return_callee_summary",
            "fn u32 add1(u32 x) requires x < 10 ensures return == x + 1 { return x + 1; }\n"
            "fn u32 add2(u32 x) requires x < 9 ensures return == x + 2 { return add1(add1(x)); }\n",
            strict=True,
        )
        expect_fail(
            td, "d3_return_in_requires_rej",
            "fn u32 f(u32 x) requires return == x { return x; }\n",
            "not a parameter", strict=False,
        )
        expect_fail(
            td, "d3_post_return_rej",
            "fn u32 f(u32 x) ensures post(return) == x { return x; }\n",
            "not 'return'", strict=False,
        )
        expect_fail(
            td, "d3_old_return_rej",
            "fn u32 f(u32 x) ensures old(return) == x { return x; }\n",
            "not 'return'", strict=False,
        )
        print("  [ok] D3 canonical `return` in postconditions (collision-free with param `ret`)")

    print(f"ALL pre-Phase-6 regression checks passed (strict_cert={HAS_STRICT})")


if __name__ == "__main__":
    main()
