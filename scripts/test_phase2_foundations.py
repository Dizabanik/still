#!/usr/bin/env python3
"""Priority 3.5 / Phase 2 foundations & exit examples test suite.

Covers:
  1. `spec fn` and `proof fn`: purity, termination, LLVM IR erasure, runtime-call
     ban, and `ghost lemma(...);` proof reuse in `contract_check`.
  2. Call-site outcome-specific `@ensures_ok` propagation (non-faulting callee
     propagates in both `contract_check` and `Vir`; faulting callee does NOT).
  3. `lean_export.c` explicit fail-closed rejection on `@ensures_ok`/`@ensures_err`.
  4. Mathematical specification arithmetic (`--vir-check --vir-math-int`) with
     machine-correspondence overflow rejection.
  5. Phase 2 exit examples through live `cvc5 1.5.0 CPC + Ethos 0.3.0`:
     - iterative binary search (`bsearch4` on `[4]i32`, positive + buggy negative)
     - 4-element sorting network (`sort4_perm`, sortedness + exact 24-way bijection
       permutation, positive + duplicate-overwrite negative).
"""

import itertools
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
STILL = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT / "build-cmake" / "still"


def build_env():
    env = os.environ.copy()
    extra = [
        str(ROOT / "third_party" / "cvc5-bin" / "cvc5-macOS-arm64-static" / "bin"),
        str(ROOT / "third_party" / "cvc5-bin" / "cvc5-Linux-x86_64-static" / "bin"),
        str(ROOT / "third_party" / "ethos-bin"),
        "/opt/homebrew/opt/llvm/bin",
    ]
    env["PATH"] = ":".join([p for p in extra if Path(p).is_dir()] + [env.get("PATH", "")])
    cpc = ROOT / "third_party" / "cvc5" / "proofs" / "eo" / "cpc" / "Cpc.eo"
    if cpc.is_file():
        env["WKY_ETHOS_CPC_SIG"] = str(cpc)
    return env


ENV = build_env()
HAS_STRICT = bool(shutil.which("cvc5", path=ENV["PATH"]) and shutil.which("ethos", path=ENV["PATH"]))


def run_still(td: Path, name: str, src: str, flags: list[str]):
    p = td / name
    p.write_text(src)
    return subprocess.run([str(STILL)] + flags + [str(p)], capture_output=True, text=True, env=ENV)


def test_spec_and_proof_fns(td: Path):
    # 1. Valid spec fn + proof fn, used via `ghost lemma_pos(x);` and completely erased from LLVM IR
    ll_path = td / "sp_ok.ll"
    ok_src = """
spec fn bool in_small_range(u32 x)
    ensures ret == (x < 100)
{
    return x < 100;
}

proof fn void lemma_inc_pos(u32 x)
    requires x < 100
    ensures x < 101
{
}

@no_abort
@requires(x < 100)
@ensures(ret == x + 1 && ret <= 101)
pub fn u32 use_lemma(u32 x) {
    ghost lemma_inc_pos(x);
    return x + 1;
}
"""
    r = run_still(td, "sp_ok.wky", ok_src, ["--verify-contracts", "--no-vc-cache", "--emit-mir-ir", str(ll_path)])
    assert r.returncode == 0, (r.stdout, r.stderr)
    ir = ll_path.read_text()
    assert "in_small_range" not in ir, ir
    assert "lemma_inc_pos" not in ir, ir
    assert "@use_lemma" in ir, ir

    # 2. Calling lemma when precondition is violated must fail contract verification
    bad_pre = """
proof fn void lemma_need_small(u32 x)
    requires x < 10
    ensures x < 11
{
}
@no_abort
@requires(x < 100)
pub fn u32 bad_caller(u32 x) {
    ghost lemma_need_small(x);
    return x;
}
"""
    r_bp = run_still(td, "sp_bad_pre.wky", bad_pre, ["--verify-contracts", "--no-vc-cache"])
    assert r_bp.returncode != 0 and "requires" in r_bp.stderr, r_bp.stderr

    # 3. Runtime (non-ghost) call to erased spec fn / proof fn must fail MIR hygiene
    for label, call_name in [("rt_spec", "my_spec"), ("rt_proof", "my_proof")]:
        src = f"""
spec fn u32 my_spec(u32 x) {{ return x; }}
proof fn void my_proof(u32 x) {{ }}
pub fn u32 caller(u32 x) {{
    {"u32 y = my_spec(x); return y;" if call_name == "my_spec" else "my_proof(x); return x;"}
}}
"""
        r_rt = run_still(td, f"{label}.wky", src, ["--check-mir"])
        assert r_rt.returncode != 0 and "erased" in r_rt.stderr, (label, r_rt.stderr)

    # 4. Impure/allocating/global-accessing spec fn / proof fn must fail MIR hygiene
    for label, src in [
        ("sp_alloc", "spec fn void bad() { owner<i64> p = own(1); }\n"),
        ("sp_global", "u32 g = 0;\nspec fn u32 bad() { return g; }\n"),
        ("pr_unsafe", "unsafe proof fn void bad() { }\n"),
        ("pr_loop", "proof fn void bad() { while (true) invariant true { } }\n"),
    ]:
        r_bad = run_still(td, f"{label}.wky", src, ["--verify-contracts", "--no-vc-cache"])
        assert r_bad.returncode != 0, (label, r_bad.stdout, r_bad.stderr)

    print("  [ok] spec fn / proof fn purity, termination, ghost lemma reuse, runtime-call ban, LLVM IR erasure")


def test_outcome_call_sites_and_lean_export(td: Path):
    # Non-faulting callee `@ensures_ok` propagates to caller in BOTH contract_check and Vir
    ok_prop = """
@no_abort
@requires(x < 100)
@ensures_ok(ret >= 10)
fn u32 helper_ok(u32 x) {
    if (x < 10) { return 10; }
    return x;
}
@no_abort
@requires(x < 100)
@ensures(ret >= 10)
pub fn u32 caller_ok(u32 x) {
    return helper_ok(x);
}
"""
    rc = run_still(td, "ok_prop.wky", ok_prop, ["--verify-contracts", "--no-vc-cache"])
    assert rc.returncode == 0, (rc.stdout, rc.stderr)
    if HAS_STRICT:
        rv = run_still(td, "ok_prop.wky", ok_prop, ["--vir-check"])
        assert rv.returncode == 0 and "vir: PASS" in rv.stdout, (rv.stdout, rv.stderr)

    # Faulting callee `@ensures_ok` must NOT be assumed by caller unconditionally!
    fault_prop = """
@boundary
@ensures_ok(ret == 42)
fn result<u32, i32> may_fail(bool ok) {
    if (ok) { return 42; }
    return err(1);
}
@no_abort
@ensures(ret == 42)
pub fn u32 unsound_caller(bool ok) {
    result<u32, i32> r = may_fail(ok);
    return 0;
}
"""
    r_fp = run_still(td, "fault_prop.wky", fault_prop, ["--verify-contracts", "--no-vc-cache"])
    assert r_fp.returncode != 0, (r_fp.stdout, r_fp.stderr)

    # lean_export.c now emits real Lean 4 Except outcome predicates (and stays fail-closed on unsupported types)
    lean_out = td / "Challenge.lean"
    lean_src = """
@boundary
@requires(d <= 1000)
@ensures_ok(ret == d + 1)
@ensures_err(ret == 1)
pub fn result<u32, i32> inc_or_err(u32 d) {
    if (d == 0) { return err(1); }
    return d + 1;
}
@boundary
@ensures_ok(ret >= 1)
pub fn u32 outcome_fn(u32 x) { return 1; }
"""
    r_le = run_still(td, "lean_ok_export.wky", lean_src, ["--emit-lean-challenge", str(lean_out)])
    assert r_le.returncode == 0 and lean_out.is_file(), (r_le.stdout, r_le.stderr)
    lean_txt = lean_out.read_text()
    assert "inc_or_err_ok_post" in lean_txt and "inc_or_err_err_post" in lean_txt, lean_txt
    assert "Except Int32 (BitVec 32)" in lean_txt and "Except.ok" in lean_txt and "Except.error" in lean_txt, lean_txt
    assert "outcome_fn_ok_post" in lean_txt, lean_txt
    lean_bin = shutil.which("lean")
    if lean_bin:
        ch_olean = td / "Challenge.olean"
        rl = subprocess.run([lean_bin, str(lean_out), "-o", str(ch_olean)], cwd=str(td), capture_output=True, text=True)
        assert rl.returncode == 0 and "warning" not in rl.stderr.lower(), (rl.stdout, rl.stderr)
        sol = td / "Solution.lean"
        sol.write_text(
            "import Challenge\n"
            "open Whisky.Challenge\n"
            "def inc_or_err_impl (d : BitVec 32) : Except Int32 (BitVec 32) :=\n"
            "  if d == 0 then Except.error (1 : Int32) else Except.ok (d + (BitVec.ofNat 32 1))\n"
            "theorem inc_or_err_ok : inc_or_err_spec_ok inc_or_err_impl := by\n"
            "  intro d _hd\n"
            "  by_cases h : d = 0#32 <;> simp [inc_or_err_impl, inc_or_err_post, inc_or_err_ok_post, inc_or_err_err_post, h]\n"
            "def outcome_fn_impl (_x : BitVec 32) : BitVec 32 := BitVec.ofNat 32 1\n"
            "theorem outcome_fn_ok : outcome_fn_spec_ok outcome_fn_impl := by\n"
            "  intro x _hx\n"
            "  unfold outcome_fn_impl outcome_fn_post outcome_fn_ok_post\n"
            "  decide\n"
            "#print axioms inc_or_err_ok\n"
            "#print axioms outcome_fn_ok\n"
        )
        env = dict(os.environ)
        env["LEAN_PATH"] = str(td)
        rs = subprocess.run([lean_bin, str(sol)], capture_output=True, text=True, env=env)
        assert rs.returncode == 0 and "warning" not in rs.stderr.lower(), (rs.stdout, rs.stderr)
        assert "sorryAx" not in rs.stdout and "ofReduceBool" not in rs.stdout, rs.stdout

    # Struct return types now export cleanly with `deriving Inhabited, DecidableEq` and typecheck in Lean 4.
    lean_st = td / "StructChallenge.lean"
    lean_st_src = """
struct S { u32 x; }
@boundary
@ensures_ok(ret.x >= 0)
pub fn S ok_struct_fn() { return S { x: 1 }; }
"""
    r_ls = run_still(td, "lean_ok_struct.wky", lean_st_src, ["--emit-lean-challenge", str(lean_st)])
    assert r_ls.returncode == 0 and "structure S where" in lean_st.read_text(), (r_ls.stdout, r_ls.stderr)
    if lean_bin:
        rl = subprocess.run([lean_bin, str(lean_st)], capture_output=True, text=True)
        assert rl.returncode == 0, (rl.stdout, rl.stderr)

    # Unsupported return type (vec / slice) must still fail closed in lean_export.c.
    lean_bad = td / "BadChallenge.lean"
    lean_bad_src = """
@boundary @effects(alloc)
pub fn vec<u8> bad_vec_fn() { vec<u8> v = vec_new(); return v; }
"""
    r_lb = run_still(td, "lean_bad_vec.wky", lean_bad_src, ["--emit-lean-challenge", str(lean_bad)])
    assert r_lb.returncode != 0 and "unsupported" in r_lb.stderr, (r_lb.stdout, r_lb.stderr)

    print("  [ok] outcome call-site @ensures_ok propagation + faulting non-propagation + Lean 4.37 Except/struct export")


def test_math_int_and_phase2_exit_examples(td: Path):
    if not HAS_STRICT:
        print("  [skip] cvc5/ethos unavailable; skipping live CPC Phase 2 exit examples")
        return

    # 1. Mathematical arithmetic mode (QF_LIA): machine-correspondence overflow rejected
    mi_bad = """
@no_abort
pub fn u32 ovf_mi(u32 a, u32 b) {
    return a + b;
}
"""
    r_mb = run_still(td, "mi_bad.wky", mi_bad, ["--vir-check", "--vir-math-int"])
    assert r_mb.returncode != 0 and "overflow" in r_mb.stderr, (r_mb.stdout, r_mb.stderr)

    mi_ok = """
@no_abort
@requires(a <= 1000 && b <= 1000)
@ensures(ret == a + b && ret <= 2000)
pub fn u32 add_mi(u32 a, u32 b) {
    return a + b;
}
"""
    r_mo = run_still(td, "mi_ok.wky", mi_ok, ["--vir-check", "--vir-math-int"])
    assert r_mo.returncode == 0 and "mode=math_int" in r_mo.stdout, (r_mo.stdout, r_mo.stderr)

    # 2. Iterative Binary Search (`bsearch4` on `[4]i32`) via live cvc5 CPC + Ethos
    bsearch4 = """
@total
@no_abort
pub fn u64 bsearch4([4]i32 a, i32 target)
    requires a[0] <= a[1] && a[1] <= a[2] && a[2] <= a[3]
    ensures (ret < 4 && a[ret] == target) || (ret == 4 && a[0] != target && a[1] != target && a[2] != target && a[3] != target)
{
    u64 lo = 0;
    u64 hi = 4;
    while (lo < hi)
        invariant lo <= hi && hi <= 4 && (0 >= lo || a[0] < target) && (1 >= lo || a[1] < target) && (2 >= lo || a[2] < target) && (3 >= lo || a[3] < target) && (hi > 0 || a[0] > target) && (hi > 1 || a[1] > target) && (hi > 2 || a[2] > target) && (hi > 3 || a[3] > target)
        decreases hi - lo
    {
        u64 mid = lo + (hi - lo) / 2;
        if (a[mid] == target) {
            return mid;
        }
        if (a[mid] < target) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return 4;
}
"""
    r_bs = run_still(td, "bsearch4.wky", bsearch4, ["--vir-check"])
    assert r_bs.returncode == 0 and "vir: PASS" in r_bs.stdout, (r_bs.stdout, r_bs.stderr)

    # Buggy binary search (returns mid + 1) must be refuted!
    bsearch4_bad = bsearch4.replace("return mid;", "return mid + 1;")
    r_bsb = run_still(td, "bsearch4_bad.wky", bsearch4_bad, ["--vir-check"])
    assert r_bsb.returncode != 0 and "[false_claim]" in r_bsb.stderr, (r_bsb.stdout, r_bsb.stderr)

    # 2b. Full 8-element Iterative Binary Search (`bsearch8` on `[8]i32`) via pure QF_BV scalarization
    bsearch8 = """
@total
@no_abort
pub fn u64 bsearch8([8]i32 a, i32 target)
    requires a[0] <= a[1] && a[1] <= a[2] && a[2] <= a[3] && a[3] <= a[4] && a[4] <= a[5] && a[5] <= a[6] && a[6] <= a[7]
    ensures (ret < 8 && a[ret] == target) || (ret == 8 && a[0] != target && a[1] != target && a[2] != target && a[3] != target && a[4] != target && a[5] != target && a[6] != target && a[7] != target)
{
    u64 lo = 0;
    u64 hi = 8;
    while (lo < hi)
        invariant lo <= hi && hi <= 8 && (0 >= lo || a[0] < target) && (1 >= lo || a[1] < target) && (2 >= lo || a[2] < target) && (3 >= lo || a[3] < target) && (4 >= lo || a[4] < target) && (5 >= lo || a[5] < target) && (6 >= lo || a[6] < target) && (7 >= lo || a[7] < target) && (hi > 0 || a[0] > target) && (hi > 1 || a[1] > target) && (hi > 2 || a[2] > target) && (hi > 3 || a[3] > target) && (hi > 4 || a[4] > target) && (hi > 5 || a[5] > target) && (hi > 6 || a[6] > target) && (hi > 7 || a[7] > target)
        decreases hi - lo
    {
        u64 mid = lo + (hi - lo) / 2;
        if (a[mid] == target) {
            return mid;
        }
        if (a[mid] < target) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return 8;
}
"""
    r_bs8 = run_still(td, "bsearch8.wky", bsearch8, ["--vir-check"])
    assert r_bs8.returncode == 0 and "vir: PASS" in r_bs8.stdout, (r_bs8.stdout, r_bs8.stderr)

    # 3. True in-place `mut [4]i32` sorting network with swaps inside `if` branches + exact 24-way permutation
    perm24_arr = " || ".join(
        "(" + " && ".join(f"post(a)[{i}] == old(a)[{p[i]}]" for i in range(4)) + ")"
        for p in itertools.permutations(range(4))
    )
    sort4_arr = f"""
@total
@no_abort
pub fn i32 sort4(mut [4]i32 a)
    ensures post(a)[0] <= post(a)[1] && post(a)[1] <= post(a)[2] && post(a)[2] <= post(a)[3]
    ensures ({perm24_arr})
{{
    if (a[0] > a[1]) {{ i32 t = a[0]; a[0] = a[1]; a[1] = t; }}
    if (a[2] > a[3]) {{ i32 t = a[2]; a[2] = a[3]; a[3] = t; }}
    if (a[0] > a[2]) {{ i32 t = a[0]; a[0] = a[2]; a[2] = t; }}
    if (a[1] > a[3]) {{ i32 t = a[1]; a[1] = a[3]; a[3] = t; }}
    if (a[1] > a[2]) {{ i32 t = a[1]; a[1] = a[2]; a[2] = t; }}
    return 0;
}}
"""
    r_sa = run_still(td, "sort4_arr.wky", sort4_arr, ["--vir-check"])
    assert r_sa.returncode == 0 and "vir: PASS" in r_sa.stdout, (r_sa.stdout, r_sa.stderr)

    sort4_arr_dup = f"""
@total
@no_abort
pub fn i32 sort4_arr_dup(mut [4]i32 a)
    ensures post(a)[0] <= post(a)[1] && post(a)[1] <= post(a)[2] && post(a)[2] <= post(a)[3]
    ensures ({perm24_arr})
{{
    a[0] = 0; a[1] = 0; a[2] = 0; a[3] = 0;
    return 0;
}}
"""
    r_sad = run_still(td, "sort4_arr_dup.wky", sort4_arr_dup, ["--vir-check"])
    assert r_sad.returncode != 0 and "[false_claim]" in r_sad.stderr, (r_sad.stdout, r_sad.stderr)

    # 3a. Same scalarized fixed-array parity under Z3 `--verify-contracts` + dynamic index write + caller post(a)
    r_bs8_cc = run_still(td, "bsearch8.wky", bsearch8, ["--verify-contracts", "--no-vc-cache"])
    assert r_bs8_cc.returncode == 0, (r_bs8_cc.stdout, r_bs8_cc.stderr)
    r_sa_cc = run_still(td, "sort4_arr.wky", sort4_arr, ["--verify-contracts", "--no-vc-cache"])
    assert r_sa_cc.returncode == 0, (r_sa_cc.stdout, r_sa_cc.stderr)
    r_sad_cc = run_still(td, "sort4_arr_dup.wky", sort4_arr_dup, ["--verify-contracts", "--no-vc-cache"])
    assert r_sad_cc.returncode != 0 and "[false_claim]" in r_sad_cc.stderr, (r_sad_cc.stdout, r_sad_cc.stderr)

    dyn_arr = """
@no_abort
@requires(idx < 4)
@ensures(post(a)[idx] == val)
pub fn i32 write_at(mut [4]i32 a, u64 idx, i32 val) {
    a[idx] = val;
    return 0;
}
"""
    dyn_oob = """
@no_abort
@requires(idx <= 4)
@ensures(post(a)[0] == old(a)[0])
pub fn i32 write_oob(mut [4]i32 a, u64 idx, i32 val) {
    a[idx] = val;
    return 0;
}
"""
    r_da = run_still(td, "write_at.wky", dyn_arr, ["--verify-contracts", "--no-vc-cache"])
    assert r_da.returncode == 0, (r_da.stdout, r_da.stderr)
    r_da_v = run_still(td, "write_at.wky", dyn_arr, ["--vir-check"])
    assert r_da_v.returncode == 0 and "vir: PASS" in r_da_v.stdout, (r_da_v.stdout, r_da_v.stderr)
    r_do = run_still(td, "write_oob.wky", dyn_oob, ["--verify-contracts", "--no-vc-cache"])
    assert r_do.returncode != 0 and "[missing_fact]" in r_do.stderr, (r_do.stdout, r_do.stderr)
    r_do_v = run_still(td, "write_oob.wky", dyn_oob, ["--vir-check"])
    assert r_do_v.returncode != 0 and "[false_claim]" in r_do_v.stderr, (r_do_v.stdout, r_do_v.stderr)

    # 3a2. Caller propagation of post(mut [4]i32) + QF_NIA certified nested_mul under --vir-math-int
    call_arr = sort4_arr + """
@no_abort
@ensures(post(arr)[0] <= post(arr)[1] && post(arr)[1] <= post(arr)[2] && post(arr)[2] <= post(arr)[3])
pub fn i32 sort4_wrapper(mut [4]i32 arr) {
    i32 r = sort4(mut arr);
    return r;
}
"""
    r_ca = run_still(td, "sort4_wrapper.wky", call_arr, ["--verify-contracts", "--no-vc-cache"])
    assert r_ca.returncode == 0, (r_ca.stdout, r_ca.stderr)

    nested_mul = """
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
"""
    r_nm = run_still(td, "nested_mul.wky", nested_mul, ["--vir-check", "--vir-math-int"])
    assert r_nm.returncode == 0 and "vir: PASS" in r_nm.stdout, (r_nm.stdout, r_nm.stderr)

    # 3a3. Default BV mode CPC proof optimizations: nested_mul (both default B2I and pure QF_BV+cuts),
    #      64-bit mul overflow bounds, signed i32/i64 centered-mod mul, _wky_ guard, and timeout honesty.
    r_nm_bv = run_still(td, "nested_mul.wky", nested_mul, ["--vir-check"])
    assert r_nm_bv.returncode == 0 and "vir: PASS" in r_nm_bv.stdout, (r_nm_bv.stdout, r_nm_bv.stderr)
    r_nm_sc = run_still(td, "nested_mul.wky", nested_mul, ["--verify-contracts", "--strict-cert", "--no-vc-cache"])
    assert r_nm_sc.returncode == 0, (r_nm_sc.stdout, r_nm_sc.stderr)
    # This pair deliberately turns off the integer accelerator. Give the
    # raw bit-vector proof time to print its full CPC certificate on CI.
    env_nob2i = dict(ENV, WKY_NO_BV_TO_INT="1", WKY_CPC_JOBS="2")
    env_nob2i.setdefault("WKY_CVC5_TLIMIT_MS", "60000")
    r_nm_raw = subprocess.run([str(STILL), "--vir-check", str(td / "nested_mul.wky")],
                              capture_output=True, text=True, env=env_nob2i)
    assert r_nm_raw.returncode == 0 and "vir: PASS" in r_nm_raw.stdout, (r_nm_raw.stdout, r_nm_raw.stderr)
    r_nm_raw_sc = subprocess.run([str(STILL), "--verify-contracts", "--strict-cert", "--no-vc-cache",
                                  str(td / "nested_mul.wky")],
                                 capture_output=True, text=True, env=env_nob2i)
    assert r_nm_raw_sc.returncode == 0, (r_nm_raw_sc.stdout, r_nm_raw_sc.stderr)

    for label, src, expect_ok, flags, extra in [
        ("mul_u64_ok", "@no_abort @requires(a <= 1000 && b <= 1000) @ensures(ret <= 1000000)\npub fn u64 f(u64 a, u64 b) { return a * b; }\n", True, ["--vir-check"], {}),
        ("mul_u64_sc", "@no_abort @requires(a <= 1000 && b <= 1000) @ensures(ret <= 1000000)\npub fn u64 f(u64 a, u64 b) { return a * b; }\n", True, ["--verify-contracts", "--strict-cert", "--no-vc-cache"], {}),
        ("mul_u64_bad_ens", "@no_abort @requires(a <= 1000 && b <= 1000) @ensures(ret < 1000000)\npub fn u64 f(u64 a, u64 b) { return a * b; }\n", False, ["--vir-check"], {}),
        ("mul_u64_bad_ovf", "@no_abort @requires(a <= 4294967296 && b <= 4294967296)\npub fn u64 f(u64 a, u64 b) { return a * b; }\n", False, ["--vir-check"], {}),
        ("smul_i32_ok", "@no_abort @requires(a >= -100 && a <= 100 && b >= -100 && b <= 100) @ensures(ret >= -10000 && ret <= 10000)\npub fn i32 f(i32 a, i32 b) { return a * b; }\n", True, ["--vir-check"], {}),
        ("smul_i64_ok", "@no_abort @requires(a >= -100 && a <= 100 && b >= -100 && b <= 100) @ensures(ret >= -10000 && ret <= 10000)\npub fn i64 f(i64 a, i64 b) { return a * b; }\n", True, ["--vir-check"], {}),
        ("smul_i32_ovf", "@no_abort @requires(a == -2147483647 - 1 && b == -1)\npub fn i32 f(i32 a, i32 b) { return a * b; }\n", False, ["--vir-check"], {}),
        ("smul_i64_ovf", "@no_abort @requires(a == 9223372036854775807 && b == 2)\npub fn i64 f(i64 a, i64 b) { return a * b; }\n", False, ["--vir-check"], {}),
        ("smul_antisym_ok", "@no_abort @requires(i <= n && !(i < n) && i >= 0 && m >= 0 && i <= 100 && m <= 100) @ensures(ret == n * m)\npub fn i32 f(i32 i, i32 n, i32 m) { return i * m; }\n", True, ["--verify-contracts", "--strict-cert", "--no-vc-cache"], {}),
        ("smul_antisym_bad", "@no_abort @requires(i <= n && i >= 0 && m >= 0 && i <= 100 && m <= 100) @ensures(ret == n * m)\npub fn i32 f(i32 i, i32 n, i32 m) { return i * m; }\n", False, ["--verify-contracts", "--strict-cert", "--no-vc-cache"], {}),
        ("wky_prefix_ok", "@no_abort @requires(_wky_s32 <= 10 && m <= 10) @ensures(ret <= 100)\npub fn u32 f(u32 _wky_s32, u32 m) { return _wky_s32 * m; }\n", True, ["--verify-contracts", "--strict-cert", "--no-vc-cache"], {}),
        ("wkyb2i_prefix_ok", "@no_abort @requires(_wkyb2i_s32 <= 10 && m <= 10) @ensures(ret <= 100)\npub fn u32 f(u32 _wkyb2i_s32, u32 m) { return _wkyb2i_s32 * m; }\n", True, ["--verify-contracts", "--strict-cert", "--no-vc-cache"], {}),
        ("mul_u64_ovf_nob2i_vir", "@no_abort @requires(a <= 1000 && b <= 1000)\npub fn u64 f(u64 a, u64 b) { return a * b; }\n", True, ["--vir-check"], {"WKY_NO_BV_TO_INT": "1"}),
        ("mul_u64_ovf_nob2i_sc", "@no_abort @requires(a <= 1000 && b <= 1000)\npub fn u64 f(u64 a, u64 b) { return a * b; }\n", True, ["--verify-contracts", "--strict-cert", "--no-vc-cache"], {"WKY_NO_BV_TO_INT": "1"}),
        ("mul_u64_ovf_nob2i_bad", "@no_abort @requires(a <= 4294967296 && b <= 4294967296)\npub fn u64 f(u64 a, u64 b) { return a * b; }\n", False, ["--vir-check"], {"WKY_NO_BV_TO_INT": "1"}),
        ("sdiv_small_nob2i_vir", "@no_abort @requires(a >= 0 && a <= 1000 && d >= 1 && d <= 1000) @ensures(ret >= 0 && ret <= a)\npub fn i32 f(i32 a, i32 d) { return a / d; }\n", True, ["--vir-check"], {"WKY_NO_BV_TO_INT": "1"}),
        ("sdiv_small_nob2i_sc", "@no_abort @requires(a >= 0 && a <= 1000 && d >= 1 && d <= 1000) @ensures(ret >= 0 && ret <= a)\npub fn i32 f(i32 a, i32 d) { return a / d; }\n", True, ["--verify-contracts", "--strict-cert", "--no-vc-cache"], {"WKY_NO_BV_TO_INT": "1"}),
        ("sdiv_small_nob2i_bad", "@no_abort @requires(a >= 0 && a <= 1000 && d >= 1 && d <= 1000) @ensures(ret < a)\npub fn i32 f(i32 a, i32 d) { return a / d; }\n", False, ["--vir-check"], {"WKY_NO_BV_TO_INT": "1"}),
        ("mask_and_mul_ok", "@no_abort @requires(m <= 100) @ensures(ret <= 1500)\npub fn u64 f(u64 x, u64 m) { return (x & 15) * m; }\n", True, ["--vir-check"], {}),
        ("shl_mul_ok", "@no_abort @requires(a <= 100 && b <= 100) @ensures(ret <= 40000)\npub fn u64 f(u64 a, u64 b) { return (a << 2) * b; }\n", True, ["--vir-check"], {}),
        ("lshr_mul_ok", "@no_abort @requires(a <= 1000 && b <= 100) @ensures(ret <= 25000)\npub fn u64 f(u64 a, u64 b) { return (a >> 2) * b; }\n", True, ["--vir-check"], {}),
        ("ashr_i32_ok", "@no_abort @requires(a == -7) @ensures(ret == -2)\npub fn i32 f(i32 a) { return a >> 2; }\n", True, ["--vir-check"], {}),
        ("bvnot_u32_ok", "@no_abort @requires(a == 0) @ensures(ret == 4294967295)\npub fn u32 f(u32 a) { return ~a; }\n", True, ["--vir-check"], {}),
        ("sdiv_srem_i64_ok", "@no_abort @requires(d > 0 && a >= -1000 && a <= 1000 && d <= 1000) @ensures(ret == a)\npub fn i64 f(i64 a, i64 d) { return (a / d) * d + (a % d); }\n", True, ["--vir-check"], {}),
        ("sdiv_srem_i64_bad", "@no_abort @requires(d > 0 && a >= -1000 && a <= 1000 && d <= 1000) @ensures(ret == a + 1)\npub fn i64 f(i64 a, i64 d) { return (a / d) * d + (a % d); }\n", False, ["--vir-check"], {}),
        ("sdiv_i32_bound", "@no_abort @requires(a >= 0 && d > 0) @ensures(ret >= 0 && ret <= a)\npub fn i32 f(i32 a, i32 d) { return a / d; }\n", True, ["--vir-check"], {}),
        ("sdiv_i64_bound", "@no_abort @requires(a >= 0 && d > 0) @ensures(ret >= 0 && ret <= a)\npub fn i64 f(i64 a, i64 d) { return a / d; }\n", True, ["--vir-check"], {}),
        ("sdiv_neg7_3", "@no_abort @requires(a == -7 && d == 3) @ensures(ret == -2)\npub fn i64 f(i64 a, i64 d) { return a / d; }\n", True, ["--vir-check"], {}),
        ("srem_neg7_3", "@no_abort @requires(a == -7 && d == 3) @ensures(ret == -1)\npub fn i64 f(i64 a, i64 d) { return a % d; }\n", True, ["--vir-check"], {}),
        ("sdiv_min_neg1", "@no_abort @requires(a == -2147483647 - 1 && d == -1)\npub fn i32 f(i32 a, i32 d) { return a / d; }\n", False, ["--vir-check"], {}),
        ("sdiv_zero", "@no_abort @requires(a == 5 && d == 0)\npub fn i32 f(i32 a, i32 d) { return a / d; }\n", False, ["--vir-check"], {}),
        ("sdiv_hard_timeout", "@no_abort @requires(a >= 0 && d > 0) @ensures(ret >= 0 && ret <= a)\npub fn i32 f(i32 a, i32 d) { return a / d; }\n", False, ["--vir-check"], {"WKY_NO_BV_TO_INT": "1", "WKY_CVC5_TLIMIT_MS": "1000"}),
        ("foil_i64_ok", "@no_abort @requires(a > -100 && a < 100 && b > -100 && b < 100 && c > -100 && c < 100 && d > -100 && d < 100) @ensures(ret == a*c + a*d + b*c + b*d)\npub fn i64 f(i64 a, i64 b, i64 c, i64 d) { return (a + b) * (c + d); }\n", True, ["--vir-check"], {}),
        ("smul_div_cancel", "@no_abort @requires(b > 0 && a >= -1000 && a <= 1000 && b <= 1000) @ensures(ret == a)\npub fn i64 f(i64 a, i64 b) { return (a * b) / b; }\n", True, ["--vir-check"], {}),
        ("var_pow2_mask", "@no_abort @requires(cap > 0 && (cap & (cap - 1)) == 0) @ensures(ret < cap)\npub fn u64 f(u64 x, u64 cap) { return x & (cap - 1); }\n", True, ["--vir-check"], {}),
        ("timeout_10ms", "@no_abort @requires(a <= 1000 && b <= 1000) @ensures(ret <= 1000000)\npub fn u64 f(u64 a, u64 b) { return a * b; }\n", False, ["--vir-check"], {"WKY_CVC5_TLIMIT_MS": "10"}),
    ]:
        qp = td / f"{label}.wky"
        qp.write_text(src)
        rr = subprocess.run([str(STILL)] + flags + [str(qp)], capture_output=True, text=True, env=dict(ENV, **extra))
        assert (rr.returncode == 0) == expect_ok, (label, expect_ok, rr.returncode, rr.stdout, rr.stderr)

    # 3b. Scalar 4-element sorting network with exact 24-way bijection permutation
    perm24 = " || ".join(
        "(" + " && ".join(f"post(o{i}) == a{p[i]}" for i in range(4)) + ")"
        for p in itertools.permutations(range(4))
    )
    sort4 = f"""
@total
@no_abort
pub fn i32 sort4_perm(i32 a0, i32 a1, i32 a2, i32 a3, mut i32 o0, mut i32 o1, mut i32 o2, mut i32 o3)
    ensures post(o0) <= post(o1) && post(o1) <= post(o2) && post(o2) <= post(o3)
    ensures ({perm24})
{{
    i32 x0 = a0; i32 x1 = a1; i32 x2 = a2; i32 x3 = a3;
    if (x0 > x1) {{ i32 t = x0; x0 = x1; x1 = t; }}
    if (x2 > x3) {{ i32 t = x2; x2 = x3; x3 = t; }}
    if (x0 > x2) {{ i32 t = x0; x0 = x2; x2 = t; }}
    if (x1 > x3) {{ i32 t = x1; x1 = x3; x3 = t; }}
    if (x1 > x2) {{ i32 t = x1; x1 = x2; x2 = t; }}
    o0 = x0; o1 = x1; o2 = x2; o3 = x3;
    return 0;
}}
"""
    r_s4 = run_still(td, "sort4_perm.wky", sort4, ["--vir-check"])
    assert r_s4.returncode == 0 and "vir: PASS" in r_s4.stdout, (r_s4.stdout, r_s4.stderr)

    # Duplicate-overwrite sort cheat must be refuted by exact permutation contract!
    sort4_dup = f"""
@total
@no_abort
pub fn i32 sort4_dup(i32 a0, i32 a1, i32 a2, i32 a3, mut i32 o0, mut i32 o1, mut i32 o2, mut i32 o3)
    ensures post(o0) <= post(o1) && post(o1) <= post(o2) && post(o2) <= post(o3)
    ensures ({perm24})
{{
    o0 = a0; o1 = a0; o2 = a0; o3 = a0;
    return 0;
}}
"""
    r_sd = run_still(td, "sort4_dup.wky", sort4_dup, ["--vir-check"])
    assert r_sd.returncode != 0 and "[false_claim]" in r_sd.stderr, (r_sd.stdout, r_sd.stderr)

    print("  [ok] math_int (QF_LIA), bsearch4/bsearch8 (QF_BV scalarized), in-place sort4_arr + sort4_perm (exact 24-way bijection)")


def test_spec_fn_calls_in_contracts(td: Path):
    # 1. Branching pure spec fn callable from @ensures in both Z3 and Vir CPC+Ethos
    clamp = """
spec fn i32 clamp_pos(i32 x) {
    if (x < 0) { return 0; }
    return x;
}
@no_abort
@ensures(ret == clamp_pos(x))
pub fn i32 run_clamp(i32 x) {
    if (x < 0) { return 0; }
    return x;
}
"""
    assert run_still(td, "spec_clamp.wky", clamp, ["--verify-contracts", "--no-vc-cache"]).returncode == 0
    rv = run_still(td, "spec_clamp.wky", clamp, ["--vir-check"])
    assert rv.returncode == 0 and "vir: PASS" in rv.stdout, (rv.stdout, rv.stderr)

    clamp_wrong = """
spec fn i32 clamp_pos(i32 x) {
    if (x < 0) { return 0; }
    return x;
}
@no_abort
@ensures(ret == clamp_pos(x))
pub fn i32 bad_clamp(i32 x) { return x; }
"""
    rb = run_still(td, "spec_clamp_bad.wky", clamp_wrong, ["--verify-contracts", "--no-vc-cache"])
    assert rb.returncode != 0 and "[false_claim]" in rb.stderr, (rb.stdout, rb.stderr)

    # 2. Definedness checks propagate inside spec fn branches (guarded passes, unguarded fails)
    sdiv_ok = """
spec fn i32 safe_div_spec(i32 a, i32 b) {
    if (b != 0 && !(a == -2147483648 && b == -1)) { return a / b; }
    return 0;
}
@no_abort
@ensures(ret == safe_div_spec(a, b))
pub fn i32 safe_div(i32 a, i32 b) {
    if (b != 0 && !(a == -2147483648 && b == -1)) { return a / b; }
    return 0;
}
"""
    assert run_still(td, "spec_sdiv_ok.wky", sdiv_ok, ["--verify-contracts", "--no-vc-cache"]).returncode == 0
    sdiv_bad = """
spec fn i32 bad_div_spec(i32 a, i32 b) { return a / b; }
@no_abort
@ensures(ret == bad_div_spec(a, b))
pub fn i32 bad_div(i32 a, i32 b) {
    if (b == 0) { return 0; }
    if (a == -2147483648 && b == -1) { return 0; }
    return a / b;
}
"""
    rd = run_still(td, "spec_sdiv_bad.wky", sdiv_bad, ["--verify-contracts", "--no-vc-cache"])
    assert rd.returncode != 0 and ("overflow" in rd.stderr or "may be zero" in rd.stderr), (rd.stdout, rd.stderr)

    # 3. Aggregate spec fn predicate `is_sorted4(post(a))` in both Z3 and Vir
    s4_spec = """
spec fn bool is_sorted4([4]i32 a) {
    return a[0] <= a[1] && a[1] <= a[2] && a[2] <= a[3];
}
@total
@no_abort
@ensures(is_sorted4(post(a)))
pub fn i32 sort4(mut [4]i32 a) {
    if (a[0] > a[1]) { i32 t = a[0]; a[0] = a[1]; a[1] = t; }
    if (a[2] > a[3]) { i32 t = a[2]; a[2] = a[3]; a[3] = t; }
    if (a[0] > a[2]) { i32 t = a[0]; a[0] = a[2]; a[2] = t; }
    if (a[1] > a[3]) { i32 t = a[1]; a[1] = a[3]; a[3] = t; }
    if (a[1] > a[2]) { i32 t = a[1]; a[1] = a[2]; a[2] = t; }
    return 0;
}
"""
    assert run_still(td, "spec_s4.wky", s4_spec, ["--verify-contracts", "--no-vc-cache"]).returncode == 0
    rs4v = run_still(td, "spec_s4.wky", s4_spec, ["--vir-check"])
    assert rs4v.returncode == 0 and "vir: PASS" in rs4v.stdout, (rs4v.stdout, rs4v.stderr)

    # 4. Nested spec fn + transitive VC cache invalidation + @fuel recursion + non-spec bans
    nested_v1 = """
spec fn u32 dbl(u32 x) { return x + x; }
spec fn u32 quad(u32 x) { return dbl(dbl(x)); }
@no_abort
@requires(x < 100)
@ensures(ret == quad(x))
pub fn u32 f(u32 x) { return x * 4; }
"""
    cache_dir = td / "vc_cache"
    nested_v2 = nested_v1.replace("return x + x;", "return x + x + 1;")
    assert run_still(td, "spec_nested.wky", nested_v1, ["--verify-contracts", f"--vc-cache-dir={cache_dir}"]).returncode == 0
    rn2 = run_still(td, "spec_nested.wky", nested_v2, ["--verify-contracts", f"--vc-cache-dir={cache_dir}"])
    assert rn2.returncode != 0 and "[false_claim]" in rn2.stderr, (rn2.stdout, rn2.stderr)

    fuel_ok = """
@fuel(5)
spec fn u32 fact(u32 n) decreases n {
    if (n <= 1) { return 1; }
    return n * fact(n - 1);
}
@no_abort
@ensures(ret == fact(4))
pub fn u32 f4() { return 24; }
"""
    assert run_still(td, "spec_fuel_ok.wky", fuel_ok, ["--verify-contracts", "--no-vc-cache"]).returncode == 0
    fuel_bad = """
@fuel(2)
spec fn u32 fact(u32 n) decreases n {
    if (n <= 1) { return 1; }
    return n * fact(n - 1);
}
@no_abort
@ensures(ret == fact(n))
pub fn u32 fn_sym(u32 n) { return 1; }
"""
    rfb = run_still(td, "spec_fuel_bad.wky", fuel_bad, ["--verify-contracts", "--no-vc-cache"])
    assert rfb.returncode != 0 and "fuel" in rfb.stderr, (rfb.stdout, rfb.stderr)

    non_spec = """
pub fn i32 helper(i32 x) { return x; }
@no_abort
@ensures(ret == helper(x))
pub fn i32 caller(i32 x) { return x; }
"""
    rns = run_still(td, "spec_non_spec.wky", non_spec, ["--verify-contracts", "--no-vc-cache"])
    assert rns.returncode != 0 and "forbidden" in rns.stderr, (rns.stdout, rns.stderr)

    proof_ban = """
proof fn bool lem(i32 x) { return x == x; }
@no_abort
@ensures(lem(x))
pub fn i32 caller(i32 x) { return x; }
"""
    rpb = run_still(td, "spec_proof_ban.wky", proof_ban, ["--verify-contracts", "--no-vc-cache"])
    assert rpb.returncode != 0 and "forbidden" in rpb.stderr, (rpb.stdout, rpb.stderr)

    print("  [ok] spec fn calls in contracts (DX_ITE, definedness, aggregates, nested cache invalidation, @fuel, bans)")


def main():
    print("Running Phase 2 foundations & exit examples suite...")
    with tempfile.TemporaryDirectory(prefix="wky-p2f-") as d:
        td = Path(d)
        test_spec_and_proof_fns(td)
        test_outcome_call_sites_and_lean_export(td)
        test_math_int_and_phase2_exit_examples(td)
        test_spec_fn_calls_in_contracts(td)
    print("Phase 2 foundations & exit examples tests PASSED!")


if __name__ == "__main__":
    main()
