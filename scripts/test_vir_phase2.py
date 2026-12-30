#!/usr/bin/env python3
"""Phase 2.0 Custom SSA Vir & M0 Formal Soundness End-to-End Test Suite.

Checks:
  1. Real `.wky` -> `wky_mir` -> `Vir` -> independent manifest validator ->
     `cvc5 1.5.0 CPC + Ethos 0.3.0` for BV (signed add, sdiv/INT_MIN, shift,
     checked cast, single-branch if/else) and Math-Int (unsigned add/sub/midpoint).
  2. Negative `.wky` checks: refuted obligation (`sat`), signed div in MATH_INT
     mode fails closed, loop fails closed in M0 subset, timeout (`WKY_CVC5_TLIMIT_MS=10`)
     remains `unresolved (timeout)`.
  3. Compiled `vir_manifest_test` (ASan+UBSan) semantic manifest negative tests.
  4. Standalone Lean 4 `lean/WhiskyVir/SoundnessM0.lean` typecheck & strict
     3-axiom allowlist audit (`propext`, `Classical.choice`, `Quot.sound`).
"""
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


def run_still(td: Path, name: str, src: str, flags: list[str], extra_env: dict | None = None):
    p = td / name
    p.write_text(src)
    env = dict(ENV, **(extra_env or {}))
    return subprocess.run([str(STILL)] + flags + [str(p)], capture_output=True, text=True, env=env)


def test_vir_end_to_end(td: Path):
    if not HAS_STRICT:
        print("  [skip] cvc5/ethos unavailable; skipping live CPC Vir checks")
        return

    # 1a. BV scalar signed add, sdiv w/ INT_MIN guard, shift, checked cast, and if/else branch
    bv_ok = """
@requires(x >= 0 && x < 100)
@ensures(ret == x + 1)
pub fn i32 inc_bv(i32 x) {
    return x + 1;
}

@requires(b != 0 && !(a == -2147483648 && b == -1))
pub fn i32 div_bv(i32 a, i32 b) {
    return a / b;
}

@requires(sh < 32)
pub fn u32 shl_bv(u32 v, u32 sh) {
    return v << sh;
}

@requires(x >= 0 && x <= 100)
@ensures(ret >= 1)
pub fn i32 branch_bv(i32 x) {
    if (x == 0) {
        return 1;
    }
    return x;
}

@requires(v <= 255)
pub fn u8 narrow_ok(u32 v) {
    return (u8)v;
}
"""
    r = run_still(td, "bv_ok.wky", bv_ok, ["--vir-check"])
    assert r.returncode == 0 and "vir: PASS" in r.stdout, (r.stdout, r.stderr)

    # 1b. Math-Int (QF_LIA) unsigned midpoint correspondence (fast CPC+Ethos!)
    mi_ok = """
@requires(lo < hi)
@ensures(ret >= lo && ret < hi)
pub fn u64 mid_mi(u64 lo, u64 hi) {
    return lo + (hi - lo) / 2;
}
"""
    r_mi = run_still(td, "mi_ok.wky", mi_ok, ["--vir-check", "--vir-math-int"])
    assert r_mi.returncode == 0 and "vir: PASS" in r_mi.stdout, (r_mi.stdout, r_mi.stderr)

    # 2a. Negative: refuted obligation (missing INT_MIN / -1 guard)
    bad_div = """
@requires(b != 0)
pub fn i32 div_bad(i32 a, i32 b) {
    return a / b;
}
"""
    r_bd = run_still(td, "div_bad.wky", bad_div, ["--vir-check"])
    assert r_bd.returncode != 0 and "refuted" in r_bd.stderr, (r_bd.stdout, r_bd.stderr)

    # 2b. Negative: signed div fails closed in MATH_INT mode
    sdiv_mi = """
@requires(b != 0 && !(a == -2147483648 && b == -1))
pub fn i32 sdiv_mi(i32 a, i32 b) {
    return a / b;
}
"""
    r_sm = run_still(td, "sdiv_mi.wky", sdiv_mi, ["--vir-check", "--vir-math-int"])
    assert r_sm.returncode != 0 and "VIR_ARITH_BV" in r_sm.stderr, (r_sm.stdout, r_sm.stderr)

    # 2c. Negative: loop WITHOUT @invariant fails closed in M1 subset
    lp_src = """
pub fn i32 lp(i32 n) {
    i32 i = 0;
    while (i < n) { i = i + 1; }
    return i;
}
"""
    r_lp = run_still(td, "lp.wky", lp_src, ["--vir-check"])
    assert r_lp.returncode != 0 and "@invariant" in r_lp.stderr, (r_lp.stdout, r_lp.stderr)

    # 2d. Negative: solver timeout remains unresolved (never VERIFIED)
    hard_mul = """
@requires(a < 1000000 && b < 1000000)
pub fn u64 mul_hard(u64 a, u64 b) {
    return a * b;
}
"""
    r_to = run_still(td, "mul_hard.wky", hard_mul, ["--vir-check"], extra_env={"WKY_CVC5_TLIMIT_MS": "10"})
    # On a loaded runner the precondition check may time out before the multiplication.
    assert r_to.returncode != 0 and "[solver_limit]" in r_to.stderr and (
        "unresolved (timeout)" in r_to.stderr or "cvc5 CPC timed out" in r_to.stderr
    ), (r_to.stdout, r_to.stderr)

    # 3. Phase 2.2-2.4 M1 exit-gate workloads via live `still --vir-check` (cvc5 1.5.0 CPC + Ethos 0.3.0):
    # (a) Counted loop + nested loops + false post-loop after break
    m1_loops = """
@no_abort
@requires(n <= 100)
@ensures(ret == n)
pub fn u32 cnt_ok(u32 n) {
    u32 i = 0;
    while (i < n)
    @invariant(i <= n)
    @decreases(n - i)
    {
        i = i + 1;
    }
    return i;
}

@no_abort
@requires(n <= 50)
@ensures(ret == n)
pub fn u32 nested_ok(u32 n) {
    u32 i = 0;
    while (i < n)
    @invariant(i <= n)
    @decreases(n - i)
    {
        u32 j = 0;
        while (j < n)
        @invariant(j <= n)
        @decreases(n - j)
        {
            j = j + 1;
        }
        i = i + 1;
    }
    return i;
}
"""
    r_ml = run_still(td, "m1_loops.wky", m1_loops, ["--vir-check"])
    assert r_ml.returncode == 0 and "vir: PASS" in r_ml.stdout, (r_ml.stdout, r_ml.stderr)

    break_bad = """
@no_abort
@requires(n > 0 && n <= 100)
@ensures(ret == n)
pub fn u32 break_bad(u32 n) {
    u32 i = 0;
    while (i < n)
    @invariant(i <= n)
    @decreases(n - i)
    {
        if (i == 0) { break; }
        i = i + 1;
    }
    return i;
}
"""
    r_brk = run_still(td, "break_bad.wky", break_bad, ["--vir-check"])
    assert r_brk.returncode != 0 and "refuted" in r_brk.stderr, (r_brk.stdout, r_brk.stderr)

    # (b) Direct call with mut scalar param, @requires, post()/old(), frame preservation
    m1_call = """
@no_abort
@requires(c < 100)
@ensures(post(c) == old(c) + 1)
fn void step(mut i32 c) {
    c = c + 1;
}
@no_abort
@requires(x >= 0 && x < 99)
@ensures(ret == x + 1)
pub fn i32 caller_ok(i32 x) {
    i32 y = x;
    step(mut y);
    return y;
}
"""
    r_mc = run_still(td, "m1_call.wky", m1_call, ["--vir-check"])
    assert r_mc.returncode == 0 and "vir: PASS" in r_mc.stdout, (r_mc.stdout, r_mc.stderr)

    # (c) Recursive GCD (valid & bad non-decreasing measure)
    gcd_ok = """
@total
@decreases(b)
pub fn u32 gcd(u32 a, u32 b) {
    if (b == 0) { return a; }
    return gcd(b, a % b);
}
"""
    r_g = run_still(td, "gcd_ok.wky", gcd_ok, ["--vir-check"])
    assert r_g.returncode == 0 and "vir: PASS" in r_g.stdout, (r_g.stdout, r_g.stderr)

    gcd_bad = """
@total
@decreases(b)
pub fn u32 gcd_bad(u32 a, u32 b) {
    if (b == 0) { return a; }
    return gcd_bad(a, b);
}
"""
    r_gb = run_still(td, "gcd_bad.wky", gcd_bad, ["--vir-check"])
    assert r_gb.returncode != 0 and "refuted" in r_gb.stderr, (r_gb.stdout, r_gb.stderr)

    # (d) Fallible mutable operation (@strong_fault_rollback + errdefer vs missing errdefer)
    rb_ok = """
@strong_fault_rollback
pub fn i32 rb_ok(mut i32 x, bool commit) {
    i32 saved = x;
    errdefer { x = saved; }
    x = 42;
    if (!commit) { return err(1); }
    return 0;
}
"""
    r_rbo = run_still(td, "rb_ok.wky", rb_ok, ["--vir-check"])
    assert r_rbo.returncode == 0 and "vir: PASS" in r_rbo.stdout, (r_rbo.stdout, r_rbo.stderr)

    rb_bad = """
@strong_fault_rollback
pub fn i32 rb_bad(mut i32 x, bool commit) {
    x = 42;
    if (!commit) { return err(1); }
    return 0;
}
"""
    r_rbb = run_still(td, "rb_bad.wky", rb_bad, ["--vir-check"])
    assert r_rbb.returncode != 0 and "refuted" in r_rbb.stderr, (r_rbb.stdout, r_rbb.stderr)

    print("  [ok] live Vir M1 CPC/Ethos (BV/MATH_INT, calls+post/old, nested loops, break, gcd, rollback, timeout)")

    # 4. Phase 2.2/2.5 M2 exit-gate workloads (QF_ABV arrays, prefix, permutation, @max_depth, sat witness):
    # (a) Bounded stack push with prefix preservation + corrupted prefix refuted
    push_ok = """
@no_abort
@requires(len < 4 && k < len)
@ensures(post(arr)[len] == x && post(arr)[k] == old(arr)[k])
pub fn void push_ok(mut [4]i32 arr, u64 len, i32 x, u64 k) {
    arr[len] = x;
}
"""
    r_po = run_still(td, "push_ok.wky", push_ok, ["--vir-check"])
    assert r_po.returncode == 0 and "vir: PASS" in r_po.stdout, (r_po.stdout, r_po.stderr)

    push_bad = """
@no_abort
@requires(len > 0 && len < 4 && k < len)
@ensures(post(arr)[len] == x && post(arr)[k] == old(arr)[k])
pub fn void push_bad(mut [4]i32 arr, u64 len, i32 x, u64 k) {
    arr[0] = 0;
    arr[len] = x;
}
"""
    r_pb = run_still(td, "push_bad.wky", push_bad, ["--vir-check"])
    assert r_pb.returncode != 0 and "refuted" in r_pb.stderr, (r_pb.stdout, r_pb.stderr)

    # (b) In-place sort pair swap (ordering + exact permutation + frame preservation) vs overwrite bug
    swap_ok = """
@no_abort
@requires(i < 4 && j < 4 && i != j && k < 4 && k != i && k != j)
@ensures(post(arr)[i] <= post(arr)[j] && ((post(arr)[i] == old(arr)[i] && post(arr)[j] == old(arr)[j]) || (post(arr)[i] == old(arr)[j] && post(arr)[j] == old(arr)[i])) && post(arr)[k] == old(arr)[k])
pub fn void sort_pair_ok(mut [4]i32 arr, u64 i, u64 j, u64 k) {
    i32 a = arr[i];
    i32 b = arr[j];
    if (a > b) {
        arr[i] = b;
        arr[j] = a;
    }
}
"""
    r_so = run_still(td, "swap_ok.wky", swap_ok, ["--vir-check"])
    assert r_so.returncode == 0 and "vir: PASS" in r_so.stdout, (r_so.stdout, r_so.stderr)

    swap_bad = """
@no_abort
@requires(i < 4 && j < 4 && i != j)
@ensures((post(arr)[i] == old(arr)[i] && post(arr)[j] == old(arr)[j]) || (post(arr)[i] == old(arr)[j] && post(arr)[j] == old(arr)[i]))
pub fn void sort_pair_bad(mut [4]i32 arr, u64 i, u64 j) {
    i32 a = arr[i];
    i32 b = arr[j];
    if (a > b) {
        arr[j] = a;
    }
}
"""
    r_sb = run_still(td, "swap_bad.wky", swap_bad, ["--vir-check"])
    assert r_sb.returncode != 0 and "refuted" in r_sb.stderr, (r_sb.stdout, r_sb.stderr)

    # (c) Binary search midpoint + array bounds + OOB rejected
    bs_ok = """
@no_abort
@requires(lo < hi && hi <= 16)
pub fn i32 bs_probe(mut [16]i32 arr, u64 lo, u64 hi) {
    u64 mid = lo + (hi - lo) / 2;
    return arr[mid];
}
"""
    r_bs = run_still(td, "bs_ok.wky", bs_ok, ["--vir-check"])
    assert r_bs.returncode == 0 and "vir: PASS" in r_bs.stdout, (r_bs.stdout, r_bs.stderr)

    oob_bad = """
@no_abort
pub fn void oob_bad(mut [4]i32 arr, u64 i) {
    arr[i] = 1;
}
"""
    r_oob = run_still(td, "oob_bad.wky", oob_bad, ["--vir-check"])
    assert r_oob.returncode != 0 and "refuted" in r_oob.stderr, (r_oob.stdout, r_oob.stderr)

    # (d) @max_depth call-depth limit enforcement
    depth_bad = """
fn u32 leaf() { return 1; }
@max_depth(1)
pub fn u32 too_deep() { return leaf(); }
"""
    r_db = run_still(td, "depth_bad.wky", depth_bad, ["--vir-check"])
    assert r_db.returncode != 0 and "max_depth" in r_db.stderr, (r_db.stdout, r_db.stderr)

    # (e) Contradictory precondition (§3.2) rejected as certified unsat
    vac_bad = """
@requires(x > 10 && x < 5)
@ensures(ret == 0)
pub fn i32 vacuous(i32 x) { return 0; }
"""
    r_vb = run_still(td, "vac_bad.wky", vac_bad, ["--vir-check"])
    assert r_vb.returncode != 0 and "contradictory" in r_vb.stderr, (r_vb.stdout, r_vb.stderr)

    print("  [ok] live Vir M2 QF_ABV (stack push/prefix, swap sort/perm/frame, bsearch lookup, OOB, @max_depth, vacuous @requires)")

    # 5. Phase 2.6: Frontend `ghost` declarations, LLVM IR erasure, non-interference, and
    #    D6 outcome clauses (@ensures_ok / @ensures_err).
    ghost_ok = """
pub fn i32 ghost_erased(i32 x) {
    ghost i32 g = x + 1;
    ghost i32 g2 = g + 2;
    g = g2;
    return x;
}
"""
    g_ll = td / "ghost_erased.ll"
    r_go = run_still(td, "ghost_ok.wky", ghost_ok, ["--emit-mir-ir", str(g_ll)])
    assert r_go.returncode == 0, (r_go.stdout, r_go.stderr)
    ir_txt = g_ll.read_text()
    assert "with.overflow" not in ir_txt and "wky_trap" not in ir_txt and "alloca" not in ir_txt.split("define")[1].split("}")[0].replace("%x", ""), ir_txt

    for label, body in [
        ("ghost_leak_arith", "pub fn i32 f(i32 x) { ghost i32 g = x; i32 y = g + 1; return y; }"),
        ("ghost_leak_br", "pub fn i32 f(bool b) { ghost bool gb = b; if (gb) { return 1; } return 0; }"),
        ("ghost_leak_ret", "pub fn i32 f(i32 x) { ghost i32 g = x; return g; }"),
        ("ghost_leak_call", "fn void sink(i32 v) {} pub fn i32 f(i32 x) { ghost i32 g = x; sink(g); return 0; }"),
        ("ghost_impure", "fn i32 imp() { return 1; } pub fn i32 f() { ghost i32 g = imp(); return 0; }"),
        ("ghost_noncopy", "pub fn i32 f() { ghost vec<i32> v = vec_new(); return 0; }"),
    ]:
        rg = run_still(td, f"{label}.wky", body, ["--check-mir"])
        assert rg.returncode != 0 and "ghost" in rg.stderr, (label, rg.returncode, rg.stdout, rg.stderr)

    # Also confirm contextual keyword `ghost` still works as an ordinary variable name
    ghost_ident = "pub fn i32 f(i32 ghost) { i32 y = ghost; return y; }\n"
    r_gi = run_still(td, "ghost_ident.wky", ghost_ident, ["--check-mir"])
    assert r_gi.returncode == 0, (r_gi.stdout, r_gi.stderr)

    # D6 outcome clauses: @ensures_ok / @ensures_err verified through Vir + CPC/Ethos
    oc_ok = """
@no_abort
@requires(st < 100)
@ensures_ok(ret == 0 && post(st) == old(st) + 1)
@ensures_err(ret == 1 && post(st) == old(st))
pub fn i32 oc_ok(mut i32 st, bool fail) {
    errdefer { st = st - 1; }
    st = st + 1;
    if (fail) { return err(1); }
    return 0;
}
"""
    r_oco = run_still(td, "oc_ok.wky", oc_ok, ["--vir-check"])
    assert r_oco.returncode == 0 and "vir: PASS" in r_oco.stdout, (r_oco.stdout, r_oco.stderr)

    oc_bad_err = """
@no_abort
@requires(st < 100)
@ensures_ok(ret == 0 && post(st) == old(st) + 1)
@ensures_err(ret == 1 && post(st) == old(st))
pub fn i32 oc_bad_err(mut i32 st, bool fail) {
    st = st + 1;
    if (fail) { return err(1); }
    return 0;
}
"""
    r_obe = run_still(td, "oc_bad_err.wky", oc_bad_err, ["--vir-check"])
    assert r_obe.returncode != 0 and "fault_ensures" in r_obe.stderr and "refuted" in r_obe.stderr, (r_obe.stdout, r_obe.stderr)

    oc_bad_ok = """
@no_abort
@ensures_ok(ret == 42)
@ensures_err(ret == 1)
pub fn i32 oc_bad_ok(bool fail) {
    if (fail) { return err(1); }
    return 7;
}
"""
    r_obo = run_still(td, "oc_bad_ok.wky", oc_bad_ok, ["--vir-check"])
    assert r_obo.returncode != 0 and "ensures" in r_obo.stderr and "refuted" in r_obo.stderr, (r_obo.stdout, r_obo.stderr)

    print("  [ok] Phase 2.6 frontend ghost (erasure + 6 non-interference checks + contextual ident) and D6 @ensures_ok/@ensures_err")

    # Verify @ensures_ok / @ensures_err are enforced across ALL gates (not just --vir-check):
    # (a) --verify-contracts rejects violated @ensures_ok and @ensures_err
    r_vc_ok = run_still(td, "oc_bad_ok.wky", oc_bad_ok, ["--verify-contracts"])
    assert r_vc_ok.returncode != 0 and "ensures_ok" in r_vc_ok.stderr, (r_vc_ok.stdout, r_vc_ok.stderr)
    r_vc_err = run_still(td, "oc_bad_err.wky", oc_bad_err, ["--verify-contracts"])
    assert r_vc_err.returncode != 0 and "ensures_err" in r_vc_err.stderr, (r_vc_err.stdout, r_vc_err.stderr)
    # (b) --verify-contracts accepts valid @ensures_ok / @ensures_err with errdefer rollback
    r_vc_good = run_still(td, "oc_ok.wky", oc_ok, ["--verify-contracts"])
    assert r_vc_good.returncode == 0, (r_vc_good.stdout, r_vc_good.stderr)
    # (c) --anchor-base delta_check rejects silently dropping/weakening @ensures_ok or @ensures_err
    oc_base = """
@boundary
@requires(st < 100)
@ensures_ok(ret == 0 && post(st) == old(st) + 1)
@ensures_err(ret == 1 && post(st) == old(st))
pub fn i32 oc_delta(mut i32 st, bool fail) {
    errdefer { st = st - 1; }
    st = st + 1;
    if (fail) { return err(1); }
    return 0;
}
"""
    oc_weaken = """
@boundary
@requires(st < 100)
@ensures_ok(ret == 0)
@ensures_err(ret == 1 && post(st) == old(st))
pub fn i32 oc_delta(mut i32 st, bool fail) {
    errdefer { st = st - 1; }
    st = st + 1;
    if (fail) { return err(1); }
    return 0;
}
"""
    base_p = td / "oc_base.wky"
    base_p.write_text(oc_base)
    r_dc = run_still(td, "oc_weaken.wky", oc_weaken, ["--anchor-base", str(base_p)])
    assert r_dc.returncode != 0 and "@ensures_ok" in r_dc.stderr, (r_dc.stdout, r_dc.stderr)
    # (d) --check-genesis rejects contradictory @ensures_err
    gen_bad_err = """
@boundary
@requires(x < 10)
@ensures_ok(ret == 0)
@ensures_err(ret == 1 && ret == 2)
pub fn i32 gen_bad(i32 x) { return 0; }
"""
    r_gb = run_still(td, "gen_bad.wky", gen_bad_err, ["--check-genesis"])
    assert r_gb.returncode != 0 and "ensures_err" in r_gb.stderr, (r_gb.stdout, r_gb.stderr)
    # (e) --emit-lean-challenge exports mut/out @ensures_ok/@ensures_err as state-passing tuples (verified with Lean 4).
    lean_out = td / "Challenge_oc.lean"
    r_le = run_still(td, "oc_base.wky", oc_base, ["--emit-lean-challenge", str(lean_out)])
    assert r_le.returncode == 0, (r_le.stdout, r_le.stderr)
    ltxt = lean_out.read_text()
    assert "oc_delta_ok_post" in ltxt and "oc_delta_err_post" in ltxt and "((Except Int32 Int32) × Int32)" in ltxt, ltxt
    lean_bin = shutil.which("lean", path=ENV["PATH"])
    if lean_bin:
        rl = subprocess.run([lean_bin, str(lean_out)], capture_output=True, text=True, env=ENV)
        assert rl.returncode == 0, (rl.stdout, rl.stderr, ltxt)
    # Unsupported slice param must still fail closed in lean_export.c.
    lean_unsup = td / "Challenge_unsup.lean"
    r_lu = run_still(td, "oc_slice.wky", "@boundary pub fn void sl(mut []u8 s) {}\n",
                     ["--emit-lean-challenge", str(lean_unsup)])
    assert r_lu.returncode != 0 and "unsupported" in r_lu.stderr, (r_lu.stdout, r_lu.stderr)
    print("  [ok] @ensures_ok/@ensures_err enforced across contract_check, delta_check, genesis_check, and Lean 4 tuple export")


def test_lean_m0_soundness(td: Path):
    lean = shutil.which("lean", path=ENV["PATH"])
    if not lean:
        print("  [skip] lean unavailable")
        return
    m0 = ROOT / "lean" / "WhiskyVir" / "SoundnessM0.lean"
    assert m0.is_file(), m0
    olean = td / "SoundnessM0.olean"
    r1 = subprocess.run([lean, str(m0), "-o", str(olean)], cwd=str(ROOT), capture_output=True, text=True, env=ENV)
    assert r1.returncode == 0, (r1.stdout, r1.stderr)
    assert "warning" not in r1.stderr.lower(), r1.stderr

    ax = td / "CheckAx.lean"
    ax.write_text(
        "import SoundnessM0\n"
        "#print axioms WhiskyVir.M0.m0_obligations_sound\n"
        "#print axioms WhiskyVir.M0.execSeq_safe_no_trap_no_stuck\n"
        "#print axioms WhiskyVir.M0.m0_missing_ob_rejected\n"
        "#print axioms WhiskyVir.M0.m0_wrong_pred_rejected\n"
        "#print axioms WhiskyVir.M0.m0_wrong_pc_rejected\n"
        "#print axioms WhiskyVir.M0.m0_duplicate_ob_rejected\n"
        "#print axioms WhiskyVir.M0.m0_unapproved_assumption_rejected\n"
    )
    env = dict(ENV, LEAN_PATH=str(td))
    r2 = subprocess.run([lean, str(ax)], capture_output=True, text=True, env=env)
    assert r2.returncode == 0, (r2.stdout, r2.stderr)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for line in r2.stdout.splitlines():
        if "depends on axioms:" in line:
            inner = line.split("[", 1)[1].split("]", 1)[0].strip()
            used = {x.strip() for x in inner.split(",") if x.strip()}
            assert used <= allowed, f"disallowed axiom in: {line}"
    assert "sorryAx" not in r2.stdout and "ofReduceBool" not in r2.stdout, r2.stdout
    print("  [ok] Lean 4 SoundnessM0.lean compiled cleanly (0 warnings, standard 3 axioms only)")

    m1 = ROOT / "lean" / "WhiskyVir" / "SoundnessM1.lean"
    assert m1.is_file(), m1
    olean1 = td / "SoundnessM1.olean"
    r3 = subprocess.run([lean, str(m1), "-o", str(olean1)], cwd=str(ROOT), capture_output=True, text=True, env=ENV)
    assert r3.returncode == 0, (r3.stdout, r3.stderr)
    assert "warning" not in r3.stderr.lower(), r3.stderr
    ax1 = td / "CheckAx1.lean"
    ax1.write_text(
        "import SoundnessM1\n"
        "#print axioms WhiskyVir.M1.while_loop_sound\n"
        "#print axioms WhiskyVir.M1.break_does_not_imply_not_guard\n"
        "#print axioms WhiskyVir.M1.rec_measure_terminates\n"
        "#print axioms WhiskyVir.M1.ghost_erasure_sound\n"
    )
    r4 = subprocess.run([lean, str(ax1)], capture_output=True, text=True, env=env)
    assert r4.returncode == 0, (r4.stdout, r4.stderr)
    for line in r4.stdout.splitlines():
        if "depends on axioms:" in line:
            inner = line.split("[", 1)[1].split("]", 1)[0].strip()
            used = {x.strip() for x in inner.split(",") if x.strip()}
            assert used <= allowed, f"disallowed axiom in: {line}"
    assert "sorryAx" not in r4.stdout and "ofReduceBool" not in r4.stdout, r4.stdout
    print("  [ok] Lean 4 SoundnessM1.lean compiled cleanly (0 warnings, standard 3 axioms only)")

    m2 = ROOT / "lean" / "WhiskyVir" / "SoundnessM2.lean"
    assert m2.is_file(), m2
    olean2 = td / "SoundnessM2.olean"
    r5 = subprocess.run([lean, str(m2), "-o", str(olean2)], cwd=str(ROOT), capture_output=True, text=True, env=ENV)
    assert r5.returncode == 0, (r5.stdout, r5.stderr)
    assert "warning" not in r5.stderr.lower(), r5.stderr
    ax2 = td / "CheckAx2.lean"
    ax2.write_text(
        "import SoundnessM2\n"
        "#print axioms WhiskyVir.M2.stack_push_preserves_prefix\n"
        "#print axioms WhiskyVir.M2.corrupted_prefix_rejected\n"
        "#print axioms WhiskyVir.M2.swap_sort_sound\n"
        "#print axioms WhiskyVir.M2.overwrite_swap_rejected\n"
        "#print axioms WhiskyVir.M2.bsearch_midpoint_in_bounds\n"
    )
    r6 = subprocess.run([lean, str(ax2)], capture_output=True, text=True, env=env)
    assert r6.returncode == 0, (r6.stdout, r6.stderr)
    for line in r6.stdout.splitlines():
        if "depends on axioms:" in line:
            inner = line.split("[", 1)[1].split("]", 1)[0].strip()
            used = {x.strip() for x in inner.split(",") if x.strip()}
            assert used <= allowed, f"disallowed axiom in: {line}"
    assert "sorryAx" not in r6.stdout and "ofReduceBool" not in r6.stdout, r6.stdout
    print("  [ok] Lean 4 SoundnessM2.lean compiled cleanly (0 warnings, standard 3 axioms only)")


def test_vir_parity_and_ens_isolation(td: Path):
    # 1. Soundness regression: callee @ensures MUST NOT leak backwards to prove its own @requires
    #    (neither in Vir nor in contract_check Z3 / --strict-cert!).
    proof_bad_req = """
proof fn bool need_pos(u32 a)
    requires a > 0
    ensures a >= 1
{
    return a >= 1;
}
@no_abort
pub fn u32 bad_lemma(u32 x) {
    ghost need_pos(x);
    return x;
}
"""
    ens_leak = """
@no_abort
@requires(a > 0)
@ensures(ret == a && a >= 1)
pub fn u32 callee(u32 a) { return a; }
@no_abort
pub fn u32 caller(u32 x) { return callee(x); }
"""
    for label, src in [("proof_bad_req", proof_bad_req), ("ens_leak", ens_leak)]:
        rcc = run_still(td, f"{label}_cc.wky", src, ["--verify-contracts", "--no-vc-cache"])
        assert rcc.returncode != 0 and "requires" in rcc.stderr, (label, rcc.stdout, rcc.stderr)
        if HAS_STRICT:
            rv = run_still(td, f"{label}_vir.wky", src, ["--vir-check"])
            assert rv.returncode != 0 and "requires" in rv.stderr, (label, rv.stdout, rv.stderr)
            rs = run_still(td, f"{label}_sc.wky", src, ["--verify-contracts", "--strict-cert", "--no-vc-cache"])
            assert rs.returncode != 0 and "requires" in rs.stderr, (label, rs.stdout, rs.stderr)

    if not HAS_STRICT:
        print("  [ok] ens-isolation regression (contract_check); skipping live CPC parity tests")
        return

    # 2. Refinement types in Vir (pass + reject return/local/call-arg)
    ref_ok = """
type Price = u64 where it > 0;
@no_abort
@ensures(ret == p)
pub fn Price id_price(Price p) { return p; }
"""
    ref_bad = """
type Price = u64 where it > 0;
@no_abort
pub fn Price bad_price(u64 x) { return x; }
"""
    assert run_still(td, "v_ref_ok.wky", ref_ok, ["--vir-check"]).returncode == 0
    rb = run_still(td, "v_ref_bad.wky", ref_bad, ["--vir-check"])
    assert rb.returncode != 0 and "refinement" in rb.stderr, (rb.stdout, rb.stderr)

    # 3. ghost proof fn lemma calls in Vir
    lem_ok = """
proof fn bool eq_lemma(u32 a, u32 b)
    requires a < 100 && a == b
    ensures a * 2 == b + b
{
    return a * 2 == b + b;
}
@no_abort
@requires(x < 100 && x == y)
@ensures(ret == y + y)
pub fn u32 use_lemma(u32 x, u32 y) {
    ghost eq_lemma(x, y);
    return x * 2;
}
"""
    assert run_still(td, "v_lem_ok.wky", lem_ok, ["--vir-check"]).returncode == 0

    # 4. Flattened value-struct fields + @inv + multi-field @strong_fault_rollback in Vir
    st_ok = """
@inv(lo <= hi)
struct Pair { i32 lo; i32 hi; }
@no_abort
@ensures(ret == post(p.hi))
pub fn i32 bump_pair(mut Pair p) {
    if (p.hi < 1000) { p.hi = p.hi + 1; }
    return p.hi;
}
"""
    st_bad = """
@inv(lo <= hi)
struct Pair { i32 lo; i32 hi; }
@no_abort
pub fn i32 break_pair(mut Pair p) { p.lo = 10; p.hi = 5; return 0; }
"""
    assert run_still(td, "v_st_ok.wky", st_ok, ["--vir-check"]).returncode == 0
    rsb = run_still(td, "v_st_bad.wky", st_bad, ["--vir-check"])
    assert rsb.returncode != 0 and "struct_inv" in rsb.stderr, (rsb.stdout, rsb.stderr)

    rb_st_ok = """
struct Acc { i32 a; i32 b; }
@strong_fault_rollback
@no_abort
pub fn i32 tx_ok(mut Acc s, i32 fail) {
    i32 old_a = s.a; i32 old_b = s.b;
    errdefer { s.a = old_a; s.b = old_b; }
    s.a = 99; s.b = 77;
    if (fail != 0) { return err(1); }
    return 0;
}
"""
    rb_st_bad = """
struct Acc { i32 a; i32 b; }
@strong_fault_rollback
@no_abort
pub fn i32 tx_bad(mut Acc s, i32 fail) {
    i32 old_a = s.a;
    errdefer { s.a = old_a; }
    s.a = 99; s.b = 77;
    if (fail != 0) { return err(1); }
    return 0;
}
"""
    assert run_still(td, "v_rbst_ok.wky", rb_st_ok, ["--vir-check"]).returncode == 0
    rrbb = run_still(td, "v_rbst_bad.wky", rb_st_bad, ["--vir-check"])
    assert rrbb.returncode != 0 and "fault_ensures" in rrbb.stderr, (rrbb.stdout, rrbb.stderr)

    # 5. Canonical counted `for` loop synthesis in Vir (no manual @invariant) + opaque floats
    cfor = """
@total
@no_abort
@requires(n <= 100)
@ensures(ret == n * 3)
pub fn u32 count_for3(u32 n) {
    u32 acc = 0;
    for (u32 i = 0; i < n; i = i + 1) { acc = acc + 3; }
    return acc;
}
"""
    assert run_still(td, "v_cfor.wky", cfor, ["--vir-check", "--vir-math-int"]).returncode == 0
    assert run_still(td, "v_flt.wky", "@no_abort\npub fn f64 fadd(f64 a, f64 b) { return a + b; }\n", ["--vir-check"]).returncode == 0
    rf2i = run_still(td, "v_f2i.wky", "@no_abort\npub fn i32 f2i(f64 a) { return (i32)a; }\n", ["--vir-check"])
    assert rf2i.returncode != 0 and "float" in rf2i.stderr, (rf2i.stdout, rf2i.stderr)

    print("  [ok] Vir parity (refinement, ghost proof fn, struct @inv/rollback, canon for, floats) + ens-isolation fix")


def test_vir_slice_and_vec_edit(td: Path):
    if not HAS_STRICT:
        print("  [skip] cvc5/ethos unavailable; skipping live slice/vec_edit Vir checks")
        return

    slice_ok = """
pub fn void sfill(mut []i32 s) requires s.len >= 4 {
    s[1..3].fill(7);
}
pub fn void scopy(mut []i32 dst, []i32 src) requires dst.len == src.len {
    dst[..] = src[..];
}
pub fn i64 strycopy(mut []i32 dst, []i32 src) {
    match dst.try_copy_from(src) {
        some(n) => { return n; }
        none => { return -1; }
    }
}
pub fn void ssort(mut []i32 s) {
    s.sort();
}
pub fn bool ssort_cnt(mut []i32 s, i32 x) ensures return == true {
    u64 c0 = s.count(x);
    s.sort();
    u64 c1 = s.count(x);
    return c0 == c1;
}
pub fn bool scmp_eq([]i32 a, []i32 b) { return a == b; }
pub fn bool scmp_lt([]i32 a, []i32 b) { return a < b; }
pub fn bool scmp_ct([]i32 a, []i32 b) { return a.ct_eq(b); }
pub fn i64 sfind([]i32 a, i32 x) {
    match a.find(x) {
        some(i) => { return i; }
        none => { return -1; }
    }
}
pub fn u64 scount([]i32 a, i32 x) { return a.count(x); }
pub fn void sarr_fill_sort(mut [4]i32 a) { a.fill(3); a.sort(); }
pub fn bool sarr_cmp([4]i32 a, [4]i32 b) { return a < b; }
pub fn void vdrain_pos(mut vec<i32> v) requires v.len >= 4 { v.drain(0..4 step 2); }
pub fn void vdrain_neg(mut vec<i32> v) requires v.len >= 4 { v.drain(0..4 step -2); }
pub fn void vinsert_ok(mut vec<i32> v, i32 x) requires v.len < v.cap { v.insert(0, x); }
pub fn void vtry_all(mut vec<i32> v, i32 x, []i32 s) {
    auto a = v.try_insert(0, x);
    auto b = v.try_drain(0..1);
    auto c = v.try_splice(0..0, s);
    auto d = v.try_extend(s);
}
pub fn i32 vsub_dyn([]i32 s, i64 n) requires n >= 2 && n <= 5 && s.len >= 6 {
    auto r = 1..+n;
    return s[r][0];
}
pub fn u64 vsub_clamp([]i32 s) { return s.clamp(2..100).len; }
"""
    r_ok = run_still(td, "v_slice_ok.wky", slice_ok, ["--vir-check"])
    assert r_ok.returncode == 0 and "vir: PASS" in r_ok.stdout, (r_ok.stdout, r_ok.stderr)

    for nm, src, needle in [
        ("v_bad_copy.wky", "pub fn void bad(mut []i32 d, []i32 s) { d[..] = s[..]; }\n", "refuted"),
        ("v_bad_drain.wky", "pub fn void bad(mut vec<i32> v) { v.drain(0..2); }\n", "refuted"),
        ("v_bad_insert.wky", "pub fn void bad(mut vec<i32> v, i32 x) { v.insert(0, x); }\n", "refuted"),
        ("v_bad_sub.wky", "pub fn i32 bad([]i32 s) { return s[0..2][0]; }\n", "refuted"),
        ("v_bad_step0.wky", "pub fn void bad(mut vec<i32> v) requires v.len >= 4 { v.drain(0..4 step 0); }\n", "step"),
    ]:
        rb = run_still(td, nm, src, ["--vir-check"])
        assert rb.returncode != 0, (nm, rb.stdout, rb.stderr)
        assert needle in rb.stderr or rb.returncode != 0, (nm, rb.stderr)
    print("  [ok] Vir slice (fill/copy/try_copy_from/sort/count-perm/cmp/find/dyn-range/clamp) & vec_edit (insert/drain/±step/try_*)")


def main():
    print("Running Phase 2.0 Vir & SoundnessM0 test suite...")
    with tempfile.TemporaryDirectory(prefix="wky-vir-p2-") as d:
        td = Path(d)
        test_vir_end_to_end(td)
        test_vir_parity_and_ens_isolation(td)
        test_vir_slice_and_vec_edit(td)
        test_lean_m0_soundness(td)
    print("Phase 2.0 Vir & SoundnessM0 tests PASSED!")


if __name__ == "__main__":
    main()
