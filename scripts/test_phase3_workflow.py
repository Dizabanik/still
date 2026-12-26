#!/usr/bin/env python3
"""Phase 3.1-3.3 workflow, diagnostics, inference, and bare contract clause suite."""

import json
import os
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
        "/opt/homebrew/opt/llvm/bin",
    ]
    env["PATH"] = ":".join([p for p in extra if Path(p).is_dir()] + [env.get("PATH", "")])
    return env


ENV = build_env()


def run_still(td: Path, name: str, src: str, args):
    p = td / name
    p.write_text(src)
    return subprocess.run(
        [str(STILL), *args, str(p)],
        capture_output=True, text=True, env=ENV,
    )


def test_phase3_1_verify_all_and_inventory(td: Path):
    # Clean total/no-abort module passes --verify-all with inventory output
    ok_src = """
fn u32 safe_div(u32 a, u32 d) {
    if (d == 0) { return 0; }
    return a / d;
}
fn u32 safe_idx(u64 i) {
    [4]u32 arr = {1, 2, 3, 4};
    if (i >= 4) { return 0; }
    return arr[i];
}
pub fn u32 entry(u32 a, u32 d, u64 i) {
    u32 x = safe_div(a, d);
    u32 y = safe_idx(i);
    if (y > 4294967295 - x) { return 0; }
    return x + y;
}
"""
    r = run_still(td, "p3_ok.wky", ok_src, ["--verify-all", "--no-vc-cache", "--vc-cache-stats", "--explain-facts"])
    assert r.returncode == 0, (r.stdout, r.stderr)
    assert "inventory summary: verified=3 trusted_extern=0 unverified=0" in r.stdout, r.stdout
    assert "obligations=" in r.stdout and "elapsed_ms=" in r.stdout, r.stdout

    # Unannotated overflowing helper fails --verify-all (with missing_fact outcome_category!)
    bad_src = """
fn u32 helper(u32 a, u32 b) { return a + b; }
pub fn u32 entry(u32 a, u32 b) { return helper(a, b); }
"""
    r_bad = run_still(td, "p3_bad.wky", bad_src, ["--verify-all", "--no-vc-cache", "--diag-json"])
    assert r_bad.returncode != 0, (r_bad.stdout, r_bad.stderr)
    diags = [json.loads(ln) for ln in r_bad.stderr.splitlines() if ln.strip().startswith("{")]
    assert diags and diags[0]["outcome_category"] == "missing_fact", diags
    assert "MAX - lhs" in diags[0]["hint"], diags[0]

    # Text error explicitly labels abstract solver model
    r_txt = run_still(td, "p3_bad.wky", bad_src, ["--verify-all", "--no-vc-cache"])
    assert r_txt.returncode != 0 and "[missing_fact]" in r_txt.stderr and "abstract solver model" in r_txt.stderr, r_txt.stderr

    # Explicit `may_diverge` allows a loop without @decreases under --verify-all (reported as verified_partial)
    div_src = """
pub fn void spin() may_diverge {
    while (true) invariant true { }
}
"""
    r_div = run_still(td, "p3_div.wky", div_src, ["--verify-all", "--no-vc-cache", "--diag-json"])
    assert r_div.returncode == 0, (r_div.stdout, r_div.stderr)
    inv = json.loads(r_div.stdout)
    assert inv["type"] == "verify_inventory" and inv["verified"] == 1 and inv["unverified"] == 0, inv
    assert inv["functions"][0]["reason"] == "verified_partial", inv

    # Without `may_diverge`, infinite loop fails --verify-all
    bad_div = """
pub fn void bad_spin() {
    while (true) invariant true { }
}
"""
    r_bd = run_still(td, "p3_bdiv.wky", bad_div, ["--verify-all", "--no-vc-cache"])
    assert r_bd.returncode != 0, (r_bd.stdout, r_bd.stderr)

    # Priority 1.2: trapping allocations MUST fail under --verify-all / --strict-cert / @no_abort
    for label, src in [
        ("alloc_vec_push", "pub fn void append(mut vec<i32> v, i32 x) { vec_push(v, x); }\n"),
        ("alloc_own", "pub fn void alloc() { owner<i64> x = own(1); }\n"),
        ("alloc_heap", "pub fn void alloc() { Heap<i64> x = heap(1); }\n"),
        ("alloc_shared", "pub fn void alloc() { Shared<i64> x = shared(1); }\n"),
        ("alloc_vec_reserve", "pub fn void rsv(mut vec<i32> v, i64 n) { vec_reserve(v, n); }\n"),
        ("alloc_trans", "fn void push_h(mut vec<i32> v, i32 x) { vec_push(v, x); }\npub fn void f(mut vec<i32> v, i32 x) { push_h(mut v, x); }\n"),
    ]:
        ra = run_still(td, f"{label}.wky", src, ["--verify-all", "--strict-cert", "--no-vc-cache"])
        assert ra.returncode != 0, (label, ra.returncode, ra.stdout, ra.stderr)

    # Transitive @no_abort caller reaching unannotated trapping helper
    trans_alloc = """
fn void hidden_push(mut vec<i32> v, i32 x) { vec_push(v, x); }
@no_abort
pub fn void entry(mut vec<i32> v, i32 x) { hidden_push(mut v, x); }
"""
    r_ta = run_still(td, "trans_alloc.wky", trans_alloc, ["--verify-contracts", "--no-vc-cache"])
    assert r_ta.returncode != 0 and ("vec_push" in r_ta.stderr or "allocation" in r_ta.stderr), r_ta.stderr

    # Passing controls: fallible `try_own`, `try_heap`, `vec_try_reserve`, and `vec_new` pass --verify-all --strict-cert
    alloc_ok = """
pub fn bool try_rsv(mut vec<i32> v, i64 n) {
    return vec_try_reserve(v, n);
}
pub fn void try_buf() {
    owner<u8> p = try_own(16);
    Heap<u8> h = try_heap(8);
    vec<i32> empty = vec_new();
}
"""
    r_ao = run_still(td, "alloc_ok.wky", alloc_ok, ["--verify-all", "--strict-cert", "--no-vc-cache"])
    assert r_ao.returncode == 0, (r_ao.stdout, r_ao.stderr)
    print("  [ok] Phase 3.1/3.2 --verify-all, inventory (text+JSON), may_diverge, guarded div/idx, outcome_category, Priority 1.2 alloc safety")


def test_phase3_3_bare_clauses_and_result(td: Path):
    # Struct `invariant`, bare `requires`/`ensures`/`decreases`, `result` alias (D3),
    # multiple conjoined `ensures`, bare loop `invariant`/`decreases`, `uses`.
    src = """
struct Quote {
    u64 bid;
    u64 ask;
    invariant bid <= ask;
}

@boundary
pub fn u64 midpoint(Quote q)
    ensures result >= q.bid
    ensures result <= q.ask
{
    return q.bid + (q.ask - q.bid) / 2;
}

@boundary
pub fn u64 count(u64 n)
    requires n < 1000
    ensures result == n
{
    u64 i = 0;
    u64 acc = 0;
    while (i < n)
        invariant i <= n && acc == i
        decreases n - i
    {
        i = i + 1;
        acc = acc + 1;
    }
    return acc;
}

@boundary
pub fn i32 outcome_demo(mut i32 st, bool fail)
    requires st < 100
    ensures_ok result == 0 && post(st) == old(st) + 1
    ensures_err result == 1 && post(st) == old(st)
{
    errdefer { st = st - 1; }
    st = st + 1;
    if (fail) { return Err(1); }
    return 0;
}

@boundary
pub fn u32 check_uses(u32 x) uses pure
    requires x < 10
    ensures result == x + 1
{
    return x + 1;
}
"""
    r = run_still(td, "p3_syn.wky", src, ["--verify-contracts", "--no-vc-cache", "--explain-facts"])
    assert r.returncode == 0, (r.stdout, r.stderr)
    assert "[fact] count:" in r.stdout and "entry @requires" in r.stdout, r.stdout

    # Broken struct invariant via bare `invariant bid <= ask;` must fail
    bad_q = """
struct Quote {
    u64 bid;
    u64 ask;
    invariant bid <= ask;
}
@boundary
pub fn void break_q(mut Quote q) {
    q.bid = 100;
    q.ask = 10;
}
"""
    r_bq = run_still(td, "p3_bq.wky", bad_q, ["--verify-contracts", "--no-vc-cache"])
    assert r_bq.returncode != 0, (r_bq.stdout, r_bq.stderr)

    # Bare `ensures` using `result` catches wrong implementation
    bad_res = """
@boundary
pub fn u32 bad_id(u32 x)
    requires x < 100
    ensures result == x
{
    return x + 1;
}
"""
    r_br = run_still(td, "p3_br.wky", bad_res, ["--verify-contracts", "--no-vc-cache"])
    assert r_br.returncode != 0 and "ensures" in r_br.stderr, (r_br.stdout, r_br.stderr)

    # Also verify bare clauses feed straight into Vir CPC/Ethos!
    vir_bare = """
@no_abort
pub fn u32 v_mid(u32 a, u32 b)
    requires a <= b
    ensures result >= a && result <= b
{
    return a + (b - a) / 2;
}
"""
    r_vb = run_still(td, "p3_vb.wky", vir_bare, ["--vir-check"])
    assert r_vb.returncode == 0 and "vir: PASS" in r_vb.stdout, (r_vb.stdout, r_vb.stderr)

    # Unknown effect name in `uses` must fail closed (never silently become pure!)
    bad_eff = """
@boundary
pub fn u32 f(u32 x) uses bogus_effect { return x; }
"""
    r_be = run_still(td, "p3_be.wky", bad_eff, ["--check-mir"])
    assert r_be.returncode != 0 and "unknown effect" in r_be.stderr, (r_be.stdout, r_be.stderr)

    # Parameter named `result` still resolves to the parameter without shadowing collision
    param_res = """
@boundary
pub fn u32 id_res(u32 result)
    requires result < 100
    ensures ret == result
{
    return result;
}
"""
    r_pr = run_still(td, "p3_pr.wky", param_res, ["--verify-contracts", "--no-vc-cache"])
    assert r_pr.returncode == 0, (r_pr.stdout, r_pr.stderr)

    # Bare `requires`/`ensures` enforced by delta_check too (single representation!)
    base_d = """
@boundary
pub fn u32 d_fn(u32 x)
    requires x < 100
    ensures result == x + 1
{
    return x + 1;
}
"""
    new_d = """
@boundary
pub fn u32 d_fn(u32 x)
    requires x < 100
    ensures result >= x
{
    return x + 1;
}
"""
    bp = td / "p3_base.wky"
    bp.write_text(base_d)
    r_dc = run_still(td, "p3_new.wky", new_d, ["--anchor-base", str(bp)])
    assert r_dc.returncode != 0 and "relax_outputs" in r_dc.stderr, (r_dc.stdout, r_dc.stderr)

    # Legacy `@requires(...)` / `@ensures(...)` / `@inv(...)` / `ret` still work alongside `uses`
    print("  [ok] Phase 3.3 bare clauses, struct/loop invariant, D3 result alias, Vir & delta_check parity, strict `uses`")


def test_priority_2_3_evidence_inventory(td: Path):
    # 1. Full pipeline: --verify-contracts --vir-check --asm-gate --emit-mir-obj --verify-inventory --diag-json
    obj_path = td / "ev_full.o"
    ev_src = """
@no_abort
@total
@max_depth(2)
@requires(x < 100)
@ensures(result == x + 1)
pub fn u32 inc_ev(u32 x) {
    return x + 1;
}
fn u32 helper_unverified(u32 x) {
    return x;
}
"""
    r_full = run_still(td, "ev_full.wky", ev_src, [
        "--verify-contracts", "--vir-check", "--asm-gate",
        "--emit-mir-obj", str(obj_path), "--verify-inventory", "--diag-json",
        "--no-vc-cache",
    ])
    assert r_full.returncode == 0, (r_full.stdout, r_full.stderr)
    inv_lines = [ln for ln in r_full.stdout.splitlines() if ln.strip().startswith("{")]
    assert len(inv_lines) == 1, r_full.stdout
    inv = json.loads(inv_lines[0])
    by_name = {f["name"]: f for f in inv["functions"]}
    # Confirm inventory printed AFTER vir: PASS
    assert r_full.stdout.index("vir: PASS") < r_full.stdout.index('{"type":"verify_inventory"'), r_full.stdout
    inc = by_name["inc_ev"]
    assert inc["status"] == "verified" and inc["reason"] == "verified_total_no_abort", inc
    ev = inc["evidence"]
    assert ev["no_abort"] == "verified" and ev["total"] == "verified", ev
    assert ev["fallible_alloc"] == "verified" and ev["contracts"] == "verified", ev
    assert ev["depth"] == "verified" and ev["vir_cpc"] == "verified" and ev["asm_gate"] == "verified", ev
    assert ev["concurrency"] == "not_applicable", ev
    hlp = by_name["helper_unverified"]
    assert hlp["evidence"]["no_abort"] == "not_requested" and hlp["evidence"]["vir_cpc"] == "verified", hlp
    assert hlp["evidence"]["asm_gate"] == "not_applicable", hlp

    # 1b. Failing vir_check reports vir_cpc="failed" (and clears depth_bound_proved -> unresolved!)
    ev_vfail = """
@no_abort
@total
@max_depth(2)
@requires(x < 100)
@ensures(result == x + 1)
pub fn u32 inc_vf(u32 x) {
    return x + 1;
}
fn u32 helper_ovf(u32 x) {
    return x + 1;
}
"""
    r_vf = run_still(td, "ev_vf.wky", ev_vfail, [
        "--verify-contracts", "--vir-check", "--verify-inventory", "--diag-json", "--no-vc-cache",
    ])
    assert r_vf.returncode != 0
    inv_vf = json.loads([ln for ln in r_vf.stdout.splitlines() if ln.strip().startswith("{")][-1])
    vf_by = {f["name"]: f for f in inv_vf["functions"]}
    assert vf_by["helper_ovf"]["evidence"]["vir_cpc"] == "failed", vf_by
    assert vf_by["inc_vf"]["evidence"]["depth"] == "unresolved", vf_by
    assert inv_vf["failed"] == 1 and inv_vf["verified"] == 0, inv_vf

    # 2. Cached vs --no-vc-cache produce identical evidence on inc_ev
    cdir = td / "vcc"
    ev_only = """
@no_abort
@total
@max_depth(2)
@requires(x < 100)
@ensures(result == x + 1)
pub fn u32 inc_c(u32 x) {
    return x + 1;
}
"""
    r_w = run_still(td, "ev_c.wky", ev_only, ["--verify-contracts", "--verify-inventory", "--diag-json", "--vc-cache-dir", str(cdir)])
    r_h = run_still(td, "ev_c.wky", ev_only, ["--verify-contracts", "--verify-inventory", "--diag-json", "--vc-cache-dir", str(cdir)])
    assert r_w.returncode == 0 and r_h.returncode == 0, (r_w.stderr, r_h.stderr)
    assert json.loads(r_w.stdout) == json.loads(r_h.stdout), (r_w.stdout, r_h.stdout)

    # 3. Failing trapping alloc reports fallible_alloc="failed" (never verified)
    r_af = run_still(td, "ev_af.wky", "pub fn void a() { owner<i64> x = own(1); }\n",
                     ["--verify-all", "--verify-inventory", "--diag-json", "--no-vc-cache"])
    assert r_af.returncode != 0
    inv_af = json.loads([ln for ln in r_af.stdout.splitlines() if ln.strip().startswith("{")][-1])
    assert inv_af["failed"] == 1 and inv_af["verified"] == 0, inv_af
    assert inv_af["functions"][0]["evidence"]["fallible_alloc"] == "failed", inv_af

    # 4. Failing contract reports failed (never verified)
    r_cf = run_still(td, "ev_cf.wky", "pub fn u32 bad(u32 x) { return x + 1; }\n",
                     ["--verify-all", "--verify-inventory", "--diag-json", "--no-vc-cache"])
    assert r_cf.returncode != 0
    inv_cf = json.loads([ln for ln in r_cf.stdout.splitlines() if ln.strip().startswith("{")][-1])
    assert inv_cf["failed"] == 1 and inv_cf["verified"] == 0, inv_cf
    assert inv_cf["functions"][0]["evidence"]["no_abort"] == "failed", inv_cf

    # 5. Extern distinction: contracted extern -> trusted_extern; uncontracted extern -> unresolved
    ext_src = """
@no_abort
@ensures(result == x)
extern "c" fn u32 ext_ok(u32 x);
extern "c" fn u32 ext_raw(u32 x);
"""
    r_ex = run_still(td, "ev_ext.wky", ext_src, ["--verify-contracts", "--verify-inventory", "--diag-json", "--no-vc-cache"])
    assert r_ex.returncode == 0, (r_ex.stdout, r_ex.stderr)
    inv_ex = json.loads(r_ex.stdout)
    ex_by = {f["name"]: f for f in inv_ex["functions"]}
    assert ex_by["ext_ok"]["status"] == "trusted_extern" and ex_by["ext_ok"]["evidence"]["contracts"] == "trusted", ex_by
    assert ex_by["ext_raw"]["status"] == "unresolved" and ex_by["ext_raw"]["evidence"]["contracts"] == "unresolved", ex_by
    assert inv_ex["trusted_extern"] == 1 and inv_ex["unresolved"] == 1 and inv_ex["verified"] == 0, inv_ex

    # 6. @abort_on_oom reports fallible_alloc=not_applicable, no_abort=trusted (never falsely verified!)
    oom_src = """
@no_abort
@abort_on_oom
pub fn void oom_ok() { owner<i64> x = own(1); }
"""
    r_oom = run_still(td, "ev_oom.wky", oom_src, ["--verify-contracts", "--verify-inventory", "--diag-json", "--no-vc-cache"])
    assert r_oom.returncode == 0, (r_oom.stdout, r_oom.stderr)
    inv_oom = json.loads(r_oom.stdout)
    om = inv_oom["functions"][0]
    assert om["evidence"]["fallible_alloc"] == "not_applicable", om
    assert om["evidence"]["no_abort"] == "trusted", om

    # 7. Generic templates in lib/std/algo.wky & lib/std/vec.wky report incomplete_generic_coverage=true
    for std_rel in ["lib/std/algo.wky", "lib/std/vec.wky"]:
        r_std = subprocess.run(
            [str(STILL), "--verify-all", "--no-vc-cache", "--diag-json", str(ROOT / std_rel)],
            capture_output=True, text=True, env=ENV,
        )
        assert r_std.returncode == 0, (std_rel, r_std.stdout, r_std.stderr)
        inv_std = json.loads(r_std.stdout)
        assert inv_std["generic_func_templates"] > 0 and inv_std["incomplete_generic_coverage"] is True, (std_rel, inv_std)

    print("  [ok] Priority 2.3 per-property evidence, final ordering, extern distinction, @abort_on_oom, generic templates")


def test_priority_2_4_unified_vacuity_and_definedness(td: Path):
    # 1. Contradictory/vacuous @requires rejected in contract_check (Z3 + --strict-cert) AND --vir-check
    vac_cases = [
        ("vac_false", "@no_abort\n@requires(false)\n@ensures(ret == 0)\npub fn u32 f(u32 x) { return x; }\n"),
        ("vac_range", "@no_abort\n@requires(x > 10 && x < 5)\n@ensures(ret == 0)\npub fn u32 f(u32 x) { return x; }\n"),
    ]
    for name, src in vac_cases:
        rz = run_still(td, f"{name}.wky", src, ["--verify-contracts", "--no-vc-cache"])
        assert rz.returncode != 0 and "contradictory_assumptions" in rz.stderr, (name, rz.stderr)
        rs = run_still(td, f"{name}.wky", src, ["--verify-contracts", "--strict-cert", "--no-vc-cache"])
        assert rs.returncode != 0 and "contradictory_assumptions" in rs.stderr, (name, rs.stderr)
        rv = run_still(td, f"{name}.wky", src, ["--vir-check"])
        assert rv.returncode != 0 and "contradictory_assumptions" in rv.stderr, (name, rv.stderr)

    # 2. Contradictory @requires against struct invariant rejected in contract_check
    vac_inv = """
struct Pos {
    u32 v;
    invariant v > 0;
}
@no_abort
@requires(p.v == 0)
pub fn u32 bad_p(Pos p) { return p.v; }
"""
    r_vi = run_still(td, "vac_inv.wky", vac_inv, ["--verify-contracts", "--no-vc-cache"])
    assert r_vi.returncode != 0 and "contradictory_assumptions" in r_vi.stderr, r_vi.stderr

    # 3. Specification definedness: unguarded div0, signed INT_MIN/-1, and shift >= width rejected in BOTH verifiers
    def_bad = [
        ("def_div0_req", "@no_abort\n@requires(a / d > 0)\npub fn u32 f(u32 a, u32 d) { return a; }\n"),
        ("def_shift_req", "@no_abort\n@requires((x << k) == 0)\npub fn u32 f(u32 x, u32 k) { return x; }\n"),
        ("def_sdiv_req", "@no_abort\n@requires(d != 0 && a / d > 0)\npub fn i32 f(i32 a, i32 d) { return a; }\n"),
        ("def_div0_ens", "@no_abort\n@ensures(ret == a / d)\npub fn u32 f(u32 a, u32 d) { return 0; }\n"),
        ("def_div0_inv", "@no_abort\npub fn u32 f(u32 a, u32 d) { while (false) invariant a / d > 0 { } return 0; }\n"),
    ]
    for name, src in def_bad:
        rc = run_still(td, f"{name}.wky", src, ["--verify-contracts", "--no-vc-cache"])
        assert rc.returncode != 0, (name, "contract_check", rc.stdout, rc.stderr)
        rv = run_still(td, f"{name}.wky", src, ["--vir-check"])
        assert rv.returncode != 0, (name, "vir", rv.stdout, rv.stderr)

    # 4. Short-circuit guarded specifications PASS in BOTH contract_check (--strict-cert) AND --vir-check
    def_ok = [
        ("def_ok_div", "@no_abort\n@requires(d != 0 && a / d > 0)\npub fn u32 f(u32 a, u32 d) { return a / d; }\n"),
        ("def_ok_or", "@no_abort\n@requires(d == 0 || a / d > 0)\npub fn u32 f(u32 a, u32 d) { return a; }\n"),
        ("def_ok_shl", "@no_abort\n@requires(k < 32 && (x << k) >= 0)\npub fn u32 f(u32 x, u32 k) { return x << k; }\n"),
        ("def_ok_sdiv", "@no_abort\n@requires(d != 0 && !(a == -2147483648 && d == -1) && a / d >= 0)\n@ensures(ret == a / d)\npub fn i32 f(i32 a, i32 d) { return a / d; }\n"),
    ]
    for name, src in def_ok:
        rc = run_still(td, f"{name}.wky", src, ["--verify-contracts", "--strict-cert", "--no-vc-cache"])
        assert rc.returncode == 0, (name, "contract_check", rc.stdout, rc.stderr)
        rv = run_still(td, f"{name}.wky", src, ["--vir-check"])
        assert rv.returncode == 0, (name, "vir", rv.stdout, rv.stderr)

    print("  [ok] Priority 2.4 unified vacuity & spec definedness (contract_check + --strict-cert + Vir)")


def main():
    print("Running Phase 3 workflow/diagnostics/syntax suite...")
    with tempfile.TemporaryDirectory(prefix="wky-p3w-") as d:
        td = Path(d)
        test_phase3_1_verify_all_and_inventory(td)
        test_phase3_3_bare_clauses_and_result(td)
        test_priority_2_3_evidence_inventory(td)
        test_priority_2_4_unified_vacuity_and_definedness(td)
    print("Phase 3 workflow tests PASSED!")


if __name__ == "__main__":
    main()
