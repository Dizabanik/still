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
        ("alloc_vec_push", "pub fn void append(mut vec(i32) v, i32 x) { vec_push(v, x); }\n"),
        ("alloc_own", "pub fn void alloc() { owner<i64> x = own(1); }\n"),
        ("alloc_heap", "pub fn void alloc() { Heap<i64> x = heap(1); }\n"),
        ("alloc_shared", "pub fn void alloc() { Shared<i64> x = shared(1); }\n"),
        ("alloc_vec_reserve", "pub fn void rsv(mut vec(i32) v, i64 n) { vec_reserve(v, n); }\n"),
        ("alloc_trans", "fn void push_h(mut vec(i32) v, i32 x) { vec_push(v, x); }\npub fn void f(mut vec(i32) v, i32 x) { push_h(mut v, x); }\n"),
    ]:
        ra = run_still(td, f"{label}.wky", src, ["--verify-all", "--strict-cert", "--no-vc-cache"])
        assert ra.returncode != 0, (label, ra.returncode, ra.stdout, ra.stderr)

    # Transitive @no_abort caller reaching unannotated trapping helper
    trans_alloc = """
fn void hidden_push(mut vec(i32) v, i32 x) { vec_push(v, x); }
@no_abort
pub fn void entry(mut vec(i32) v, i32 x) { hidden_push(mut v, x); }
"""
    r_ta = run_still(td, "trans_alloc.wky", trans_alloc, ["--verify-contracts", "--no-vc-cache"])
    assert r_ta.returncode != 0 and ("vec_push" in r_ta.stderr or "allocation" in r_ta.stderr), r_ta.stderr

    # Passing controls: fallible `try_own`, `try_heap`, `vec_try_reserve`, and `vec_new` pass --verify-all --strict-cert
    alloc_ok = """
pub fn bool try_rsv(mut vec(i32) v, i64 n) {
    return vec_try_reserve(v, n);
}
pub fn void try_buf() {
    owner<u8> p = try_own(16);
    Heap<u8> h = try_heap(8);
    vec(i32) empty = vec_new();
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


def main():
    print("Running Phase 3 workflow/diagnostics/syntax suite...")
    with tempfile.TemporaryDirectory(prefix="wky-p3w-") as d:
        td = Path(d)
        test_phase3_1_verify_all_and_inventory(td)
        test_phase3_3_bare_clauses_and_result(td)
    print("Phase 3 workflow tests PASSED!")


if __name__ == "__main__":
    main()
