#!/usr/bin/env python3
"""Comprehensive regression & differential verification suite for:
  - Interprocedural private-helper inference & --explain-contracts (Stages 1-2, 4)
  - Bounded slice-loop accumulator inference & mutual recursion (Stage 3)
  - Whole-build root closure & root_status in --verify-inventory / release manifest (Stage 5)
  - math fn, block/if/match expressions, record spread, domain guards, cache pinning (Stage 6)
  - @induction(a) proof fn and fused |> pipelines (Stage 7)
  - map_reuse consuming storage reuse and par_fold monoid verification (Stage 8)
  - --reinstate-checks differential runtime equivalence (proved vs reinstated traps)
"""
import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def run_still(still: str, td: Path, name: str, src: str, flags: list[str]) -> subprocess.CompletedProcess:
    p = td / name
    p.write_text(src)
    env = os.environ.copy()
    if "--vc-cache-dir" in flags:  # Tests with their own temporary cache exercise reuse.
        env.pop("WKY_NO_VC_CACHE", None)
    return subprocess.run([still, *flags, str(p)], capture_output=True, text=True, timeout=120, env=env)


def expect_rc(still: str, td: Path, name: str, src: str, flags: list[str], want_ok: bool,
              needle: str = "", label: str = ""):
    r = run_still(still, td, name, src, flags)
    out = r.stdout + r.stderr
    ok = (r.returncode == 0) == want_ok
    if not ok:
        raise AssertionError(f"[{label or name}] rc={r.returncode} (want_ok={want_ok})\n{out}")
    if needle and needle not in out:
        raise AssertionError(f"[{label or name}] missing {needle!r} in output:\n{out}")
    print(f"  [ok] {label or name}")
    return r


def test_stage1_private_helpers(still: str, td: Path):
    fill_ok = """
fn void debit(mut u64 remaining, u64 qty) { remaining -= qty; }
pub fn bool fill(mut u64 remaining, u64 qty) {
    if (qty > remaining) { return false; }
    debit(mut remaining, qty);
    return true;
}
pub fn i32 main() {
    u64 r = 7;
    bool ok = fill(mut r, 5);
    if (ok && r == 2) { return 0; }
    return 1;
}
"""
    expect_rc(still, td, "s1_fill_ok.wky", fill_ok,
              ["--verify-all", "--explain-contracts", "--no-vc-cache", "--check"],
              True, "status=proved callers=1/1 guards=elided", "stage1 fill/debit proved")

    # Warm VC cache hit check
    cdir = td / "vc_s1"
    r1 = expect_rc(still, td, "s1_cache.wky", fill_ok,
                   ["--verify-all", "--vc-cache-dir", str(cdir), "--vc-cache-stats", "--check"],
                   True, "misses=2", "stage1 vc cache cold")
    r2 = expect_rc(still, td, "s1_cache.wky", fill_ok,
                   ["--verify-all", "--vc-cache-dir", str(cdir), "--vc-cache-stats", "--check"],
                   True, "hits=2", "stage1 vc cache warm")
    assert "writes=0" in (r2.stdout + r2.stderr), r2.stdout + r2.stderr

    # Differential runtime test: proved vs --reinstate-checks across [0..15] x [0..15]
    diff_src = """
fn void debit(mut u64 remaining, u64 qty) { remaining -= qty; }
pub fn bool fill(mut u64 remaining, u64 qty) {
    if (qty > remaining) { return false; }
    debit(mut remaining, qty);
    return true;
}
pub fn i32 main() {
    for (u64 rem = 0; rem <= 15; rem += 1) {
        for (u64 q = 0; q <= 15; q += 1) {
            u64 cur = rem;
            bool ok = fill(mut cur, q);
            if (q <= rem) {
                if (!ok || cur != rem - q) { return 1; }
            } else {
                if (ok || cur != rem) { return 2; }
            }
        }
    }
    return 0;
}
"""
    diff_p = td / "s1_diff.wky"
    diff_p.write_text(diff_src)
    b_proved = td / "s1_diff_proved"
    b_reinst = td / "s1_diff_reinst"
    ll_opt = td / "s1_diff_opt.ll"
    ll_re = td / "s1_diff_re.ll"
    rp = subprocess.run([still, "--verify-all", "--no-vc-cache", "-O2", "-o", str(b_proved), str(diff_p)],
                        capture_output=True, text=True)
    assert rp.returncode == 0, rp.stderr
    rr = subprocess.run([still, "--verify-all", "--reinstate-checks", "--no-vc-cache", "-O2", "-o", str(b_reinst), str(diff_p)],
                        capture_output=True, text=True)
    assert rr.returncode == 0, rr.stderr
    assert subprocess.run([str(b_proved)]).returncode == 0
    assert subprocess.run([str(b_reinst)]).returncode == 0
    subprocess.run([still, "--verify-all", "--no-vc-cache", "-O0", "--emit-mir-ir", str(ll_opt), str(diff_p)], check=True)
    subprocess.run([still, "--verify-all", "--reinstate-checks", "--no-vc-cache", "-O0", "--emit-mir-ir", str(ll_re), str(diff_p)], check=True)
    assert ll_re.read_text().count("wky_trap") >= ll_opt.read_text().count("wky_trap")
    print("  [ok] stage1 differential proved vs --reinstate-checks ([0..15]x[0..15])")

    fill_twice = """
fn void debit(mut u64 remaining, u64 qty) { remaining -= qty; }
pub fn bool fill_twice(mut u64 remaining, u64 qty) {
    if (qty > remaining) { return false; }
    debit(mut remaining, qty);
    debit(mut remaining, qty);
    return true;
}
pub fn i32 main() { return 0; }
"""
    rj = expect_rc(still, td, "s1_twice.wky", fill_twice,
                   ["--verify-all", "--explain-contracts", "--diag-json", "--no-vc-cache", "--check"],
                   False, "call chain: fill_twice -> debit", "stage1 fill_twice rejected")
    found_json = False
    for line in (rj.stdout + rj.stderr).splitlines():
        s = line.strip()
        if s.startswith('{"type":"explain_contracts"'):
            obj = json.loads(s)
            assert any(cs["status"] == "unproved" for cs in obj["call_sites"]), obj
            found_json = True
    assert found_json, "missing explain_contracts JSON"

    two_hop = """
fn void debit(mut u64 remaining, u64 qty) { remaining -= qty; }
fn void apply_debit(mut u64 remaining, u64 qty) { debit(mut remaining, qty); }
pub fn bool fill(mut u64 remaining, u64 qty) {
    if (qty > remaining) { return false; }
    apply_debit(mut remaining, qty);
    return true;
}
pub fn i32 main() { u64 r = 7; bool ok = fill(mut r, 5); if (ok) { return 0; } return 1; }
"""
    expect_rc(still, td, "s1_twohop.wky", two_hop,
              ["--verify-all", "--explain-contracts", "--no-vc-cache", "--check"],
              True, "guards=elided", "stage1 two-hop apply_debit -> debit")

    no_caller = """
fn void debit(mut u64 remaining, u64 qty) { remaining -= qty; }
pub fn i32 main() { return 0; }
"""
    expect_rc(still, td, "s1_nocaller.wky", no_caller,
              ["--verify-all", "--no-vc-cache", "--check"], False, "", "stage1 no-caller helper rejected")

    pub_ens_bug = """
fn void debit(mut u64 remaining, u64 qty) { remaining = 0; }
pub fn bool fill(mut u64 remaining, u64 qty)
    ensures return == (qty <= old(remaining))
    ensures remaining == (return ? old(remaining) - qty : old(remaining))
{
    if (qty > remaining) { return false; }
    debit(mut remaining, qty);
    return true;
}
pub fn i32 main() { return 0; }
"""
    expect_rc(still, td, "s1_buggy_zero.wky", pub_ens_bug,
              ["--verify-all", "--no-vc-cache", "--check"], False, "", "stage1 buggy zero debit rejected")


def test_stage2_havoc_and_outcomes(still: str, td: Path):
    # Permanent indices = {0, 1} havoc regressions: slice, closure, generic visitor, box_lambda.
    slice_havoc = """
fn void h(mut []i32 w) { if (w.len > 0) { w[0] = 1000000; } }
@no_abort
pub fn void f() {
    [4]i32 indices = {0, 1, 0, 0};
    [2]i32 prices = {10, 20};
    h(mut indices);
    prices[indices[0]] = 5;
}
pub fn i32 main() { return 0; }
"""
    expect_rc(still, td, "s2_slice_havoc.wky", slice_havoc,
              ["--no-vc-cache", "--check"], False, "", "stage2 indices havoc via mut slice rejected")

    closure_havoc = """
@no_abort
pub fn void f() {
    [2]i32 indices = {0, 1};
    [2]i32 prices = {10, 20};
    auto mutate = [mut indices]() { indices[0] = 2; };
    mutate();
    prices[indices[0]] = 5;
}
pub fn i32 main() { return 0; }
"""
    expect_rc(still, td, "s2_closure_havoc.wky", closure_havoc,
              ["--no-vc-cache", "--check"], False, "", "stage2 indices havoc via [mut indices] rejected")


def test_stage3_loops_and_recursion(still: str, td: Path):
    sum_sq_ok = """
pub fn u64 sum_squares([]u16 xs) {
    if (xs.len > 1000000) { return 0; }
    u64 sum = 0;
    for (x in xs) {
        u64 y = (u64)x;
        sum += y * y;
    }
    return sum;
}
pub fn i32 main() { return 0; }
"""
    expect_rc(still, td, "s3_sum_sq_ok.wky", sum_sq_ok,
              ["--verify-all", "--no-vc-cache", "--check"], True, "", "stage3 sum_squares u16 loop proved")

    sum_sq_u32 = sum_sq_ok.replace("[]u16", "[]u32")
    expect_rc(still, td, "s3_sum_sq_u32.wky", sum_sq_u32,
              ["--verify-all", "--no-vc-cache", "--check"], False, "", "stage3 sum_squares u32 loop rejected")

    sum_sq_noguard = """
pub fn u64 sum_squares([]u16 xs) {
    u64 sum = 0;
    for (x in xs) {
        u64 y = (u64)x;
        sum += y * y;
    }
    return sum;
}
pub fn i32 main() { return 0; }
"""
    expect_rc(still, td, "s3_sum_sq_noguard.wky", sum_sq_noguard,
              ["--verify-all", "--no-vc-cache", "--check"], False, "", "stage3 sum_squares unguarded rejected")

    mut_bad = """
fn u32 fa(u32 n) { if (n == 0) { return 0; } return fb(n); }
fn u32 fb(u32 n) { if (n == 0) { return 0; } return fa(n); }
pub fn i32 main() { u32 r = fa(2); return 0; }
"""
    expect_rc(still, td, "s3_mut_bad.wky", mut_bad,
              ["--verify-all", "--no-vc-cache", "--check"], False, "", "stage3 mutual rec no decrease rejected")

    mut_ok = """
fn u32 fa(u32 n) decreases n { if (n == 0) { return 0; } return fb(n - 1); }
fn u32 fb(u32 n) decreases n { if (n == 0) { return 0; } return fa(n - 1); }
pub fn i32 main() { u32 r = fa(4); return 0; }
"""
    expect_rc(still, td, "s3_mut_ok.wky", mut_ok,
              ["--verify-all", "--no-vc-cache", "--check"], True, "", "stage3 mutual rec with decreases proved")


def test_stage5_root_closure(still: str, td: Path):
    inv_src = """
extern fn i32 ext_tick(i32 x);
@no_abort
@fallible_alloc
@ensures(return >= 0)
extern fn i32 trusted_tick(i32 x);
fn i32 call_ext(i32 x) { unsafe { return ext_tick(x); } }
@no_abort
pub fn i32 clean_root(i32 x) { return x; }
@no_abort
pub fn i32 trusted_service(i32 x) { unsafe { return trusted_tick(x); } }
pub fn i32 service(i32 x) { return call_ext(x); }
pub fn i32 main() { return 0; }
"""
    r = expect_rc(still, td, "s5_inv.wky", inv_src,
                  ["--verify-contracts", "--verify-inventory", "--diag-json", "--no-vc-cache", "--check"],
                  True, "", "stage5 verify inventory")
    obj = None
    for line in (r.stdout + r.stderr).splitlines():
        s = line.strip()
        if s.startswith('{"type":"verify_inventory"'):
            obj = json.loads(s)
    assert obj is not None, r.stdout
    by_name = {f["name"]: f for f in obj["functions"]}
    assert by_name["clean_root"]["root_status"] == "proved", by_name["clean_root"]
    assert by_name["trusted_service"]["root_status"] == "proved_under_assumptions", by_name["trusted_service"]
    assert by_name["service"]["root_status"] == "incomplete", by_name["service"]
    print("  [ok] stage5 root_status closure (clean=proved, trusted=proved_under_assumptions, uncontracted=incomplete)")

    # >300-node chain and cycle verifying dynamic visited set (no fixed 256 cap).
    lines = ["fn i32 fn_0(i32 x) { return x; }"]
    for i in range(1, 310):
        lines.append(f"fn i32 fn_{i}(i32 x) {{ return fn_{i-1}(x); }}")
    lines.append("extern fn i32 ext_leaf(i32 x);")
    lines.append("fn i32 cyc_0(i32 x) { if (x == 0) { unsafe { return ext_leaf(x); } } return cyc_309(x - 1); }")
    for i in range(1, 310):
        lines.append(f"fn i32 cyc_{i}(i32 x) {{ if (x == 0) {{ return 0; }} return cyc_{i-1}(x - 1); }}")
    lines.append("@no_abort pub fn i32 main() { return fn_309(0); }")
    r300 = expect_rc(still, td, "s5_cycle310.wky", "\n".join(lines) + "\n",
                     ["--verify-contracts", "--verify-inventory", "--diag-json", "--no-vc-cache", "--check"],
                     True, "", "stage5 310-node cycle inventory")
    inv300 = None
    for line in (r300.stdout + r300.stderr).splitlines():
        s = line.strip()
        if s.startswith('{"type":"verify_inventory"'):
            inv300 = json.loads(s)
    assert inv300 is not None
    by300 = {f["name"]: f for f in inv300["functions"]}
    assert by300["cyc_309"]["root_status"] == "incomplete", by300["cyc_309"]
    assert by300["main"]["root_status"] == "proved", by300["main"]
    print("  [ok] stage5 310-node cycle root_status past 256 limit")


def test_stage6_math_fn(still: str, td: Path):
    exec_ok = """
enum Policy { Partial, AllOrNothing }
math fn u64 allowed(Policy policy, u64 left, u64 requested) =
    match policy {
        Partial      => if (requested <= left) { requested } else { left },
        AllOrNothing => if (requested <= left) { requested } else { 0 },
    };
pub fn u64 execute(Policy policy, mut u64 left, u64 requested)
    ensures return == allowed(policy, old(left), requested)
    ensures left == old(left) - return
{
    if (requested <= left) { left -= requested; return requested; }
    return match policy {
        Partial => { u64 filled = left; left = 0; filled },
        AllOrNothing => 0,
    };
}
pub fn i32 main() {
    for (u64 l = 0; l <= 10; l += 1) {
        for (u64 q = 0; q <= 10; q += 1) {
            u64 a = l; u64 g1 = execute(Policy.Partial, mut a, q);
            u64 exp1 = allowed(Policy.Partial, l, q);
            if (g1 != exp1 || a != l - g1) { return 1; }
            u64 b = l; u64 g2 = execute(Policy.AllOrNothing, mut b, q);
            u64 exp2 = allowed(Policy.AllOrNothing, l, q);
            if (g2 != exp2 || b != l - g2) { return 2; }
        }
    }
    return 0;
}
"""
    ep = td / "s6_exec.wky"
    ep.write_text(exec_ok)
    exe = td / "s6_exec_bin"
    rb = subprocess.run([still, "--verify-all", "--no-vc-cache", "-O2", "-o", str(exe), str(ep)],
                        capture_output=True, text=True)
    assert rb.returncode == 0, rb.stderr
    assert subprocess.run([str(exe)]).returncode == 0
    print("  [ok] stage6 execute/allowed verified + exhaustive runtime check")

    expect_rc(still, td, "s6_bad_p0.wky", exec_ok.replace("{ u64 filled = left; left = 0; filled }", "0"),
              ["--verify-all", "--no-vc-cache", "--check"], False, "", "stage6 buggy partial=0 rejected")
    expect_rc(still, td, "s6_bad_noclear.wky", exec_ok.replace("left = 0; ", ""),
              ["--verify-all", "--no-vc-cache", "--check"], False, "", "stage6 missing left=0 rejected")
    expect_rc(still, td, "s6_circ.wky",
              "math fn u32 bad(u32 x) = bad(x) + 1;\npub fn i32 main() { return 0; }\n",
              ["--no-vc-cache", "--check"], False, "", "stage6 circular math fn rejected")
    expect_rc(still, td, "s6_mut_rec.wky",
              "math fn u32 a(u32 x) = b(x);\nmath fn u32 b(u32 x) = a(x);\npub fn i32 main() { return 0; }\n",
              ["--no-vc-cache", "--check"], False, "", "stage6 mutual recursive math fn rejected")
    expect_rc(still, td, "s6_domain_ok.wky",
              "math fn u64 sdiv(u64 a, u64 b) requires b != 0 = a / b;\n"
              "pub fn u64 q(u64 x, u64 y) requires y != 0 && sdiv(x, y) < 10 ensures return < 10 { return x / y; }\n"
              "pub fn i32 main() { return 0; }\n",
              ["--verify-all", "--no-vc-cache", "--check"], True, "", "stage6 math fn domain guard ok")
    expect_rc(still, td, "s6_domain_fail.wky",
              "math fn u64 sdiv(u64 a, u64 b) requires b != 0 = a / b;\n"
              "pub fn u64 q(u64 x, u64 y) ensures return == sdiv(x, y) { if (y == 0) { return 0; } return x / y; }\n"
              "pub fn i32 main() { return 0; }\n",
              ["--verify-all", "--no-vc-cache", "--check"], False, "", "stage6 math fn missing domain rejected")
    expect_rc(still, td, "s6_spread_ok.wky",
              "struct Point { u64 x; u64 y; }\n"
              "math fn Point bump(Point p) requires p.x < 18446744073709551615 = Point { ...p, x: p.x + 1 };\n"
              "pub fn i32 main() { Point q = bump(Point { x: 1, y: 2 }); if (q.x == 2 && q.y == 2) { return 0; } return 1; }\n",
              ["--verify-all", "--no-vc-cache", "--check"], True, "", "stage6 record spread ...p ok")

    # Transitive math fn change must invalidate warm VC cache
    cd = td / "vc_s6"
    expect_rc(still, td, "s6_cchg.wky", exec_ok, ["--verify-all", "--vc-cache-dir", str(cd), "--check"],
              True, "", "stage6 cache seed")
    expect_rc(still, td, "s6_cchg.wky", exec_ok.replace("} else { left }", "} else { 0 }"),
              ["--verify-all", "--vc-cache-dir", str(cd), "--check"],
              False, "", "stage6 transitive math fn cache invalidation")


def test_stage7_induction_and_pipelines(still: str, td: Path):
    ind_ok = """
enum IntList { Nil, Cons(i64, owner<IntList>) }
spec fn i64 list_len(IntList a) = match a { Nil => 0, Cons(x, rest) => 1 + list_len(rest) };
spec fn IntList list_append(IntList a, IntList b) = match a { Nil => b, Cons(x, rest) => Cons(x, list_append(rest, b)) };
@induction(a)
proof fn void append_length(IntList a, IntList b)
    ensures list_len(list_append(a, b)) == list_len(a) + list_len(b)
{}
pub fn i32 main() { return 0; }
"""
    expect_rc(still, td, "s7_ind_ok.wky", ind_ok,
              ["--verify-all", "--no-vc-cache", "--check"], True, "", "stage7 @induction append_length ok")
    expect_rc(still, td, "s7_ind_bad.wky", ind_ok.replace("list_len(b)", "list_len(b) + 1"),
              ["--verify-all", "--no-vc-cache", "--check"], False, "", "stage7 @induction wrong rhs rejected")
    expect_rc(still, td, "s7_ind_miss.wky",
              "enum IntList { Nil, Cons(i64, owner<IntList>) }\n"
              "spec fn i64 list_len(IntList a) = match a { Nil => 0 };\n"
              "@induction(a) proof fn void t(IntList a) ensures list_len(a) >= 0 {}\n"
              "pub fn i32 main() { return 0; }\n",
              ["--verify-all", "--no-vc-cache", "--check"], False, "", "stage7 @induction missing ctor rejected")

    # Generic recursive enum List<T>, 2-param MapList<K, V>, and executable concrete instantiations.
    gen_ok = """
enum List<T> { Nil, Cons(T, owner<List<T>>) }
spec fn<T> i64 list_len(List<T> a) = match a { Nil => 0, Cons(x, rest) => 1 + list_len(rest) };
spec fn<T> List<T> list_append(List<T> a, List<T> b) = match a { Nil => b, Cons(x, rest) => Cons(x, list_append(rest, b)) };
@induction(a)
proof fn<T> void append_length(List<T> a, List<T> b)
    ensures list_len(list_append(a, b)) == list_len(a) + list_len(b)
{}
pub fn i32 main() { return 0; }
"""
    expect_rc(still, td, "s7_gen_ind_ok.wky", gen_ok,
              ["--verify-all", "--no-vc-cache", "--check"], True, "", "stage7 generic List<T> @induction ok (Z3)")
    expect_rc(still, td, "s7_gen_ind_bad.wky", gen_ok.replace("list_len(b)", "list_len(b) + 1"),
              ["--verify-all", "--no-vc-cache", "--check"], False, "", "stage7 generic List<T> wrong rhs rejected")
    expect_rc(still, td, "s7_gen_ind_miss.wky", gen_ok.replace(", Cons(x, rest) => 1 + list_len(rest)", ""),
              ["--verify-all", "--no-vc-cache", "--check"], False, "", "stage7 generic List<T> missing ctor rejected")
    expect_rc(still, td, "s7_gen_ind_nonstruct.wky", gen_ok.replace("list_len(rest)", "list_len(a)"),
              ["--verify-all", "--no-vc-cache", "--check"], False, "", "stage7 generic List<T> non-structural rec rejected")
    expect_rc(still, td, "s7_gen_ind_arity.wky", gen_ok.replace("List<T> b", "List<T, T> b"),
              ["--verify-all", "--no-vc-cache", "--check"], False, "", "stage7 generic List<T> arity mismatch rejected")

    exec_gen = """
enum List<T> { Nil, Cons(T, owner<List<T>>) }
enum Either<A, B> { Left(A), Right(B) }
pub fn i32 main() {
    owner<List<i64>> tail0 = own(1);
    tail0[0] = List<i64>.Nil;
    owner<List<i64>> tail1 = own(1);
    tail1[0] = List<i64>.Cons(20, take tail0);
    List<i64> a = List<i64>.Cons(10, take tail1);
    owner<List<u32>> utail = own(1);
    utail[0] = List<u32>.Nil;
    List<u32> b = List<u32>.Cons(7, take utail);
    Either<i64, bool> e = Either<i64, bool>.Left(42);
    i64 ev = match e { Either<i64, bool>.Left(x) => x, Either<i64, bool>.Right(flag) => 0 };
    i64 s = match move(a) {
        List<i64>.Nil => 0,
        List<i64>.Cons(h, rest) => h + (match move(rest[0]) {
            List<i64>.Nil => 0,
            List<i64>.Cons(h2, r2) => h2,
        }),
    };
    i64 bl = match move(b) { List<u32>.Nil => 0, List<u32>.Cons(x, rest) => (i64)x };
    if (ev == 42 && s == 30 && bl == 7) { return 0; }
    return 1;
}
"""
    egp = td / "s7_exec_gen.wky"
    egp.write_text(exec_gen)
    egb = td / "s7_exec_gen_bin"
    assert subprocess.run([still, "-O2", "--no-vc-cache", "-o", str(egb), str(egp)], capture_output=True).returncode == 0
    assert subprocess.run([str(egb)]).returncode == 0
    print("  [ok] stage7 executable generic List<i64>, List<u32>, Either<i64, bool>")

    # --strict-cert cvc5 CPC -> Ethos replay for both concrete and generic @induction.
    env_cpc = dict(os.environ)
    extra_bins = []
    for p_cand in (
        ROOT / "third_party" / "cvc5-bin" / "cvc5-macOS-arm64-static" / "bin",
        ROOT / "third_party" / "ethos-bin",
    ):
        if p_cand.is_dir():
            extra_bins.append(str(p_cand))
    if extra_bins:
        env_cpc["PATH"] = ":".join(extra_bins) + ":" + env_cpc.get("PATH", "")
    # Always verify fail-closed when cvc5/ethos are absent.
    env_no_cpc = dict(os.environ)
    env_no_cpc["PATH"] = "/usr/bin:/bin"
    r_miss = subprocess.run([still, "--verify-all", "--strict-cert", "--no-vc-cache", "--check", str(td / "s7_gen_ind_ok.wky")],
                            env=env_no_cpc, capture_output=True, text=True, timeout=30)
    assert r_miss.returncode != 0, "strict-cert @induction must fail closed without cvc5/ethos"
    print("  [ok] stage7 @induction --strict-cert fails closed without cvc5/ethos")
    if shutil.which("cvc5", path=env_cpc["PATH"]) and shutil.which("ethos", path=env_cpc["PATH"]):
        for nm, src in [("s7_ind_ok.wky", ind_ok), ("s7_gen_ind_ok.wky", gen_ok),
                        ("s7_gen_ind_expl.wky", gen_ok.replace("list_len(rest)", "list_len<T>(rest)").replace("list_append(rest, b)", "list_append<T>(rest, b)"))]:
            p = td / nm
            p.write_text(src)
            r_cpc = subprocess.run([still, "--verify-all", "--strict-cert", "--no-vc-cache", "--check", str(p)],
                                   env=env_cpc, capture_output=True, text=True, timeout=60)
            assert r_cpc.returncode == 0, f"{nm} strict-cert CPC failed:\n{r_cpc.stdout}{r_cpc.stderr}"
        # Wrong theorem must fail closed under --strict-cert too.
        r_bad = subprocess.run([still, "--verify-all", "--strict-cert", "--no-vc-cache", "--check", str(td / "s7_gen_ind_bad.wky")],
                               env=env_cpc, capture_output=True, text=True, timeout=60)
        assert r_bad.returncode != 0, "wrong @induction passed under --strict-cert!"
        print("  [ok] stage7 concrete + generic @induction verified via cvc5 CPC -> Ethos")

    # Widening u16/u8 dot/square & vectorized fill differential edge check (lengths 0..40, 65535^2).
    sq_edge = """
fn u64 sq_u16([]u16 xs) { u64 s = 0; for (x in xs) { u64 y = (u64)x; s = s +% (y * y); } return s; }
fn u64 dot_u16([]u16 a, []u16 b) { u64 s = 0; for (u64 i = 0; i < a.len; i += 1) { s = s +% ((u64)a[i] * (u64)b[i]); } return s; }
fn u64 sq_u8([]u8 xs) { u64 s = 0; for (x in xs) { u64 y = (u64)x; s = s +% (y * y); } return s; }
pub fn i32 main() {
    [40]u16 a = {65535; 40};
    [40]u16 b = {3; 40};
    [40]u8  c = {200; 40};
    u64 max_sq = (u64)65535 * (u64)65535;
    u64 dot_one = (u64)65535 * (u64)3;
    u64 u8_sq = (u64)200 * (u64)200;
    for (u64 n = 0; n <= 40; n += 1) {
        if (sq_u16(a[0..n]) != n * max_sq) { return 1; }
        if (dot_u16(a[0..n], b[0..n]) != n * dot_one) { return 2; }
        if (sq_u8(c[0..n]) != n * u8_sq) { return 3; }
    }
    return 0;
}
"""
    sep = td / "s7_sq_edge.wky"
    sep.write_text(sq_edge)
    seb = td / "s7_sq_edge_bin"
    assert subprocess.run([still, "-O2", "--no-vc-cache", "-o", str(seb), str(sep)], capture_output=True).returncode == 0
    assert subprocess.run([str(seb)]).returncode == 0
    print("  [ok] stage7 widening sq_u16/dot_u16/sq_u8 + fill edge lengths 0..40")

    pipe_ok = """
math fn u64 sum_squares([]u16 xs) {
    if (xs.len > 1000000) { 0 } else {
        xs
        |> map([](u16 x) -> u64 { return (u64)x * (u64)x; })
        |> fold((u64)0, [](u64 sum, u64 y) -> u64 { return sum + y; })
             invariant (sum, seen) => sum <= (u64)seen.len * 4294836225
    }
}
pub fn i32 main() {
    [4]u16 arr = {1, 2, 3, 4};
    u64 s = sum_squares(arr);
    if (s == 30) { return 0; }
    return 1;
}
"""
    pp = td / "s7_pipe.wky"
    pp.write_text(pipe_ok)
    expect_rc(still, td, "s7_pipe.wky", pipe_ok,
              ["--verify-all", "--no-vc-cache", "--check"], True, "", "stage7 fused sum_squares pipeline proved")
    pexe = td / "s7_pipe_bin"
    pll = td / "s7_pipe.ll"
    assert subprocess.run([still, "-O2", "--no-vc-cache", "-o", str(pexe), str(pp)]).returncode == 0
    assert subprocess.run([str(pexe)]).returncode == 0
    subprocess.run([still, "-O0", "--no-vc-cache", "--emit-mir-ir", str(pll), str(pp)], check=True)
    ir = pll.read_text()
    assert "@malloc" not in ir and "wky_vec_new" not in ir and "wky_box_lambda" not in ir
    print("  [ok] stage7 fused sum_squares pipeline native + zero-alloc IR")

    expect_rc(still, td, "s7_pipe_u32.wky", pipe_ok.replace("[]u16", "[]u32").replace("(u16 x)", "(u32 x)"),
              ["--verify-all", "--no-vc-cache", "--check"], False, "", "stage7 fused u32 pipeline rejected")


def test_stage8_reuse_and_par_fold(still: str, td: Path):
    reuse_ok = """
pub fn i32 main() {
    vec<i32> v = {1, 2, 3, 4};
    vec<i32> w = map_reuse(take v, [](i32 x) -> i32 { return x * 10; });
    if (w[0] == 10 && w[1] == 20 && w[2] == 30 && w[3] == 40) { return 0; }
    return 1;
}
"""
    rp = td / "s8_reuse.wky"
    rp.write_text(reuse_ok)
    rexe = td / "s8_reuse_bin"
    assert subprocess.run([still, "-O2", "--no-vc-cache", "-o", str(rexe), str(rp)], capture_output=True).returncode == 0
    assert subprocess.run([str(rexe)]).returncode == 0
    print("  [ok] stage8 map_reuse in-place native run")

    expect_rc(still, td, "s8_reuse_notake.wky", reuse_ok.replace("take v", "v"),
              ["--no-vc-cache", "--check"], False, "take", "stage8 map_reuse without take rejected")
    expect_rc(still, td, "s8_reuse_layout.wky",
              "pub fn i32 main() { vec<i32> v = {1, 2}; auto w = map_reuse(take v, [](i32 x) -> u64 { return (u64)x; }); return 0; }\n",
              ["--no-vc-cache", "--check"], False, "layout", "stage8 map_reuse layout mismatch rejected")

    par_ok = """
pub fn i32 main() {
    [4]u64 xs = {1, 2, 3, 4};
    u64 s = xs |> par_fold((u64)0, [](u64 a, u64 b) -> u64 { return a +% b; });
    if (s == 10) { return 0; }
    return 1;
}
"""
    pfp = td / "s8_par.wky"
    pfp.write_text(par_ok)
    pfexe = td / "s8_par_bin"
    assert subprocess.run([still, "-O2", "--no-vc-cache", "-o", str(pfexe), str(pfp)], capture_output=True).returncode == 0
    assert subprocess.run([str(pfexe)]).returncode == 0
    print("  [ok] stage8 par_fold wrapping monoid native run")

    expect_rc(still, td, "s8_par_checked.wky", par_ok.replace("+%", "+"),
              ["--no-vc-cache", "--check"], False, "overflow", "stage8 par_fold checked + rejected")
    expect_rc(still, td, "s8_par_sub.wky", par_ok.replace("+%", "-"),
              ["--no-vc-cache", "--check"], False, "non-associative", "stage8 par_fold - rejected")
    expect_rc(still, td, "s8_par_fp.wky",
              "pub fn i32 main() { [2]f64 xs = {1.0, 2.0}; f64 s = xs |> par_fold(0.0, [](f64 a, f64 b) -> f64 { return a + b; }); return 0; }\n",
              ["--no-vc-cache", "--check"], False, "floating-point", "stage8 par_fold float rejected")
    expect_rc(still, td, "s8_par_id.wky", par_ok.replace("par_fold((u64)0", "par_fold((u64)1"),
              ["--no-vc-cache", "--check"], False, "identity", "stage8 par_fold wrong identity rejected")


def test_lex_nparam_and_lean_fallback(still: str, td: Path):
    # 1. 3-param and 4-param lexicographic @induction (unsigned + signed)
    lex_ok = """
spec fn math_int sum_to(math_int n) = n == 0 ? 0 : n + sum_to(n - 1);
@induction(a, b, c)
proof fn void lex3_comm(u64 a, u64 b, u64 c)
    ensures a + b + c == c + b + a
{}
@induction(a, b, c, d)
proof fn void lex4_signed(math_int a, math_int b, math_int c, math_int d)
    requires a >= 0 && b >= 0 && c >= 0 && d >= 0
    ensures sum_to(a) >= 0 && (a + b) + (c + d) >= 0
{}
"""
    expect_rc(still, td, "lex_nparam_ok.wky", lex_ok,
              ["--verify-all", "--no-vc-cache", "--check"], True, "", "3/4-param lex @induction ok")
    expect_rc(still, td, "lex_nparam_bad.wky",
              "@induction(a, b, c) proof fn void bad(u64 a, u64 b, u64 c) ensures a + b + c > 0 {}\n",
              ["--verify-all", "--no-vc-cache", "--check"], False, "counterexample", "3-param lex @induction bad rejected")
    expect_rc(still, td, "lex_nparam_dup.wky",
              "@induction(a, b, a) proof fn void dup(u64 a, u64 b) ensures a + b >= a {}\n",
              ["--verify-all", "--no-vc-cache", "--check"], False, "repeats", "3-param lex @induction dup rejected")
    expect_rc(still, td, "lex_nparam_signed_noreq.wky",
              "@induction(a, b, c) proof fn void noreq(math_int a, math_int b, math_int c) ensures a + b + c >= 0 {}\n",
              ["--verify-all", "--no-vc-cache", "--check"], False, "nonnegativity", "3-param signed lex requires nonneg")
    expect_rc(still, td, "lex_nparam_empty.wky",
              "@induction(a, , c) proof fn void emp(u64 a, u64 c) ensures a + c >= a {}\n",
              ["--verify-all", "--no-vc-cache", "--check"], False, "empty", "3-param lex empty param rejected")
    print("  [ok] arbitrary N-parameter lexicographic @induction (3/4-param + negatives)")

    # 2. Configurable Lean 4 fallback for nested recursion (off | auto | require)
    mc_src = """
spec fn math_int mc91(math_int n) = n > 100 ? n - 10 : mc91(mc91(n + 11));
@induction(n)
proof fn void mc91_prop(math_int n)
    requires n >= 0
    ensures mc91(n) >= 91
{}
"""
    expect_rc(still, td, "lf_off.wky", mc_src,
              ["--verify-all", "--no-vc-cache", "--check", "--lean-fallback=off"],
              False, "lean-fallback=auto", "nested rec rejected in --lean-fallback=off with hint")
    if shutil.which("lean"):
        lmc = td / "lmc"
        r_miss = expect_rc(still, td, "lf_miss.wky", mc_src,
                           ["--verify-all", "--no-vc-cache", "--check", "--lean-fallback=auto",
                            "--lean-model-cache", str(lmc)],
                           False, "routed to Lean 4", "nested rec auto emits model+stub and fails closed")
        assert lmc.is_dir() and any(lmc.glob("*.lean")) and any(lmc.glob("*.proof.stub.lean"))
        # Trivial `: True` proof rejected
        (td / "lf_triv.proof.lean").write_text("theorem mc91_prop_spec : True := by trivial\n")
        expect_rc(still, td, "lf_triv.wky", mc_src,
                  ["--verify-all", "--no-vc-cache", "--check", "--lean-fallback=auto",
                   "--lean-model-cache", str(lmc)],
                  False, "trivial", "trivial True Lean fallback proof rejected")
        # Banned `sorry` proof rejected
        (td / "lf_sorry.proof.lean").write_text(
            "def mc91_l (n : Int) : Int := if n > 100 then n - 10 else 91\n"
            "theorem mc91_prop_spec (n : Int) : mc91_l n ≥ 91 := by sorry\n"
        )
        expect_rc(still, td, "lf_sorry.wky", mc_src,
                  ["--verify-all", "--no-vc-cache", "--check", "--lean-fallback=auto",
                   "--lean-model-cache", str(lmc)],
                  False, "sorry", "sorry Lean fallback proof rejected")
        # Missing required theorem rejected
        (td / "lf_wrong.proof.lean").write_text(
            "def mc91_l (n : Int) : Int := if n > 100 then n - 10 else 91\n"
            "theorem unrelated_thm (n : Int) : mc91_l n ≥ 91 := by unfold mc91_l; split <;> omega\n"
        )
        expect_rc(still, td, "lf_wrong.wky", mc_src,
                  ["--verify-all", "--no-vc-cache", "--check", "--lean-fallback=auto",
                   "--lean-model-cache", str(lmc)],
                  False, "missing required theorem", "wrong theorem name rejected")
        # A proof about a different, nonrecursive function is insufficient,
        # even when the theorem name and the lower bound agree.
        (td / "lf_unrelated.proof.lean").write_text(
            "def mc91_l (n : Int) : Int := if n > 100 then n - 10 else 91\n"
            "theorem mc91_prop_spec (n : Int) : mc91_l n ≥ 91 := by unfold mc91_l; split <;> omega\n"
        )
        expect_rc(still, td, "lf_unrelated.wky", mc_src,
                  ["--verify-all", "--no-vc-cache", "--check", "--lean-fallback=auto",
                   "--lean-model-cache", str(lmc)],
                  False, "Type mismatch", "unrelated theorem with the correct name rejected")

        # Prove the actual recurrence, strict descent for both recursive calls,
        # and the Whisky postcondition. Exercise the generated stub verbatim.
        stub = next(lmc.glob("lf_miss_*.proof.stub.lean")).read_text()
        assert "∃ rank0" in stub and "f0 (f0" in stub
        valid_proof = (
            "def mc91_l (n : Int) : Int := if n > 100 then n - 10 else 91\n"
            + stub[stub.index("theorem mc91_prop_spec"):].replace("  sorry", """  refine ⟨mc91_l, fun n => (101 - n).toNat, ?_, ?_⟩
  · intro n
    simp only [mc91_l]
    by_cases h : n > 100
    · simp [h]
    · simp [h]
      split <;> (try simp) <;> omega
  · intro n _
    unfold mc91_l
    split <;> omega""")
        )
        (td / "lf_ok.proof.lean").write_text(valid_proof)
        r_cold = expect_rc(still, td, "lf_ok.wky", mc_src,
                           ["--verify-all", "--check", "--lean-fallback=auto",
                            "--vc-cache-dir", str(td / "vcc"), "--lean-model-cache", str(lmc)],
                           True, "checked", "nested rec Lean fallback valid proof (cold)")
        r_warm = expect_rc(still, td, "lf_ok.wky", mc_src,
                           ["--verify-all", "--check", "--lean-fallback=auto",
                            "--vc-cache-dir", str(td / "vcc"), "--lean-model-cache", str(lmc)],
                           True, "cache-hit", "nested rec Lean fallback valid proof (warm cache)")
        # `--lean-fallback=require` forces Lean even for non-nested @induction
        simple_ind = "@induction(n) proof fn void t(u64 n) ensures n + 0 == n {}\n"
        expect_rc(still, td, "lf_req_miss.wky", simple_ind,
                  ["--verify-all", "--no-vc-cache", "--check", "--lean-fallback=require",
                   "--lean-model-cache", str(lmc)],
                  False, "routed to Lean 4", "--lean-fallback=require fails closed without proof")
        (td / "lf_req_ok.proof.lean").write_text("theorem t_spec (n : Nat) : n + 0 = n := Nat.add_zero n\n")
        expect_rc(still, td, "lf_req_ok.wky", simple_ind,
                  ["--verify-all", "--no-vc-cache", "--check", "--lean-fallback=require",
                   "--lean-model-cache", str(lmc)],
                  True, "checked", "--lean-fallback=require passes with valid proof")
        flags = ["--verify-all", "--check", "--lean-fallback=require", "--lean-model-cache", str(lmc)]
        for evidence in ("checked", "cache-hit"):
            expect_rc(still, td, "lf_req_ok.wky", simple_ind, flags, True, evidence)
        for extra in ([], ["--no-vc-cache"]):
            expect_rc(still, td, "lf_req_ok.wky", simple_ind.replace("+ 0", "+ 1"),
                      flags + extra, False, "Type mismatch", "changed contract rejects stale proof")
        (td / "lf_req_ok.proof.lean").write_text(
            "theorem t_spec (n : Nat) (h : n = 0) : n = 0 := h\n")
        conditional = simple_ind.replace("ensures n + 0 == n", "requires n == 0 ensures n == 0")
        expect_rc(still, td, "lf_req_ok.wky", conditional, flags, True, "checked")
        expect_rc(still, td, "lf_req_ok.wky", conditional.replace("requires n == 0", "requires n == 1"),
                  flags, False, "Type mismatch", "changed precondition rejects stale proof")
        print("  [ok] --lean-fallback=off|auto|require (emit+stub, trivial/sorry/missing rejected, cold+warm cache)")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("still", nargs="?", default=str(ROOT / "build-cmake" / "still"))
    args = ap.parse_args()
    still = args.still
    with tempfile.TemporaryDirectory() as t:
        td = Path(t)
        print("Testing math fn, interproc inference, pipelines, induction, reuse & par_fold...")
        test_stage1_private_helpers(still, td)
        test_stage2_havoc_and_outcomes(still, td)
        test_stage3_loops_and_recursion(still, td)
        test_stage5_root_closure(still, td)
        test_stage6_math_fn(still, td)
        test_stage7_induction_and_pipelines(still, td)
        test_stage8_reuse_and_par_fold(still, td)
        test_lex_nparam_and_lean_fallback(still, td)
    print("All math_fn_and_infer checks passed.")


if __name__ == "__main__":
    main()
