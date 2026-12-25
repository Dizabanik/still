#!/usr/bin/env python3
"""Priority 4.6 / Phase 3 DX suite.

Covers:
  1. Refinement types (`type Price = u64 where it > 0;`): enforced at init,
     assignment, call arg, and return; arithmetic decays to base type requiring
     re-proof; VC cache invalidated when the refinement predicate changes.
  2. Automatic checked unit-accumulator inference (`for (u64 i = 0; i < n; i += 1) { acc += 1; }`)
     proving `result == n` without manual loop invariant + `--explain-facts` provenance
     + overflow rejection on small accumulator.
  3. Guarded indexing and arithmetic inference in BOTH `contract_check` and `Vir`.
  4. Versioned contract migration (`@contract_v2` opt-in; legacy semantics never
     silently reinterpreted; `--migrate-contracts` rewrites legacy `post(x)` / `x` cleanly).
  5. Instantiated generic verification controls (each concrete instantiation verified
     independently under `--verify-all`; `incomplete_generic_coverage=true`).
"""

import json
import os
import re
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


def test_refinement_types(td: Path):
    ok_src = """
type Price = u64 where it > 0;

@no_abort
@ensures(ret > 0)
pub fn u64 charge(Price p) {
    u64 raw = p;
    return raw;
}

@no_abort
pub fn Price make_one() {
    Price p = 1;
    return p;
}

@no_abort
@requires(a < 1000 && b < 1000 && a + b > 0)
pub fn Price add_price(Price a, Price b) {
    Price sum = a + b;
    return sum;
}
"""
    r = run_still(td, "ref_ok.wky", ok_src, ["--verify-contracts", "--no-vc-cache"])
    assert r.returncode == 0, (r.stdout, r.stderr)

    # Negative: zero init, unproved call arg, zero return, arithmetic decay without re-proof
    for label, src in [
        ("ref_init0", "type Price = u64 where it > 0;\n@no_abort\npub fn u64 f() { Price p = 0; return p; }\n"),
        ("ref_ret0", "type Price = u64 where it > 0;\n@no_abort\npub fn Price f(u64 x) { return x; }\n"),
        ("ref_arg", "type Price = u64 where it > 0;\n@no_abort\nfn u64 take_p(Price p) { return p; }\n@no_abort\npub fn u64 f(u64 x) { return take_p(x); }\n"),
        ("ref_arith_decay", "type Price = u64 where it > 0;\n@no_abort\n@requires(a >= b)\npub fn Price f(Price a, Price b) { return a - b; }\n"),
    ]:
        rb = run_still(td, f"{label}.wky", src, ["--verify-contracts", "--no-vc-cache"])
        assert rb.returncode != 0 and "refinement" in rb.stderr, (label, rb.stdout, rb.stderr)

    # Cache invalidation when `where` predicate changes!
    cdir = td / "ref_cache"
    base = "type Price = u64 where it > 0;\n@no_abort\npub fn Price f() { Price p = 5; return p; }\n"
    tighter = "type Price = u64 where it > 10;\n@no_abort\npub fn Price f() { Price p = 5; return p; }\n"
    r1 = run_still(td, "rc.wky", base, ["--verify-contracts", "--vc-cache-dir", str(cdir)])
    assert r1.returncode == 0, (r1.stdout, r1.stderr)
    r2 = run_still(td, "rc.wky", tighter, ["--verify-contracts", "--vc-cache-dir", str(cdir)])
    assert r2.returncode != 0 and "refinement" in r2.stderr, (r2.stdout, r2.stderr)
    print("  [ok] refinement types (init/assign/call/return, arithmetic decay, VC cache invalidation)")


def test_refinement_runtime_checks(td: Path):
    def fn_body(ir: str, fname: str) -> str:
        m = re.search(rf"define[^\n]*@{re.escape(fname)}[^\n]*\{{", ir)
        assert m, (fname, ir)
        end = ir.find("\n}\n", m.start())
        return ir[m.start():end]

    # 1. Valid runtime execution at -O0 and -O3
    ok_src = """
type Price = u64 where it > 0 && it < 1000;
fn Price priv_id(Price p) { return p; }
pub fn Price bump_price(Price p) {
    Price q = p + 1;
    return priv_id(q);
}
pub fn i32 main() {
    Price p = 42;
    Price r = bump_price(p);
    println("{r}");
    return 0;
}
"""
    okp = td / "rt_ok.wky"
    okp.write_text(ok_src)
    for opt in ["-O0", "-O3"]:
        exe = td / f"rt_ok_{opt[1:]}"
        rc = subprocess.run([str(STILL), opt, "-o", str(exe), str(okp)], capture_output=True, text=True, env=ENV)
        assert rc.returncode == 0, (opt, rc.stdout, rc.stderr)
        rr = subprocess.run([str(exe)], capture_output=True, text=True)
        assert rr.returncode == 0 and rr.stdout.strip() == "43", (opt, rr.returncode, rr.stdout, rr.stderr)

    # 2. Deterministic runtime traps in unverified builds at -O0 and -O3
    traps = {
        "rt_bad_loc": "type Price = u64 where it > 0;\npub fn i32 main() { Price a = 0; println(\"{a}\"); return 0; }\n",
        "rt_bad_arg": "type Price = u64 where it > 0;\npub fn Price id_p(Price p) { return p; }\npub fn i32 main() { u64 z = 0; Price r = id_p(z); println(\"{r}\"); return 0; }\n",
        "rt_bad_ret": "type Price = u64 where it > 0;\npub fn Price mk() { return 0; }\npub fn i32 main() { Price r = mk(); println(\"{r}\"); return 0; }\n",
        "rt_bad_compound": "type Price = u64 where it > 0 && it < 100;\npub fn Price id_p(Price p) { return p; }\npub fn i32 main() { u64 x = 150; Price r = id_p(x); println(\"{r}\"); return 0; }\n",
        "rt_bad_mut_call": "type Price = u64 where it > 0;\nfn void corrupt(mut u64 x) { x = 0; }\npub fn i32 main() { Price p = 5; corrupt(mut p); println(\"{p}\"); return 0; }\n",
    }
    for name, src in traps.items():
        p = td / f"{name}.wky"
        p.write_text(src)
        for opt in ["-O0", "-O3"]:
            exe = td / f"{name}_{opt[1:]}"
            rc = subprocess.run([str(STILL), opt, "-o", str(exe), str(p)], capture_output=True, text=True, env=ENV)
            assert rc.returncode == 0, (name, opt, rc.stdout, rc.stderr)
            rr = subprocess.run([str(exe)], capture_output=True, text=True)
            assert rr.returncode != 0 and "refinement predicate violated" in rr.stderr, (name, opt, rr.returncode, rr.stdout, rr.stderr)

    # 3. Proof-gated elision at -O0: private verified helper elides ref_fail; pub and --draft keep it
    elide_src = """
type Price = u64 where it > 0;
@no_abort
fn Price priv_id(Price p) { return p; }
@no_abort
pub fn Price pub_id(Price p) { return priv_id(p); }
"""
    es = td / "rt_elide.wky"
    es.write_text(elide_src)
    v_ll, d_ll = td / "rt_v.ll", td / "rt_d.ll"
    rv = subprocess.run([str(STILL), "-O0", "--verify-contracts", "--no-vc-cache", "--emit-mir-ir", str(v_ll), str(es)], capture_output=True, text=True, env=ENV)
    assert rv.returncode == 0, (rv.stdout, rv.stderr)
    rd = subprocess.run([str(STILL), "-O0", "--draft", "--emit-mir-ir", str(d_ll), str(es)], capture_output=True, text=True, env=ENV)
    assert rd.returncode == 0, (rd.stdout, rd.stderr)
    assert "ref_fail" not in fn_body(v_ll.read_text(), "priv_id")
    assert "ref_fail" in fn_body(v_ll.read_text(), "pub_id")
    assert "ref_fail" in fn_body(d_ll.read_text(), "priv_id")

    # 4. @draft sibling keeps entry ref_fail in private verified helper; @draft callee NOT trusted
    draft_sib = """
type Price = u64 where it > 0;
@no_abort
fn Price priv_id(Price p) { return p; }
@draft
pub fn Price bad_caller(u64 x) { return priv_id(x); }
"""
    ds = td / "rt_draft_sib.wky"
    ds.write_text(draft_sib)
    dc_ll = td / "rt_dc.ll"
    rdc = subprocess.run([str(STILL), "-O0", "--verify-contracts", "--no-vc-cache", "--emit-mir-ir", str(dc_ll), str(ds)], capture_output=True, text=True, env=ENV)
    assert rdc.returncode == 0, (rdc.stdout, rdc.stderr)
    assert "ref_fail" in fn_body(dc_ll.read_text(), "priv_id")

    draft_ret = """
type Price = u64 where it > 0;
@draft
fn Price bad_mk() { return 0; }
@ensures(ret > 0)
pub fn u64 caller() { Price p = bad_mk(); return p; }
"""
    rdr = run_still(td, "rt_draft_ret.wky", draft_ret, ["--verify-contracts", "--no-vc-cache"])
    assert rdr.returncode != 0, (rdr.stdout, rdr.stderr)

    # 5. Callee mut refinement propagation + Vir parity
    mut_ok = """
type Price = u64 where it > 0;
@no_abort
fn void bump(mut Price p) {
    if (p < 1000) { p = p + 1; }
}
@no_abort
@ensures(ret > 0)
pub fn u64 caller(Price x) {
    Price p = x;
    bump(mut p);
    return p;
}
"""
    rmo = run_still(td, "rt_mut_ok.wky", mut_ok, ["--verify-contracts", "--no-vc-cache"])
    assert rmo.returncode == 0, (rmo.stdout, rmo.stderr)
    if HAS_STRICT:
        rvir = run_still(td, "rt_elide.wky", elide_src, ["--vir-check"])
        assert rvir.returncode == 0 and "vir: PASS" in rvir.stdout, (rvir.stdout, rvir.stderr)
        rvir_dr = run_still(td, "rt_draft_ret.wky", draft_ret, ["--vir-check"])
        assert rvir_dr.returncode != 0, (rvir_dr.stdout, rvir_dr.stderr)
        rvir_mo = run_still(td, "rt_mut_ok.wky", mut_ok, ["--vir-check"])
        assert rvir_mo.returncode == 0 and "vir: PASS" in rvir_mo.stdout, (rvir_mo.stdout, rvir_mo.stderr)

    # 6. Verified public function still traps invalid external C callers
    if shutil.which("cc"):
        ep = td / "rt_ext_pub.wky"
        ep.write_text("type Price = u64 where it > 0;\n@no_abort\npub fn Price pub_id(Price p) { return p; }\n")
        obj = td / "rt_ext_pub.o"
        assert subprocess.run([str(STILL), "--verify-contracts", "--no-vc-cache", "-O2", "-c", "-o", str(obj), str(ep)],
                              capture_output=True, text=True, env=ENV).returncode == 0
        c_bad = td / "rt_c_bad.c"
        c_bad.write_text("#include <stdint.h>\nextern uint64_t pub_id(uint64_t);\nint main(void){ return (int)pub_id(0); }\n")
        exe_bad = td / "rt_c_bad"
        assert subprocess.run(["cc", str(c_bad), str(obj), "-o", str(exe_bad)], capture_output=True).returncode == 0
        rb = subprocess.run([str(exe_bad)], capture_output=True, text=True)
        assert rb.returncode != 0 and "refinement predicate violated" in rb.stderr, (rb.returncode, rb.stdout, rb.stderr)
        c_ok = td / "rt_c_ok.c"
        c_ok.write_text("#include <stdint.h>\nextern uint64_t pub_id(uint64_t);\nint main(void){ return pub_id(7) == 7 ? 0 : 1; }\n")
        exe_ok = td / "rt_c_ok"
        assert subprocess.run(["cc", str(c_ok), str(obj), "-o", str(exe_ok)], capture_output=True).returncode == 0
        assert subprocess.run([str(exe_ok)], capture_output=True).returncode == 0

    print("  [ok] refinement runtime checks (traps at -O0/-O3, elision, @draft isolation, callee ret/mut prop, C caller)")


def test_accumulator_inference(td: Path):
    acc_ok = """
@total
@no_abort
@ensures(result == n)
pub fn u64 count_to(u64 n) {
    u64 acc = 0;
    for (u64 i = 0; i < n; i += 1) {
        acc += 1;
    }
    return acc;
}
"""
    r = run_still(td, "acc_ok.wky", acc_ok, ["--verify-contracts", "--no-vc-cache", "--explain-facts"])
    assert r.returncode == 0 and "loop-accumulator inference" in r.stdout, (r.stdout, r.stderr)

    # Overflowing accumulator (starts at 10, n unrestricted -> 10 + n wraps u64!) MUST fail
    acc_ovf = """
@total
@no_abort
pub fn u64 count_ovf(u64 n) {
    u64 acc = 10;
    for (u64 i = 0; i < n; i += 1) {
        acc += 1;
    }
    return acc;
}
"""
    r_ovf = run_still(td, "acc_ovf.wky", acc_ovf, ["--verify-contracts", "--no-vc-cache"])
    assert r_ovf.returncode != 0 and "overflow" in r_ovf.stderr, (r_ovf.stdout, r_ovf.stderr)

    # Generalized DAG inference: multi-acc + arbitrary step/delta, <=, mixed width,
    # conditional `if` (count_even), diamond `if/else`, countdown `>`/`>=`, and early `break`.
    gen_cases = [
        ("acc_multi_a.wky", "@total @no_abort @ensures(result == 15)\npub fn u64 f() { u64 a = 0; u64 b = 10; for (u64 i = 0; i < 10; i += 2) { a += 3; b -= 1; } return a; }\n", True),
        ("acc_multi_b.wky", "@total @no_abort @ensures(result == 5)\npub fn u64 f() { u64 a = 0; u64 b = 10; for (u64 i = 0; i < 10; i += 2) { a += 3; b -= 1; } return b; }\n", True),
        ("acc_le.wky", "@total @no_abort @ensures(result == 6)\npub fn u64 f() { u64 a = 0; for (u64 i = 0; i <= 5; i += 1) { a += 1; } return a; }\n", True),
        ("acc_mix_ok.wky", "@total @no_abort @requires(n <= 200) @ensures(result == n)\npub fn u64 f(u64 n) { u8 acc = 0; for (u64 i = 0; i < n; i += 1) { acc += 1; } return (u64)acc; }\n", True),
        ("acc_mix_bad.wky", "@total @no_abort\npub fn u8 f(u64 n) { u8 acc = 0; for (u64 i = 0; i < n; i += 1) { acc += 1; } return acc; }\n", False),
        ("acc_if_ok.wky", "@total @no_abort @ensures(result <= n)\npub fn u64 f(u64 n) { u64 hits = 0; for (u64 i = 0; i < n; i += 1) { if ((i & 1) == 0) { hits += 1; } } return hits; }\n", True),
        ("acc_if_bad.wky", "@total @no_abort @ensures(result == n)\npub fn u64 f(u64 n) { u64 hits = 0; for (u64 i = 0; i < n; i += 1) { if ((i & 1) == 0) { hits += 1; } } return hits; }\n", False),
        ("acc_diamond.wky", "@total @no_abort @ensures(result == n)\npub fn u64 f(u64 n) { u64 a = 0; for (u64 i = 0; i < n; i += 1) { if ((i & 1) == 0) { a += 1; } else { a += 1; } } return a; }\n", True),
        ("acc_cd_gt.wky", "@total @no_abort @ensures(result == 20)\npub fn i32 f() { i32 acc = 0; for (i32 i = 10; i > 0; i -= 1) { acc += 2; } return acc; }\n", True),
        ("acc_cd_ge.wky", "@total @no_abort @ensures(result == 6)\npub fn i32 f() { i32 acc = 0; for (i32 i = 5; i >= 0; i -= 1) { acc += 1; } return acc; }\n", True),
        ("acc_brk_ok.wky", "@total @no_abort @ensures(result <= n)\npub fn u64 f(u64 n) { u64 acc = 0; for (u64 i = 0; i < n; i += 1) { if (i == 5) { break; } acc += 1; } return acc; }\n", True),
        ("acc_brk_bad.wky", "@total @no_abort @ensures(result == n)\npub fn u64 f(u64 n) { u64 acc = 0; for (u64 i = 0; i < n; i += 1) { if (i == 5) { break; } acc += 1; } return acc; }\n", False),
    ]
    for name, src, expect_ok in gen_cases:
        rg = run_still(td, name, src, ["--verify-contracts", "--no-vc-cache"])
        assert (rg.returncode == 0) == expect_ok, (name, expect_ok, rg.returncode, rg.stdout, rg.stderr)

    print("  [ok] automatic checked loop-accumulator inference (generalized DAG) + --explain-facts + overflow rejection")


def test_guarded_inference_both_verifiers(td: Path):
    src = """
@no_abort
pub fn u32 guarded_add(u32 a, u32 b) {
    if (b > 4294967295 - a) { return 0; }
    return a + b;
}
@no_abort
pub fn u32 guarded_div(u32 a, u32 d) {
    if (d == 0) { return 0; }
    return a / d;
}
@no_abort
pub fn i32 guarded_idx([4]i32 a, u64 i) {
    if (i >= 4) { return 0; }
    return a[i];
}
"""
    rc = run_still(td, "grd.wky", src, ["--verify-contracts", "--no-vc-cache"])
    assert rc.returncode == 0, (rc.stdout, rc.stderr)
    if HAS_STRICT:
        rv = run_still(td, "grd.wky", src, ["--vir-check"])
        assert rv.returncode == 0 and "vir: PASS" in rv.stdout, (rv.stdout, rv.stderr)
    print("  [ok] guarded indexing & arithmetic inference in both contract_check and Vir")


def test_contract_v2_and_migration(td: Path):
    # Legacy semantics preserved: bare `x` in @ensures means ENTRY value, NOT exit value!
    legacy_src = """
@no_abort
@requires(x < 100)
@ensures(post(x) == x + 1)
pub fn void bump(mut u32 x) {
    x = x + 1;
}
"""
    rl = run_still(td, "v2_leg.wky", legacy_src, ["--verify-contracts", "--no-vc-cache"])
    assert rl.returncode == 0, (rl.stdout, rl.stderr)

    # Without @contract_v2, `ensures x == old(x) + 1` MUST FAIL (never silently reinterpreted!)
    v2_no_attr = """
@no_abort
@requires(x < 100)
@ensures(x == old(x) + 1)
pub fn void bump(mut u32 x) {
    x = x + 1;
}
"""
    rna = run_still(td, "v2_noattr.wky", v2_no_attr, ["--verify-contracts", "--no-vc-cache"])
    assert rna.returncode != 0, (rna.stdout, rna.stderr)

    # With explicit `@contract_v2`, `ensures x == old(x) + 1` PASSES!
    v2_ok = "@contract_v2\n" + v2_no_attr
    rv2 = run_still(td, "v2_ok.wky", v2_ok, ["--verify-contracts", "--no-vc-cache"])
    assert rv2.returncode == 0, (rv2.stdout, rv2.stderr)

    # `--migrate-contracts` rewrites legacy_src to explicit @contract_v2 and migrated source verifies!
    rm = run_still(td, "v2_mig.wky", legacy_src, ["--migrate-contracts"])
    assert rm.returncode == 0, (rm.stdout, rm.stderr)
    assert "@contract_v2" in rm.stdout and "@ensures(x == old(x) + 1)" in rm.stdout, rm.stdout
    rm_v = run_still(td, "v2_migrated.wky", rm.stdout, ["--verify-contracts", "--no-vc-cache"])
    assert rm_v.returncode == 0, (rm_v.stdout, rm_v.stderr)
    # Confirm input file was NOT modified in place
    assert "@contract_v2" not in (td / "v2_mig.wky").read_text()
    print("  [ok] @contract_v2 opt-in semantics + non-destructive --migrate-contracts")


def test_generic_instantiation_controls(td: Path):
    # Safe instantiation passes AND reports incomplete_generic_coverage=true
    gen_ok = """
fn generic(T) T id_g(T x) { return x; }
pub fn u32 use_u32(u32 a) { return id_g(a); }
pub fn u8 use_u8(u8 b) { return id_g(b); }
"""
    ro = run_still(td, "gen_ok.wky", gen_ok, ["--verify-all", "--no-vc-cache", "--diag-json"])
    assert ro.returncode == 0, (ro.stdout, ro.stderr)
    inv = json.loads(ro.stdout)
    assert inv["generic_func_templates"] >= 1 and inv["incomplete_generic_coverage"] is True, inv

    # Overflowing instantiation fails independently under --verify-all
    gen_bad = """
fn generic(T) T inc_g(T x) { return x + 1; }
pub fn u8 use_u8(u8 b) { return inc_g(b); }
"""
    rb = run_still(td, "gen_bad.wky", gen_bad, ["--verify-all", "--no-vc-cache"])
    assert rb.returncode != 0 and ("overflow" in rb.stderr or "checked numeric conversion" in rb.stderr), (rb.stdout, rb.stderr)
    print("  [ok] instantiated generic verification controls + incomplete_generic_coverage")


def main():
    print("Running Phase 3 DX suite...")
    with tempfile.TemporaryDirectory(prefix="wky-p3dx-") as d:
        td = Path(d)
        test_refinement_types(td)
        test_refinement_runtime_checks(td)
        test_accumulator_inference(td)
        test_guarded_inference_both_verifiers(td)
        test_contract_v2_and_migration(td)
        test_generic_instantiation_controls(td)
    print("Phase 3 DX tests PASSED!")


if __name__ == "__main__":
    main()
