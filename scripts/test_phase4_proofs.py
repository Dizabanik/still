#!/usr/bin/env python3
"""Phase 4 — MIR Proof Coverage, Reusable Versioned Lemmas, and Exit-Gate Suite.

Covers all Phase 4 exit gates from WHISKY_PLAN.md:
  1. Bounded Stack push appends without destroying prefix (Rep A ascending & Rep B reversed),
     client proof preserved across private representation swap, broken prefix zeroing rejected.
  2. In-place 4-element sort proves sortedness AND exact multiset count preservation for arbitrary
     symbolic probe, broken overwrite sort rejected.
  3. Fixed-capacity Map & Set update/insert preserve unrelated keys/elements, clobber rejected.
  4. Failure satisfies declared frame (@strong_fault_rollback + @ensures_ok + @ensures_err +
     errdefer on struct with array field), unrolled-back array mutation rejected.
  5. @proof_only erasable modules emit 0 object symbols; runtime/extern/global forbidden inside
     @proof_only; @lemma_version restricted to proof/spec/@lemma and SemVer-enforced by delta_check.
  6. Lean 4 WhiskyVir (SoundnessM0..M3) + WhiskyProof build cleanly (0 warnings) and an
     elaborated Environment axiom audit proves every theorem uses only
     {propext, Classical.choice, Quot.sound}.
"""

import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
STILL = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT / "build-cmake" / "still"
FIX = ROOT / "tests" / "lib" / "phase4_proof"


def build_env():
    env = os.environ.copy()
    extra = [
        str(ROOT / "third_party" / "cvc5-bin" / "cvc5-macOS-arm64-static" / "bin"),
        str(ROOT / "third_party" / "cvc5-bin" / "cvc5-Linux-x86_64-static" / "bin"),
        str(ROOT / "third_party" / "ethos-bin"),
        "/opt/homebrew/opt/llvm/bin",
        str(Path.home() / ".elan" / "bin"),
    ]
    env["PATH"] = ":".join([p for p in extra if Path(p).is_dir()] + [env.get("PATH", "")])
    cpc = ROOT / "third_party" / "cvc5" / "proofs" / "eo" / "cpc" / "Cpc.eo"
    if cpc.is_file():
        env["WKY_ETHOS_CPC_SIG"] = str(cpc)
    return env


ENV = build_env()
HAS_STRICT = bool(shutil.which("cvc5", path=ENV["PATH"]) and shutil.which("ethos", path=ENV["PATH"]))


def run_still(args: list[str], cwd: Path | None = None):
    return subprocess.run(
        [str(STILL)] + args,
        cwd=str(cwd) if cwd else None,
        capture_output=True,
        text=True,
        env=ENV,
    )


def verify_and_run(td: Path, wky: Path, driver_src: str, expected_out: str):
    flags = ["--verify-contracts", "--no-vc-cache"]
    if HAS_STRICT:
        flags.append("--strict-cert")
    rv = run_still(flags + [str(wky)])
    assert rv.returncode == 0, f"verify failed for {wky.name}:\nSTDOUT:\n{rv.stdout}\nSTDERR:\n{rv.stderr}"
    drv = td / f"{wky.stem}_drv.wky"
    drv.write_text(wky.read_text() + "\n" + driver_src)
    bin_path = td / wky.stem
    rb = run_still([str(drv), "-o", str(bin_path)])
    assert rb.returncode == 0, f"compile failed for {wky.name}:\nSTDOUT:\n{rb.stdout}\nSTDERR:\n{rb.stderr}"
    rr = subprocess.run([str(bin_path)], capture_output=True, text=True, env=ENV)
    assert rr.returncode == 0, f"run failed for {wky.name}: rc={rr.returncode} stderr={rr.stderr}"
    assert rr.stdout == expected_out, f"bad output for {wky.name}: got {rr.stdout!r}, expected {expected_out!r}"


def verify_must_fail(wky: Path, substr: str | None = None):
    flags = ["--verify-contracts", "--no-vc-cache"]
    if HAS_STRICT:
        flags.append("--strict-cert")
    rv = run_still(flags + [str(wky)])
    assert rv.returncode != 0, f"expected failure for {wky.name} but passed!\n{rv.stdout}\n{rv.stderr}"
    if substr:
        assert substr in (rv.stdout + rv.stderr), (
            f"expected {substr!r} in failure for {wky.name}:\nSTDOUT:\n{rv.stdout}\nSTDERR:\n{rv.stderr}"
        )


def test_stack_and_rep_swap(td: Path):
    drv_a = """
pub fn i32 main() {
    Stack s = Stack { items: {0, 0, 0, 0, 0, 0, 0, 0}, len: 0 };
    s.items[0] = 10;
    s.len = 1;
    i32 v = client_push_and_read(mut s, 42, 0);
    i32 p0 = stack_get(s, 0);
    println("{p0} {v} {s.len}");
    return 0;
}
"""
    drv_b = """
pub fn i32 main() {
    Stack s = Stack { items: {0, 0, 0, 0, 0, 0, 0, 0}, len: 0 };
    s.items[7] = 10;
    s.len = 1;
    i32 v = client_push_and_read(mut s, 42, 0);
    i32 p0 = stack_get(s, 0);
    println("{p0} {v} {s.len}");
    return 0;
}
"""
    verify_and_run(td, FIX / "stack_rep_a.wky", drv_a, "10 42 2\n")
    verify_and_run(td, FIX / "stack_rep_b.wky", drv_b, "10 42 2\n")
    verify_must_fail(FIX / "stack_push_bad.wky", "postcondition")

    # Verify private-representation swap preserves public boundary client contract:
    # Rep A stores ascending items[i]; Rep B stores reversed items[7 - i];
    # swapping the internal implementation behind an unchanged public Stack API
    # preserves client_push_and_read's proof and passes --anchor-base.
    client_a = (FIX / "stack_rep_a.wky").read_text()
    client_b = (FIX / "stack_rep_b.wky").read_text()
    # Confirm identical client_push_and_read signature and contract across both representations
    sig_re = re.compile(r"@boundary(?:(?!@boundary).)*?pub fn i32 client_push_and_read\(.*?\}", re.S)
    ma = sig_re.search(client_a)
    mb = sig_re.search(client_b)
    assert ma and mb and ma.group(0) == mb.group(0), "client contract/body must match identically across Rep A and Rep B"

    # Also test --anchor-base when swapping a purely internal storage helper inside one module
    # while keeping public boundary spec identical.
    mod_a = td / "stack_mod_a.wky"
    mod_b = td / "stack_mod_b.wky"
    mod_a.write_text("""
@inv(len <= 8)
struct Stack { [8]i32 items; u64 len; }
@boundary
@no_abort
@requires(s.len < 8)
@ensures(post(s).len == s.len + 1)
pub fn void push_count(mut Stack s, i32 x) {
    s.items[s.len] = x;
    s.len = s.len + 1;
}
""")
    mod_b.write_text("""
@inv(len <= 8)
struct Stack { [8]i32 items; u64 len; }
@boundary
@no_abort
@requires(s.len < 8)
@ensures(post(s).len == s.len + 1)
pub fn void push_count(mut Stack s, i32 x) {
    s.items[7 - s.len] = x;
    s.len = s.len + 1;
}
""")
    rd = run_still(["--anchor-base", str(mod_a), str(mod_b)])
    assert rd.returncode == 0, f"anchor-base rep swap failed:\n{rd.stdout}\n{rd.stderr}"
    print("  [ok] stack push/prefix (Rep A ascending, Rep B reversed, bad zeroing rejected, client & anchor preserved)")


def test_sort_multiset(td: Path):
    drv = """
pub fn i32 main() {
    [4]i32 a = {7, -3, 7, 2};
    sort4_multiset(mut a, 7);
    println("{a[0]} {a[1]} {a[2]} {a[3]}");
    return 0;
}
"""
    verify_and_run(td, FIX / "sort_multiset.wky", drv, "-3 2 7 7\n")
    verify_must_fail(FIX / "sort_overwrite_bad.wky", "postcondition")
    print("  [ok] sort4 sortedness + exact multiset preservation (overwrite bug rejected)")


def test_map_and_set(td: Path):
    drv_m = """
pub fn i32 main() {
    SmallMap m = SmallMap { keys: {0, 0, 0, 0}, vals: {0, 0, 0, 0}, present: {false, false, false, false} };
    map_put(mut m, 10, 100, 20);
    map_put(mut m, 20, 200, 10);
    map_put(mut m, 10, 111, 20);
    i32 v10 = (m.present[0] && m.keys[0] == 10) ? m.vals[0] : -1;
    i32 v20 = (m.present[1] && m.keys[1] == 20) ? m.vals[1] : -1;
    println("{v10} {v20}");
    return 0;
}
"""
    verify_and_run(td, FIX / "map_set_model.wky", drv_m, "111 200\n")
    verify_must_fail(FIX / "map_clobber_bad.wky", "postcondition")

    # SmallSet insertion preserves unrelated elements and tracks exact cardinality
    set_ok = td / "small_set_ok.wky"
    set_ok.write_text("""
struct SmallSet { [4]i32 elems; [4]bool used; }
spec fn i32 ind(bool c) { return c ? 1 : 0; }
spec fn i32 set_count(SmallSet s) {
    return ind(s.used[0]) + ind(s.used[1]) + ind(s.used[2]) + ind(s.used[3]);
}
spec fn bool set_has(SmallSet s, i32 v) {
    return (s.used[0] && s.elems[0] == v) || (s.used[1] && s.elems[1] == v) ||
           (s.used[2] && s.elems[2] == v) || (s.used[3] && s.elems[3] == v);
}
spec fn i32 set_insert_delta(SmallSet s, i32 x) {
    return set_has(s, x) ? 0 : 1;
}
@boundary
@no_abort
@requires(other != x && (set_count(s) < 4 || set_has(s, x)))
@ensures(set_has(post(s), x) && set_has(post(s), other) == set_has(s, other) && set_count(post(s)) == set_count(s) + set_insert_delta(s, x))
pub fn void set_insert(mut SmallSet s, i32 x, i32 other) {
    if ((s.used[0] && s.elems[0] == x) || (s.used[1] && s.elems[1] == x) ||
        (s.used[2] && s.elems[2] == x) || (s.used[3] && s.elems[3] == x)) { return; }
    if (!s.used[0]) { s.elems[0] = x; s.used[0] = true; return; }
    if (!s.used[1]) { s.elems[1] = x; s.used[1] = true; return; }
    if (!s.used[2]) { s.elems[2] = x; s.used[2] = true; return; }
    s.elems[3] = x; s.used[3] = true;
}
""")
    drv_s = """
pub fn i32 main() {
    SmallSet s = SmallSet { elems: {0, 0, 0, 0}, used: {false, false, false, false} };
    set_insert(mut s, 5, 9);
    set_insert(mut s, 9, 5);
    println("{s.elems[0]} {s.elems[1]}");
    return 0;
}
"""
    verify_and_run(td, set_ok, drv_s, "5 9\n")

    set_bad = td / "small_set_bad.wky"
    set_bad.write_text("""
struct SmallSet { [4]i32 elems; [4]bool used; }
spec fn bool set_has(SmallSet s, i32 v) {
    return (s.used[0] && s.elems[0] == v) || (s.used[1] && s.elems[1] == v) ||
           (s.used[2] && s.elems[2] == v) || (s.used[3] && s.elems[3] == v);
}
@boundary
@no_abort
@requires(other != x && (!s.used[0] || !s.used[1] || !s.used[2] || !s.used[3] || set_has(s, x)))
@ensures(set_has(post(s), x) && set_has(post(s), other) == set_has(s, other))
pub fn void set_insert_bad(mut SmallSet s, i32 x, i32 other) {
    s.elems[0] = x; s.used[0] = true;
}
""")
    verify_must_fail(set_bad, "postcondition")
    print("  [ok] SmallMap & SmallSet frame preservation (clobber bugs rejected)")


def test_account_rollback(td: Path):
    drv = """
pub fn i32 main() {
    Account a = Account { balance: 100, tx_count: 0, log: {9, 9, 9, 9} };
    i32 r_fail = account_withdraw(mut a, 150);
    i32 b1 = a.balance;
    i32 t1 = a.tx_count;
    i32 l0 = a.log[0];
    i32 r_ok = -1;
    if (a.balance >= 0 && a.tx_count >= 0 && a.tx_count < 4) {
        r_ok = account_withdraw(mut a, 40);
    }
    println("{r_fail} {b1} {t1} {l0} {r_ok} {a.balance} {a.tx_count} {a.log[0]}");
    return 0;
}
"""
    verify_and_run(td, FIX / "account_rollback.wky", drv, "1 100 0 9 0 60 1 40\n")
    verify_must_fail(FIX / "account_bad_err.wky", "rollback")
    print("  [ok] @strong_fault_rollback + @ensures_ok/@ensures_err + errdefer on struct with array field")


def test_proof_only_and_lemma_version(td: Path):
    lem = FIX / "arith_lemmas.wky"
    flags = ["--verify-contracts", "--no-vc-cache"]
    if HAS_STRICT:
        flags.append("--strict-cert")
    rv = run_still(flags + [str(lem)])
    assert rv.returncode == 0, (rv.stdout, rv.stderr)

    # Erasure check: object emitted from @proof_only module must have 0 runtime/exported/undefined symbols
    # (macOS Mach-O emits a single local section placeholder `t ltmp0` for empty objects).
    obj = td / "arith_lemmas.o"
    ro = run_still(["--emit-mir-obj", str(obj), str(lem)])
    assert ro.returncode == 0, (ro.stdout, ro.stderr)
    nm = subprocess.run(["nm", str(obj)], capture_output=True, text=True)
    assert nm.returncode == 0, nm.stderr
    real_syms = [
        ln for ln in nm.stdout.splitlines()
        if ln.strip() and not re.fullmatch(r"[0-9a-fA-F]+\s+t\s+ltmp\d+", ln.strip())
    ]
    assert len(real_syms) == 0, f"@proof_only object leaked runtime symbols:\n{nm.stdout}"

    # Negative hygiene checks
    neg_cases = [
        ("po_runtime_fn", "@proof_only;\npub fn i32 bad() { return 1; }\n", "@proof_only"),
        ("po_extern_fn", "@proof_only;\nextern fn void ext();\n", "@proof_only"),
        ("po_global", "@proof_only;\nu32 g = 0;\n", "@proof_only"),
        ("lver_runtime", '@lemma_version("1.0.0")\npub fn i32 bad() { return 1; }\n', "@lemma_version"),
        ("lver_bad_fmt", '@proof_only;\n@lemma_version("1.0")\nproof fn void bad() {}\n', "SemVer"),
    ]
    for name, src, expected in neg_cases:
        p = td / f"{name}.wky"
        p.write_text(src)
        rn = run_still(["--check-mir", str(p)])
        assert rn.returncode != 0 and expected in (rn.stdout + rn.stderr), (name, rn.stdout, rn.stderr)

    # SemVer delta_check enforcement on @lemma_version
    base = lem
    same_ok = td / "lem_same.wky"
    same_ok.write_text(lem.read_text())
    assert run_still(["--anchor-base", str(base), str(same_ok)]).returncode == 0

    minor_ok = td / "lem_minor.wky"
    minor_ok.write_text(lem.read_text().replace('lemma_version("1.0.0")\nproof fn void lemma_sub_le', 'lemma_version("1.1.0")\nproof fn void lemma_sub_le'))
    r_min = run_still(["--anchor-base", str(base), str(minor_ok)])
    assert r_min.returncode == 0, (r_min.stdout, r_min.stderr)

    # Under exact D2 mathematical-integer semantics, `a - b <= a` is unconditionally true for u64,
    # so test same-major weakening on `lemma_mid_bounds` where `< hi` is strictly stronger than `<= hi` / `true`.
    weakened = td / "lem_weak.wky"
    weakened.write_text(lem.read_text().replace("lo + (hi - lo) / 2 < hi", "lo + (hi - lo) / 2 <= hi"))
    r_wk = run_still(["--anchor-base", str(base), str(weakened)])
    assert r_wk.returncode != 0 and "same-major @lemma_version" in (r_wk.stdout + r_wk.stderr), (r_wk.stdout, r_wk.stderr)

    vac_weak = td / "lem_vac_weak.wky"
    vac_weak.write_text(lem.read_text().replace("ensures lo <= lo + (hi - lo) / 2 && lo + (hi - lo) / 2 < hi", "ensures true"))
    r_vw = run_still(["--anchor-base", str(base), str(vac_weak)])
    assert r_vw.returncode != 0 and "same-major @lemma_version" in (r_vw.stdout + r_vw.stderr), (r_vw.stdout, r_vw.stderr)

    downgrade = td / "lem_down.wky"
    downgrade.write_text(lem.read_text().replace('"1.0.0"', '"0.9.0"', 1))
    r_dn = run_still(["--anchor-base", str(base), str(downgrade)])
    assert r_dn.returncode != 0 and "downgraded" in (r_dn.stdout + r_dn.stderr), (r_dn.stdout, r_dn.stderr)

    dropped_ver = td / "lem_drop_ver.wky"
    dropped_ver.write_text(lem.read_text().replace('@lemma_version("1.0.0")\n', "", 1))
    r_dv = run_still(["--anchor-base", str(base), str(dropped_ver)])
    assert r_dv.returncode != 0 and "dropped @lemma_version" in (r_dv.stdout + r_dv.stderr), (r_dv.stdout, r_dv.stderr)

    removed = td / "lem_rm.wky"
    removed.write_text('@proof_only;\n@lemma_version("1.0.0")\nspec fn bool in_window(u64 x, u64 cap) { return x < cap; }\n')
    r_rm = run_still(["--anchor-base", str(base), str(removed)])
    assert r_rm.returncode != 0 and "was removed" in (r_rm.stdout + r_rm.stderr), (r_rm.stdout, r_rm.stderr)

    major_ok = td / "lem_major.wky"
    major_ok.write_text(
        lem.read_text()
        .replace('lemma_version("1.0.0")\nproof fn void lemma_sub_le', 'lemma_version("2.0.0")\nproof fn void lemma_sub_le')
        .replace("ensures a - b <= a", "ensures true")
    )
    r_maj = run_still(["--anchor-base", str(base), str(major_ok)])
    assert r_maj.returncode == 0 and "major bump" in (r_maj.stdout + r_maj.stderr), (r_maj.stdout, r_maj.stderr)

    print("  [ok] @proof_only erasure (0 nm symbols), hygiene rejections, and @lemma_version SemVer delta checks")


def test_lean_vir_and_proof_libs(td: Path):
    lake = shutil.which("lake", path=ENV["PATH"])
    if not lake:
        print("  [skip] lake unavailable; skipping WhiskyVir/WhiskyProof audit")
        return
    lean_dir = ROOT / "lean"
    rb = subprocess.run([lake, "build", "WhiskyVir", "WhiskyProof"], cwd=str(lean_dir),
                        capture_output=True, text=True, env=ENV)
    assert rb.returncode == 0, f"lake build failed:\n{rb.stdout}\n{rb.stderr}"
    assert "warning" not in (rb.stdout + rb.stderr).lower(), (rb.stdout, rb.stderr)

    # Full elaborated Environment audit (loadExts := false) over every constant and theorem
    # in WhiskyVir.* and WhiskyProof.*:
    #   - transitive axiom closure strictly subset of {propext, Classical.choice, Quot.sound}
    #   - zero custom axioms, sorryAx, ofReduceBool, trustCompiler, extern, initialize,
    #     non-ctorIdx implemented_by, csimp, IO/System, or dbgTrace.
    # (Note: Lean 4.37 auto-generates ._unsafe_rec / ._sunfold helper names for total
    # structural recursive definitions in WhiskyVir/WhiskyProof; those internal names are
    # never called by theorems' logical proofs, which are verified by the kernel axiom closure.)
    lean_lib_path = lean_dir / ".lake" / "build" / "lib" / "lean"
    lean_env = dict(ENV, LEAN_PATH=str(lean_lib_path) + (":" + ENV["LEAN_PATH"] if ENV.get("LEAN_PATH") else ""))
    audit = td / "AuditPhase4.lean"
    audit.write_text("""
import Lean
import WhiskyVir
import WhiskyProof

open Lean

private def allowedAxioms : List Name := [`propext, `Quot.sound, `Classical.choice]

private partial def collectAxiomsAux (env : Environment) (name : Name)
    (visited : NameSet) (axioms : NameSet) : NameSet × NameSet :=
  if visited.contains name then (visited, axioms)
  else
    let visited := visited.insert name
    match env.find? name with
    | none => (visited, axioms)
    | some ci =>
      let axioms := match ci with
        | .axiomInfo _ => axioms.insert name
        | _ => axioms
      ci.getUsedConstantsAsSet.foldl (init := (visited, axioms)) fun (v, a) d =>
        collectAxiomsAux env d v a

private def isCompilerGenRec (n : Name) : Bool :=
  match n with
  | .str _ "_unsafe_rec" => true
  | .str _ "_sunfold" => true
  | _ => false

private partial def stripLambdas : Expr → Expr
  | .lam _ _ body _ => stripLambdas body
  | e => e

private def isCtorIdxImpl (env : Environment) (n : Name) : Bool :=
  match n with
  | .str (.str indName "ctorIdx") "_impl" =>
    match env.find? indName, env.find? n with
    | some (.inductInfo _), some ci =>
      match ci with
      | .defnInfo d =>
        if !ci.isUnsafe then false
        else
          let body := stripLambdas d.value
          match body.getAppArgs.toList with
          | [tyArg, .bvar 0] =>
            body.getAppFn.isConstOf `getObjTagNat &&
            tyArg.getAppFn.isConstOf indName &&
            tyArg.getAppArgs.all (fun a => a.isBVar)
          | _ => false
      | _ => false
    | _, _ => false
  | _ => false

#eval show IO Unit from do
  let env ← importModules #[{ module := `WhiskyVir }, { module := `WhiskyProof }] {} (loadExts := false)
  let mut thmCount : Nat := 0
  let mut bad : Array String := #[]
  let mut usedAxioms : NameSet := {}
  let csimpState := Compiler.CSimp.ext.getState env
  for idx in [0:env.header.moduleNames.size] do
    let ms := env.header.moduleNames[idx]!.toString
    if ms.startsWith "WhiskyVir" || ms.startsWith "WhiskyProof" then
      let md := env.header.moduleData[idx]!
      for ci in md.constants do
        let nm := ci.name
        if isExtern env nm || (getExternAttrData? env nm).isSome then
          bad := bad.push s!"extern:{nm}"
        if isIOUnitInitFn env nm || isIOUnitRegularInitFn env nm ||
           isIOUnitBuiltinInitFn env nm || (getInitFnNameFor? env nm).isSome ||
           (getBuiltinInitFnNameFor? env nm).isSome then
          bad := bad.push s!"initialize:{nm}"
        if csimpState.map.contains nm then
          bad := bad.push s!"csimp:{nm}"
        if let some tgt := Compiler.getImplementedBy? env nm then
          if !isCtorIdxImpl env tgt then
            bad := bad.push s!"implemented_by:{nm}->{tgt}"
        if ci.isUnsafe && !isCompilerGenRec nm && !isCtorIdxImpl env nm then
          bad := bad.push s!"unsafe:{nm}"
        if ci.isPartial && !isCompilerGenRec nm then
          bad := bad.push s!"partial:{nm}"
        for dep in ci.getUsedConstantsAsSet do
          if dep.getRoot == `IO || dep.getRoot == `System then
            bad := bad.push s!"forbidden_io:{nm}->{dep}"
          if dep.toString.startsWith "dbgTrace" then
            bad := bad.push s!"forbidden_dbg:{nm}->{dep}"
        match ci with
        | .thmInfo _ =>
          if !nm.isInternal then
            thmCount := thmCount + 1
          let (_, ax) := collectAxiomsAux env nm {} {}
          for a in ax do
            usedAxioms := usedAxioms.insert a
            if !allowedAxioms.contains a then
              bad := bad.push s!"{nm}: disallowed axiom {a}"
        | .axiomInfo _ =>
          bad := bad.push s!"{nm}: custom axiom"
        | _ => pure ()
  if bad.size > 0 then
    throw <| IO.userError s!"AUDIT_FAIL: {bad.toList}"
  if thmCount < 50 then
    throw <| IO.userError s!"TOO_FEW_THEOREMS: {thmCount}"
  let axList := usedAxioms.toList.map Name.toString
  IO.println s!"PHASE4_LEAN_AUDIT_OK theorems={thmCount} axioms={axList}"
""")
    ra = subprocess.run([lake, "env", "lean", str(audit)], cwd=str(lean_dir),
                        capture_output=True, text=True, env=lean_env)
    assert ra.returncode == 0, f"Lean audit failed:\n{ra.stdout}\n{ra.stderr}"
    m = re.search(r"PHASE4_LEAN_AUDIT_OK theorems=(\d+) axioms=(\[.*\])", ra.stdout)
    assert m and int(m.group(1)) >= 50, (ra.stdout, ra.stderr)
    print(f"  [ok] Lean 4 WhiskyVir + WhiskyProof built (0 warnings), {m.group(1)} theorems audited, axioms={m.group(2)}")


def main():
    print(f"Running Phase 4 proof-coverage & lemma suite (strict_cert={HAS_STRICT})...")
    with tempfile.TemporaryDirectory(prefix="wky-p4-proof-") as d:
        td = Path(d)
        test_stack_and_rep_swap(td)
        test_sort_multiset(td)
        test_map_and_set(td)
        test_account_rollback(td)
        test_proof_only_and_lemma_version(td)
        test_lean_vir_and_proof_libs(td)
    print("Phase 4 proof-coverage & lemma suite PASSED!")


if __name__ == "__main__":
    main()
