#!/usr/bin/env python3
"""Stage A Diagnostic & Source-Mapping Verification Suite + Live L2 con-agua Gate.

Verifies exact `file:line:col`, secondary spans, hints, and `--diag-json` schema across
all 4 Whisky verification surfaces:
  1. SMT counterexamples (`contract_check`) & `delta_check` Trojan Horse rejections.
  2. Ownership / origin conflicts (BOTH mutation/use site AND loan/move site)
     and concurrency lock-order inversion (BOTH lock_acquire sites).
  3. Post-compile `asm_gate` violations mapped back to `.wky` source `file:line:col`.
  4. Lean provenance (`-- wky-src: file:line:col fn=...`) in `Challenge.lean` and
     `Cert*.lean`, surfaced through `qed-leaf` failures, plus live 3-runtime L2
     `con-agua --jobs=1 --compare` verification when `con-agua` is available.
"""

import json
import os
import platform
import re
import shutil
import stat
import subprocess
import sys
import tempfile
from pathlib import Path

STILL = str(Path(sys.argv[1] if len(sys.argv) > 1 else "./build-cmake/still").resolve())
ROOT = Path(__file__).resolve().parent.parent
CON_LECHE_CAND = ROOT / "third_party/con-leche/.lake/build/bin/con-leche"
CON_RON_CAND = ROOT / "third_party/con-ron/target/release/con-ron"
CON_AGUA_CAND = ROOT / "third_party/con-agua/checker"
LEANEXPORT_CAND = ROOT / "third_party/con-leche/.lake/build/bin/leanexport"
AUDIT_SCRIPT = str(ROOT / "scripts/wky_lean_env_audit.lean")


def tool_env():
    env = os.environ.copy()
    extras = [
        str(Path.home() / ".elan/bin"),
        "/opt/homebrew/opt/llvm@21/bin",
        "/usr/local/opt/llvm@21/bin",
        str(ROOT / "third_party/con-leche/.lake/build/bin"),
        str(ROOT / "third_party/con-ron/target/release"),
    ]
    env["PATH"] = ":".join([p for p in extras if Path(p).exists()] + [env.get("PATH", "")])
    return env


def run(cmd, env=None, cwd=None, check=False):
    r = subprocess.run(cmd, env=env, cwd=cwd, text=True, capture_output=True)
    if check and r.returncode != 0:
        raise AssertionError(
            f"command failed ({r.returncode}): {' '.join(cmd)}\n"
            f"stdout:\n{r.stdout}\nstderr:\n{r.stderr}"
        )
    return r


def parse_json_diags(stderr_text):
    out = []
    for line in stderr_text.splitlines():
        s = line.strip()
        if s.startswith("{") and s.endswith("}"):
            out.append(json.loads(s))
    return out


def test_surface1_smt_and_delta():
    with tempfile.TemporaryDirectory() as d:
        td = Path(d).resolve()
        # 1a. SMT overflow counterexample + source line/col + hint + JSON
        ov_file = td / "smt_overflow.wky"
        ov_file.write_text(
            "@boundary\n"
            "@no_abort\n"
            "pub fn bad_inc(i32 x) -> i32 {\n"
            "    i32 y = x + 1;\n"
            "    return y;\n"
            "}\n"
        )
        r_txt = run([STILL, "--verify-contracts", "--no-vc-cache", str(ov_file)])
        assert r_txt.returncode != 0, r_txt.stdout
        assert f"{ov_file}:4:" in r_txt.stderr, r_txt.stderr
        assert "counterexample" in r_txt.stderr.lower(), r_txt.stderr
        assert "hint:" in r_txt.stderr, r_txt.stderr

        r_js = run([STILL, "--verify-contracts", "--no-vc-cache", "--diag-json", str(ov_file)])
        assert r_js.returncode != 0
        diags = parse_json_diags(r_js.stderr)
        assert diags, r_js.stderr
        d0 = diags[0]
        assert d0["category"] == "overflow" and d0["func"] == "bad_inc", d0
        assert d0["location"]["file"] == str(ov_file), d0
        assert d0["location"]["line"] == 4 and d0["location"]["col"] >= 1, d0
        assert d0.get("counterexample") and d0.get("hint"), d0

        # 1b. SMT @ensures postcondition counterexample
        ens_file = td / "smt_ensures.wky"
        ens_file.write_text(
            "@boundary\n"
            "@requires(x < 100)\n"
            "@ensures(ret == x + 2)\n"
            "pub fn wrong_add(u32 x) -> u32 {\n"
            "    return x + 1;\n"
            "}\n"
        )
        r_ens = run([STILL, "--verify-contracts", "--no-vc-cache", "--diag-json", str(ens_file)])
        assert r_ens.returncode != 0
        de = parse_json_diags(r_ens.stderr)
        assert de and de[0]["func"] == "wrong_add" and de[0]["location"]["line"] in (4, 5), de
        assert de[0].get("counterexample"), de

        # 1c. delta_check Trojan Horse rejection with exact file:line:col + hint + JSON
        base_f = td / "ring_base.wky"
        new_f = td / "ring_trojan.wky"
        base_f.write_text(
            "@boundary\n"
            "@requires(cap > 0 && idx < cap)\n"
            "@ensures(ret < cap)\n"
            "pub fn ring_next(u64 cap, u64 idx) -> u64 {\n"
            "    return (idx + 1) % cap;\n"
            "}\n"
        )
        new_f.write_text(
            "// Trojan Horse strengthening\n"
            "@boundary\n"
            "@requires(cap > 0 && idx < cap && (cap & (cap - 1)) == 0)\n"
            "@ensures(ret < cap)\n"
            "pub fn ring_next(u64 cap, u64 idx) -> u64 {\n"
            "    return (idx + 1) & (cap - 1);\n"
            "}\n"
        )
        r_dt = run([STILL, "--anchor-base", str(base_f), str(new_f)])
        assert r_dt.returncode != 0
        assert f"{new_f}:2:" in r_dt.stderr, r_dt.stderr
        assert "drop_inputs delta is NOT bidirectionally exact" in r_dt.stderr, r_dt.stderr
        assert "hint:" in r_dt.stderr, r_dt.stderr

        r_dj = run([STILL, "--anchor-base", str(base_f), "--diag-json", str(new_f)])
        assert r_dj.returncode != 0
        dd = parse_json_diags(r_dj.stderr)
        assert dd and dd[0]["category"] == "delta", dd
        assert dd[0]["location"]["file"] == str(new_f) and dd[0]["location"]["line"] == 2, dd

    print("  [ok] Surface 1: SMT counterexamples & delta_check file:line:col + hint + JSON")


def test_surface2_ownership_and_concurrency():
    with tempfile.TemporaryDirectory() as d:
        td = Path(d).resolve()
        # 2a. Ownership: use-after-move showing BOTH use site AND move site
        uam_f = td / "use_after_move.wky"
        uam_f.write_text(
            "unique struct Box { u64 val; }\n"
            "fn sink(take Box b) -> void { }\n"
            "pub fn bad_uam() -> u64 {\n"
            "    Box b = Box { val: 7 };\n"
            "    sink(take b);\n"
            "    return b.val;\n"
            "}\n"
        )
        r_uam = run([STILL, "--check-mir", str(uam_f)])
        assert r_uam.returncode != 0
        assert f"{uam_f}:6:" in r_uam.stderr, r_uam.stderr
        assert f"{uam_f}:5:" in r_uam.stderr and "note:" in r_uam.stderr, r_uam.stderr
        assert "hint:" in r_uam.stderr, r_uam.stderr

        r_uam_j = run([STILL, "--check-mir", "--diag-json", str(uam_f)])
        assert r_uam_j.returncode != 0
        du = parse_json_diags(r_uam_j.stderr)
        assert du and du[0]["category"] == "mir", du
        assert du[0]["location"]["line"] == 6, du
        assert du[0]["secondary"]["line"] == 5, du

        # 2b. Origin / loan conflict: mutate root while read-only view loan active
        loan_f = td / "loan_conflict.wky"
        loan_f.write_text(
            "unique struct Buf { u64 data; }\n"
            "view struct Slice { u64 ptr; }\n"
            "fn make_view(Buf b) -> Slice from(b) {\n"
            "    return Slice { ptr: b.data };\n"
            "}\n"
            "fn mutate_buf(mut Buf b) -> void { b.data = 9; }\n"
            "pub fn bad_loan() -> u64 {\n"
            "    Buf buf = Buf { data: 1 };\n"
            "    Slice s = make_view(buf);\n"
            "    mutate_buf(mut buf);\n"
            "    return s.ptr;\n"
            "}\n"
        )
        r_ln = run([STILL, "--check-mir", str(loan_f)])
        assert r_ln.returncode != 0
        assert f"{loan_f}:10:" in r_ln.stderr, r_ln.stderr
        assert f"{loan_f}:9:" in r_ln.stderr and "note:" in r_ln.stderr, r_ln.stderr

        r_ln_j = run([STILL, "--check-mir", "--diag-json", str(loan_f)])
        assert r_ln_j.returncode != 0
        dl = parse_json_diags(r_ln_j.stderr)
        assert dl and dl[0]["location"]["line"] == 10 and dl[0]["secondary"]["line"] == 9, dl

        # 2c. Concurrency: lock-order inversion showing BOTH lock_acquire sites
        conc_f = td / "deadlock_order.wky"
        conc_f.write_text(
            "@boundary\n"
            "@effects(sync)\n"
            "@lock_level(2)\n"
            "pub fn invert_locks() -> void {\n"
            "    lock_acquire(2);\n"
            "    lock_acquire(1);\n"
            "    lock_release(1);\n"
            "    lock_release(2);\n"
            "}\n"
        )
        r_cc = run([STILL, "--check-concurrency", str(conc_f)])
        assert r_cc.returncode != 0
        assert f"{conc_f}:6:" in r_cc.stderr, r_cc.stderr
        assert f"{conc_f}:5:" in r_cc.stderr and "note:" in r_cc.stderr, r_cc.stderr

        r_cc_j = run([STILL, "--check-concurrency", "--diag-json", str(conc_f)])
        assert r_cc_j.returncode != 0
        dc = parse_json_diags(r_cc_j.stderr)
        assert dc and dc[0]["category"] == "concurrency", dc
        assert dc[0]["location"]["line"] == 6 and dc[0]["secondary"]["line"] == 5, dc
        assert dc[0].get("hint"), dc

    print("  [ok] Surface 2: ownership/loan & concurrency diagnostics (both sites + snippets + JSON)")


def test_surface3_asm_gate():
    with tempfile.TemporaryDirectory() as d:
        td = Path(d).resolve()
        sec_f = td / "secret_branch.wky"
        sec_f.write_text(
            "// Line 1 comment\n"
            "@secret\n"
            "@boundary\n"
            "@noalloc\n"
            "pub fn leaky_cmp(u64 a, u64 b) -> u64 {\n"
            "    if (a == b) {\n"
            "        return 1;\n"
            "    }\n"
            "    return 0;\n"
            "}\n"
        )
        obj = td / "secret_branch.o"
        r_ag = run([STILL, "--emit-mir-obj", str(obj), "-O0", "--asm-gate", "--check-dit", str(sec_f)])
        assert r_ag.returncode != 0
        assert f"{sec_f}:2:" in r_ag.stderr, r_ag.stderr
        assert "asm-gate:" in r_ag.stderr and "leaky_cmp" in r_ag.stderr, r_ag.stderr
        assert "hint:" in r_ag.stderr, r_ag.stderr

        r_ag_j = run([STILL, "--emit-mir-obj", str(obj), "-O0", "--asm-gate", "--check-dit", "--diag-json", str(sec_f)])
        assert r_ag_j.returncode != 0
        da = parse_json_diags(r_ag_j.stderr)
        assert da and da[0]["category"] == "asm_gate" and da[0]["func"] == "leaky_cmp", da
        assert da[0]["location"]["file"] == str(sec_f) and da[0]["location"]["line"] == 2, da
        assert da[0].get("hint"), da

    print("  [ok] Surface 3: post-compile asm_gate mapped back to .wky file:line:col + hint + JSON")


def build_con_agua_wrapper(td: Path):
    """Return path to executable con-agua binary (native on Linux x86-64, or Docker wrapper on macOS)."""
    env_bin = os.environ.get("WKY_CON_AGUA_BIN")
    if env_bin and os.access(env_bin, os.X_OK):
        return env_bin
    if not CON_AGUA_CAND.exists():
        return None
    if platform.system() == "Linux" and platform.machine() in ("x86_64", "amd64"):
        if os.access(CON_AGUA_CAND, os.X_OK):
            return str(CON_AGUA_CAND)
    # On macOS ARM64, delegate to pinned x86-64 Linux Docker image if present.
    docker = shutil.which("docker")
    if not docker:
        return None
    chk = subprocess.run([docker, "image", "inspect", "still-ci-llvm21-x86-local"],
                         capture_output=True, text=True)
    if chk.returncode != 0:
        return None
    wrapper = td / "con-agua-docker.sh"
    wrapper.write_text(
        "#!/usr/bin/env bash\n"
        "set -euo pipefail\n"
        f"WORK='{td.as_posix()}'\n"
        f"AGUA='{CON_AGUA_CAND.parent.as_posix()}'\n"
        "ARGS=()\n"
        "for a in \"$@\"; do\n"
        "  if [[ \"$a\" == \"$WORK\"/* ]]; then\n"
        "    ARGS+=(\"/work/${a#$WORK/}\")\n"
        "  else\n"
        "    ARGS+=(\"$a\")\n"
        "  fi\n"
        "done\n"
        "exec docker run --rm --platform linux/amd64 "
        "-v \"$WORK:/work:ro\" -v \"$AGUA:/agua:ro\" "
        "still-ci-llvm21-x86-local /agua/checker \"${ARGS[@]}\"\n"
    )
    wrapper.chmod(wrapper.stat().st_mode | stat.S_IXUSR)
    return str(wrapper)


def test_surface4_lean_provenance_and_con_agua():
    env = tool_env()
    with tempfile.TemporaryDirectory() as d:
        td = Path(d).resolve()
        # 4a. Challenge.lean & Cert.lean both carry `-- wky-src: <file>:<line>:<col> fn=<name>`
        spec_f = td / "ring_spec.wky"
        spec_f.write_text(
            "// Ring specification\n"
            "@proof_shard(lean)\n"
            "@boundary\n"
            "@requires(a < 100)\n"
            "@ensures(ret == a + 1)\n"
            "pub fn inc_shard(u64 a) -> u64 {\n"
            "    return a + 1;\n"
            "}\n"
        )
        ch = td / "Challenge.lean"
        rc = run([STILL, "--emit-lean-challenge", str(ch), "--only-lean-shards", str(spec_f)], check=True)
        m = re.search(r"lean-challenge: ([0-9a-f]{64})", rc.stdout)
        assert m, rc.stdout
        digest = m.group(1)
        ch_txt = ch.read_text()
        assert f"-- wky-src: {spec_f}:2:" in ch_txt and "fn=inc_shard" in ch_txt, ch_txt

        # Verify wky-vcc Cert.lean also embeds `-- wky-src:`
        vcc_f = td / "vcc_fn.wky"
        vcc_f.write_text(
            "@certified_binary\n"
            "@boundary\n"
            "pub fn add_vcc(u64 a, u64 b) -> u64 {\n"
            "    return a ^ b;\n"
            "}\n"
        )
        vcc_o = td / "vcc_fn.o"
        vcc_cert = td / "CertVcc.lean"
        run([STILL, "--vcc-obj", str(vcc_o), "--vcc-emit-lean", str(vcc_cert), str(vcc_f)], check=True)
        vc_txt = vcc_cert.read_text()
        assert f"-- wky-src: {vcc_f}:1:" in vc_txt and "fn=add_vcc" in vc_txt, vc_txt

        # 4b. L0 failure surfaces [wky-src: ...] in text AND exact .wky location in --diag-json
        bad_sorry = td / "BadSorry.lean"
        bad_sorry.write_text(
            f"-- ChallengeSHA256: {digest}\n"
            "import Challenge\n"
            "theorem inc_shard_ok : True := by sorry\n"
        )
        r_l0 = run([STILL, "--qed-leaf", "--qed-challenge", str(ch), "--qed-candidate", str(bad_sorry), "--qed-tier", "L0"])
        assert r_l0.returncode != 0
        assert f"[wky-src: {spec_f}:2:" in r_l0.stderr and "fn=inc_shard]" in r_l0.stderr, r_l0.stderr

        r_l0_j = run([STILL, "--qed-leaf", "--qed-challenge", str(ch), "--qed-candidate", str(bad_sorry),
                      "--qed-tier", "L0", "--diag-json"])
        assert r_l0_j.returncode != 0
        dq = parse_json_diags(r_l0_j.stderr)
        assert dq and dq[0]["category"] == "qed_leaf", dq
        assert dq[0]["location"]["file"] == str(spec_f) and dq[0]["location"]["line"] == 2, dq
        assert dq[0]["func"] == "inc_shard", dq

        # 4c. Live L1 Lean compile failure provenance + Live L2 3-runtime con-agua gate
        lean_bin = shutil.which("lean", path=env["PATH"])
        if lean_bin:
            sys_lp = run([lean_bin, "--print-libdir"], env=env, check=True).stdout.strip()
            lenv = env.copy()
            lenv["LEAN_PATH"] = f"{td}:{sys_lp}"

            bad_tac = td / "BadTactic.lean"
            bad_tac.write_text(
                f"-- ChallengeSHA256: {digest}\n"
                "import Challenge\n"
                "open Whisky.Challenge\n"
                "def wrong_impl (a : BitVec 64) : BitVec 64 := a\n"
                "theorem inc_shard_ok : inc_shard_spec_ok wrong_impl := by\n"
                "  intro a _\n"
                "  rfl\n"
            )
            r_l1 = run([
                STILL, "--qed-leaf", "--qed-challenge", str(ch), "--qed-candidate", str(bad_tac),
                "--qed-candidate-module", "BadTactic", "--qed-search-path", lenv["LEAN_PATH"],
                "--qed-env-audit", AUDIT_SCRIPT, "--qed-tier", "L1",
            ], env=lenv)
            assert r_l1.returncode != 0
            assert f"[wky-src: {spec_f}:2:" in r_l1.stderr and "fn=inc_shard]" in r_l1.stderr, r_l1.stderr

            # Live L2 con-leche + con-ron + con-agua --jobs=1 --compare test via `still --qed-leaf --qed-tier L2`!
            lean_prefix = run([lean_bin, "--print-prefix"], env=env, check=True).stdout.strip()
            lean_bin_dir = str(Path(lean_prefix) / "bin")
            if Path(lean_bin_dir).is_dir():
                lenv["PATH"] = f"{lean_bin_dir}:{lenv['PATH']}"
            leanexport_bin = shutil.which("leanexport", path=lenv["PATH"]) or str(Path(lean_prefix) / "bin/leanexport")
            has_leche = bool(shutil.which("con-leche", path=lenv["PATH"]))
            has_ron = bool(shutil.which("con-ron", path=lenv["PATH"]))
            agua_bin = build_con_agua_wrapper(td)
            if agua_bin and has_leche and has_ron and Path(leanexport_bin).exists():
                (td / "ChCone.lean").write_text(
                    "namespace WkyCone\n"
                    "axiom target_thm : ∀ n : Nat, n + 0 = n\n"
                    "end WkyCone\n"
                )
                (td / "SolCone.lean").write_text(
                    "namespace WkyCone\n"
                    "theorem target_thm : ∀ n : Nat, n + 0 = n := fun n => Nat.add_zero n\n"
                    "end WkyCone\n"
                )
                (td / "BadCone.lean").write_text(
                    "namespace WkyCone\n"
                    "theorem target_thm : ∀ n : Nat, n = n := fun _ => rfl\n"
                    "end WkyCone\n"
                )
                for mod in ["ChCone", "SolCone", "BadCone"]:
                    run([lean_bin, f"--root={td}", f"{mod}.lean", "-o", f"{mod}.olean"],
                        env=lenv, cwd=td, check=True)
                for mod in ["ChCone", "SolCone", "BadCone"]:
                    exp = run([leanexport_bin, mod, "--", "WkyCone.target_thm"],
                              env=lenv, cwd=td, check=True)
                    (td / f"{mod}.ndjson").write_text(exp.stdout)

                l2_env = lenv.copy()
                l2_env["WKY_CON_AGUA_BIN"] = agua_bin
                r_l2_ok = run([
                    STILL, "--qed-leaf", "--qed-tier", "L2",
                    "--qed-challenge", str(td / "ChCone.ndjson"),
                    "--qed-candidate", str(td / "SolCone.ndjson"),
                    "--require-external-checkers",
                ], env=l2_env, cwd=td, check=True)
                assert "con_leche=0, con_ron=0, con_agua=0" in r_l2_ok.stdout, r_l2_ok.stdout

                r_l2_bad = run([
                    STILL, "--qed-leaf", "--qed-tier", "L2",
                    "--qed-challenge", str(td / "ChCone.ndjson"),
                    "--qed-candidate", str(td / "BadCone.ndjson"),
                    "--require-external-checkers",
                ], env=l2_env, cwd=td)
                assert r_l2_bad.returncode != 0, r_l2_bad.stdout
                print("  [ok] Surface 4: Lean -- wky-src provenance (L0/L1/Cert) + live L2 3-runtime con-agua --compare")
                return

        print("  [ok] Surface 4: Lean -- wky-src provenance (L0/Cert; external Lean/con-agua skipped)")


def test_pins_verification():
    r = run([sys.executable, str(ROOT / "scripts/ci/verify_pins.py"), "--strict"], check=True)
    assert "PASS" in r.stdout, r.stdout
    print("  [ok] scripts/ci/verify_pins.py --strict PASS")


if __name__ == "__main__":
    test_surface1_smt_and_delta()
    test_surface2_ownership_and_concurrency()
    test_surface3_asm_gate()
    test_surface4_lean_provenance_and_con_agua()
    test_pins_verification()
    print("diagnostics: ALL PASSED")
