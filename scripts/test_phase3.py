#!/usr/bin/env python3
"""End-to-end Phase 3A/3B tests (live external tools + adversarial negative gates):
  1. Alethe / Carcara strict zero-TRUST scanner (trust/hole/lia_generic/oracle + anchors)
     + live cvc5 1.5.0 -> carcara v1.2.0 + holey status rejection
  2. wky-spec-binder Value-ABI, opaque (Inv_M, View_M), and live extern "C" shells
  3. wky_floor.c sealed fault<Oom>/fault<Io> & linear WkyFd under ASan+UBSan
  4. wky_mir reference interpreter differential fuzzing vs still -O3
  5. Lean 4 Challenge.lean export -> real lean v4.37.0 -> post-elaboration env audit
     -> real con-leche --olean --compare + con-ron --olean --compare
     + negative tests for macro @[implemented_by], transitive @[extern], decide +native,
       transitive initialize, custom axiom, digest/pin tampering, French quotes
  6. Scoped Alive2 TV runner against real alive-tv v21.0 (valid, miscompile, SIMD skip)
  7. asm-gate --check-dit CFG dominance (isb, ordering, early clear) + all-exit-path
     stack-slot & NEON register scrubbing + live @secret (-O0/-O3)
  8. postfix.c `read` hygiene (`let read = 1;`, `read(&x)`, `struct S { i32 read; }`)
"""
import hashlib
import json
import os
import platform
import random
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
STILL = sys.argv[1] if len(sys.argv) > 1 else str(ROOT / "build-cmake" / "still")
ALIVE_RUNNER = str(ROOT / "scripts" / "run_alive2_tv.py")
AUDIT_SCRIPT = str(ROOT / "scripts" / "wky_lean_env_audit.lean")

# Discover local cloned/installed tool binaries (when present under third_party/ or ~/.elan/bin).
_CVC5_MAC = ROOT / "third_party/cvc5-bin/cvc5-macOS-arm64-static/bin/cvc5"
_CVC5_LIN = ROOT / "third_party/cvc5-bin/cvc5-Linux-x86_64-static/bin/cvc5"
CVC5_CAND = _CVC5_MAC if _CVC5_MAC.exists() else _CVC5_LIN
CARCARA_CAND = ROOT / "third_party/carcara/target/release/carcara"
ETHOS_CAND = ROOT / "third_party/ethos-bin/ethos"
CPC_SIG_CAND = ROOT / "third_party/cvc5/proofs/eo/cpc/Cpc.eo"
CON_LECHE_CAND = ROOT / "third_party/con-leche/.lake/build/bin/con-leche"
CON_RON_CAND = ROOT / "third_party/con-ron/target/release/con-ron"
ALIVE_CAND = ROOT / "third_party/alive2/build/alive-tv"
ELAN_BIN = Path.home() / ".elan" / "bin"


def tool_env(extra_dirs=()):
    env = os.environ.copy()
    dirs = [str(p) for p in extra_dirs if p and Path(p).exists()]
    for cand in (CARCARA_CAND.parent, CVC5_CAND.parent, ETHOS_CAND.parent,
                 CON_LECHE_CAND.parent, CON_RON_CAND.parent, ALIVE_CAND.parent, ELAN_BIN):
        if cand.exists():
            dirs.append(str(cand))
    if dirs:
        env["PATH"] = ":".join(dirs + [env.get("PATH", "")])
    if CPC_SIG_CAND.exists():
        env["WKY_ETHOS_CPC_SIG"] = str(CPC_SIG_CAND)
    return env


def run(cmd, env=None, check=False, timeout=60, cwd=None):
    r = subprocess.run(cmd, capture_output=True, text=True, env=env, timeout=timeout, cwd=cwd)
    if check and r.returncode != 0:
        raise AssertionError(
            f"Command failed ({r.returncode}): {' '.join(cmd)}\n"
            f"STDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}"
        )
    return r


def write_files(td: Path, mapping: dict):
    for rel, content in mapping.items():
        p = td / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content)


def test_alethe_carcara():
    with tempfile.TemporaryDirectory() as d:
        td = Path(d)
        clean = (
            "unsat\n"
            "(assume a0 (and p (not p)))\n"
            "(step t1 (cl p) :rule and_elim :premises (a0))\n"
            "(step t2 (cl (not p)) :rule and_elim :premises (a0))\n"
            "(step t3 (cl) :rule resolution :premises (t1 t2))\n"
        )
        ws_cl = (
            "unsat\n"
            "(assume a0 false)\n"
            "(step t1 (cl   \n ) :rule false :premises (a0))\n"
        )
        bad_cases = {
            "trust": "(assume a0 false)\n(step t1 (cl) :rule trust :premises (a0))\n",
            "hole": "(assume a0 false)\n(step t1 (cl) :rule hole :args (\"trust\") :premises (a0))\n",
            "lia_generic": "(assume a0 false)\n(step t1 (cl) :rule lia_generic :premises (a0))\n",
            "oracle": "(assume a0 false)\n(step t1 (cl) :rule oracle :premises (a0))\n",
            "sorry": "(assume a0 false)\n(step t1 (cl) :rule sorry :premises (a0))\n",
            "unknown": "(assume a0 false)\n(step t1 (cl) :rule unknown :premises (a0))\n",
            "cvc5_trust": "(assume a0 false)\n(step t1 (cl) :rule cvc5_trust_bv :premises (a0))\n",
            "trust_prefix": "(assume a0 false)\n(step t1 (cl) :rule trust_rewrite :premises (a0))\n",
            "quoted_trust": "(assume a0 false)\n(step t1 (cl) :rule |trust| :premises (a0))\n",
            "anchor_hidden_trust": (
                "(assume a0 false)\n"
                "(anchor :step t2 (step h1 (cl false) :rule trust :premises (a0)))\n"
                "(step t3 (cl) :rule resolution :premises (t2))\n"
            ),
            "anchor_hidden_hole": (
                "(assume a0 false)\n"
                "(anchor :step t2 (step h1 (cl false) :rule hole :args (\"trust\") :premises (a0)))\n"
                "(step t3 (cl) :rule resolution :premises (t2))\n"
            ),
            "anchor_hidden_lia": (
                "(assume a0 false)\n"
                "(anchor :step t2 (step h1 (cl false) :rule lia_generic :premises (a0)))\n"
                "(step t3 (cl) :rule resolution :premises (t2))\n"
            ),
            "anchor_hidden_oracle": (
                "(assume a0 false)\n"
                "(anchor :step t2 (step h1 (cl false) :rule oracle :premises (a0)))\n"
                "(step t3 (cl) :rule resolution :premises (t2))\n"
            ),
            "missing_empty_clause": (
                "(assume a0 p)\n"
                "(step t1 (cl p) :rule resolution :premises (a0))\n"
            ),
        }
        write_files(td, {"clean.alethe": clean, "ws_cl.alethe": ws_cl, "prob.smt2": "(check-sat)\n"})
        # Run built-in scanner without carcara on PATH so synthetic non-SMT proof rules test scanner directly.
        bare_env = os.environ.copy()
        bare_env["PATH"] = "/usr/bin:/bin"
        r = run([STILL, "--check-alethe", str(td / "clean.alethe")], env=bare_env, check=True)
        assert "alethe: PASS" in r.stdout and "trust=0" in r.stdout, r.stdout
        r = run([STILL, "--check-alethe", str(td / "ws_cl.alethe")], env=bare_env, check=True)
        assert "alethe: PASS" in r.stdout, r.stdout

        for name, body in bad_cases.items():
            fp = td / f"{name}.alethe"
            fp.write_text(body)
            rb = run([STILL, "--check-alethe", str(fp)], env=bare_env)
            assert rb.returncode != 0, f"alethe should reject {name}, got: {rb.stdout}"

        rf = run([STILL, "--check-alethe", str(td / "clean.alethe"), "--require-carcara"], env=bare_env)
        assert rf.returncode != 0 and "fail-closed" in rf.stderr, rf.stderr

        # Fake carcara shim returning exit 0 with "holey" status must STILL be rejected!
        fake_bin = td / "fakebin"
        fake_bin.mkdir()
        fake_car = fake_bin / "carcara"
        fake_car.write_text("#!/bin/sh\necho holey\nexit 0\n")
        fake_car.chmod(fake_car.stat().st_mode | stat.S_IEXEC)
        holey_env = os.environ.copy()
        holey_env["PATH"] = f"{fake_bin}:/usr/bin:/bin"
        rh = run([
            STILL, "--check-alethe", str(td / "clean.alethe"),
            "--alethe-problem", str(td / "prob.smt2"), "--require-carcara",
        ], env=holey_env)
        assert rh.returncode != 0 and "valid" in rh.stderr, f"should reject holey status: {rh.stderr}"

        # Live end-to-end: direct `still --strict-cert` -> cvc5 1.5.0 CPC -> Ethos 0.3.0
        # (bit-vector overflow, bitwise mask, bit-vector spec_delta, fail-closed, incomplete CPC)
        # + live Carcara Alethe check & holey rejection!
        env = tool_env()
        if CVC5_CAND.exists() and ETHOS_CAND.exists() and CARCARA_CAND.exists():
            t0_bv = time.monotonic()
            write_files(td, {
                "vc_bool.wky": (
                    "@boundary\n@requires(a == b)\n@ensures(ret == a)\n"
                    "pub fn eq_prop(bool a, bool b) -> bool { return b; }\n"
                ),
                "vc_bool_bad.wky": (
                    "@boundary\n@requires(a == b)\n@ensures(ret == a)\n"
                    "pub fn eq_prop_bad(bool a, bool b) -> bool { return !b; }\n"
                ),
                "bv_overflow.wky": (
                    "@boundary\n@requires(x < 2147483647)\n@ensures(ret == x + 1)\n"
                    "pub fn inc_bv(i32 x) -> i32 { return x + 1; }\n"
                ),
                "bv_mask.wky": (
                    "@boundary\n@requires(cap > 0 && (cap & (cap - 1)) == 0)\n@ensures(ret < cap)\n"
                    "pub fn mask_idx(u64 idx, u64 cap) -> u64 { return idx & (cap - 1); }\n"
                ),
                "delta_old.wky": (
                    "@boundary\n@requires(true)\n@ensures(ret == cap)\n"
                    "pub fn next_cap(u64 cap) -> u64 { return cap; }\n"
                ),
                "delta_new.wky": (
                    "@boundary\n@requires(cap > 0 && (cap & (cap - 1)) == 0)\n@ensures(ret == cap)\n"
                    "pub fn next_cap(u64 cap) -> u64 { return cap; }\n"
                ),
                "delta_exact.wdelta": (
                    "function: next_cap;\n"
                    "drop_inputs: |cap| cap == 0 || (cap & (cap - 1)) != 0;\n"
                    "relax_outputs: |cap, ret| false;\n"
                ),
                "delta_trojan.wdelta": (
                    "function: next_cap;\n"
                    "drop_inputs: |cap| cap == 0;\n"
                    "relax_outputs: |cap, ret| false;\n"
                ),
            })
            # 1. Direct --strict-cert on bool + 32-bit overflow + 64-bit bitwise mask (zero Z3 fallback!)
            run([STILL, "--strict-cert", str(td / "vc_bool.wky")], env=env, check=True)
            run([STILL, "--strict-cert", str(td / "bv_overflow.wky")], env=env, check=True)
            run([STILL, "--strict-cert", str(td / "bv_mask.wky")], env=env, check=True)
            # 2. Bit-vector spec_delta equivalence certified by cvc5 CPC + Ethos 0.3.0
            rdel = run([
                STILL, "--strict-cert",
                "--anchor-base", str(td / "delta_old.wky"),
                "--delta-file", str(td / "delta_exact.wdelta"),
                str(td / "delta_new.wky"),
            ], env=env, check=True)
            assert "cvc5 CPC + Ethos" in rdel.stdout, rdel.stdout
            # Trojan Horse bit-vector delta must still be rejected with counterexample!
            rtroj = run([
                STILL, "--strict-cert",
                "--anchor-base", str(td / "delta_old.wky"),
                "--delta-file", str(td / "delta_trojan.wdelta"),
                str(td / "delta_new.wky"),
            ], env=env)
            assert rtroj.returncode != 0 and "counterexample" in rtroj.stderr, (rtroj.returncode, rtroj.stderr)
            dt_bv = time.monotonic() - t0_bv

            # 3. --strict-cert MUST fail closed when cvc5 or ethos is missing from PATH!
            rfc = run([STILL, "--strict-cert", str(td / "bv_overflow.wky")], env=bare_env)
            assert rfc.returncode != 0 and "cvc5" in rfc.stderr, (rfc.returncode, rfc.stderr)
            no_ethos_env = os.environ.copy()
            no_ethos_env["PATH"] = f"{CVC5_CAND.parent}:/usr/bin:/bin"
            rfe = run([STILL, "--strict-cert", str(td / "bv_overflow.wky")], env=no_ethos_env)
            assert rfe.returncode != 0 and "ethos" in rfe.stderr, (rfe.returncode, rfe.stderr)
            # 4. Violated contract under --strict-cert still reports counterexample!
            rvb = run([STILL, "--strict-cert", str(td / "vc_bool_bad.wky")], env=env)
            assert rvb.returncode != 0 and "counterexample" in rvb.stderr, (rvb.returncode, rvb.stderr)

            # 5. Negative CPC test: Ethos returns exit 0 + "incomplete" on `:rule trust`; still MUST reject!
            inc_smt = td / "inc_trust.smt2"
            inc_cpc = td / "inc_trust.cpc"
            inc_smt.write_text("(set-logic QF_BV)\n(declare-const x (_ BitVec 32))\n(assert (not (= x x)))\n(check-sat)\n")
            inc_cpc.write_text("(step @p1 false :rule trust :args (false))\n")
            raw_ethos = run([
                str(ETHOS_CAND), f"--include={CPC_SIG_CAND}",
                f"--reference={inc_smt}", "--require-proof-of-false", str(inc_cpc),
            ], env=env)
            assert raw_ethos.returncode == 0 and "incomplete" in raw_ethos.stdout, (raw_ethos.returncode, raw_ethos.stdout)
            re_bad = run([
                STILL, "--check-cpc", str(inc_cpc),
                "--cpc-problem", str(inc_smt), "--require-ethos",
            ], env=env)
            assert re_bad.returncode != 0 and "incomplete" in re_bad.stderr, (re_bad.returncode, re_bad.stderr)

            # 5b. Cpc.eo + transitive include tree SHA-256 pin verification (anti-rule-tampering):
            cpc_copy = td / "cpc_copy"
            shutil.copytree(CPC_SIG_CAND.parent, cpc_copy)
            cpc_copy_root = cpc_copy / "Cpc.eo"
            env_copy = dict(env)
            env_copy["WKY_ETHOS_CPC_SIG"] = str(cpc_copy_root)
            # Clean copy passes --strict-cert!
            run([STILL, "--strict-cert", str(td / "bv_overflow.wky")], env=env_copy, check=True)
            # Tamper 1 byte in Cpc.eo -> --strict-cert MUST fail closed before invoking ethos!
            orig_root = cpc_copy_root.read_bytes()
            cpc_copy_root.write_bytes(orig_root + b"\n; tampered\n")
            rt1 = run([STILL, "--strict-cert", str(td / "bv_overflow.wky")], env=env_copy)
            assert rt1.returncode != 0 and "TAMPERED" in rt1.stderr, (rt1.returncode, rt1.stderr)
            cpc_copy_root.write_bytes(orig_root)
            # Tamper 1 byte in a TRANSITIVELY included rule file (rules/BitVectors.eo) while leaving Cpc.eo untouched!
            bv_rule = cpc_copy / "rules" / "BitVectors.eo"
            orig_bv = bv_rule.read_bytes()
            bv_rule.write_bytes(orig_bv + b"\n; tampered rule\n")
            rt2 = run([STILL, "--strict-cert", str(td / "bv_overflow.wky")], env=env_copy)
            assert rt2.returncode != 0 and "TAMPERED" in rt2.stderr, (rt2.returncode, rt2.stderr)
            # Also verify --qed-leaf rejects tampered transitive CPC include tree!
            rt3 = run([STILL, "--qed-leaf", "--qed-tier", "L0", "--qed-cpc-sig", str(cpc_copy_root)], env=env_copy)
            assert rt3.returncode != 0 and "TAMPERED" in rt3.stderr, (rt3.returncode, rt3.stderr)
            # Restore rules/BitVectors.eo -> --qed-leaf passes with cpc_tree digest reported!
            bv_rule.write_bytes(orig_bv)
            rq_ok = run([STILL, "--qed-leaf", "--qed-tier", "L0", "--qed-cpc-sig", str(cpc_copy_root)], env=env_copy, check=True)
            assert "cpc_tree=1ec032a5f706e5a1" in rq_ok.stdout, rq_ok.stdout

            # 6. Keep live Carcara Alethe check (valid + holey exit-0 reject)
            uf_smt = td / "uf.smt2"
            uf_prf = td / "uf.alethe"
            uf_smt.write_text("(set-logic QF_UF)\n(declare-const p Bool)\n(assert (and p (not p)))\n(check-sat)\n")
            uc = run([
                str(CVC5_CAND), "--produce-proofs", "--dump-proofs",
                "--proof-format-mode=alethe", "--proof-granularity=dsl-rewrite",
                "--proof-alethe-res-pivots", str(uf_smt),
            ], env=env, check=True)
            ul = uc.stdout.splitlines()
            assert ul and ul[0].strip() == "unsat", uc.stdout
            uf_prf.write_text("\n".join(ul[1:]) + "\n")
            ru = run([STILL, "--check-alethe", str(uf_prf), "--alethe-problem", str(uf_smt), "--require-carcara"], env=env, check=True)
            assert "carcara=pass" in ru.stdout, ru.stdout

            hole_prf = td / "hole.alethe"
            hole_prf.write_text("(assume a0 (and p (not p)))\n(step t1 (cl) :rule hole :args (\"trust\") :premises (a0))\n")
            raw_car = run([str(CARCARA_CAND), "check", "--strict-parsing", str(hole_prf), str(uf_smt)], env=env)
            assert raw_car.returncode == 0 and "holey" in raw_car.stdout, (raw_car.returncode, raw_car.stdout)
            rj = run([STILL, "--check-alethe", str(hole_prf), "--alethe-problem", str(uf_smt), "--require-carcara"], env=env)
            assert rj.returncode != 0, rj.stdout
            print(f"  [ok] cvc5 CPC + Ethos 0.3.0 --strict-cert (BV overflow, mask, spec_delta, incomplete reject in {dt_bv:.2f}s) + Carcara Alethe")
        else:
            print("  [ok] alethe_carcara zero-TRUST, hole/lia_generic/oracle, anchors, holey shim (cvc5/ethos/carcara absent)")


def test_spec_binder_and_c_shells():
    with tempfile.TemporaryDirectory() as d:
        td = Path(d)
        spec_ok = """\
@c_layout
struct Packet {
    u8 tag;
    u64 value;
}

@inv(x >= 0)
@c_layout
struct Handle;

@boundary
@requires(a < 100)
@ensures(ret == a + 1)
pub fn inc_bounded(u64 a) -> u64 {
    return a + 1;
}

@boundary
pub fn touch_pair(mut Packet p, mut Packet q) -> u64 {
    return p.value;
}
"""
        write_files(td, {
            "spec.wky": spec_ok,
            "impl_ok.wky": spec_ok,
            "impl_missing.wky": spec_ok.replace("touch_pair", "other_fn"),
            "impl_sig.wky": spec_ok.replace("pub fn inc_bounded(u64 a)", "pub fn inc_bounded(i64 a)"),
            "impl_abi_off.wky": spec_ok.replace("    u8 tag;\n    u64 value;", "    u64 value;\n    u8 tag;"),
            "impl_no_inv.wky": spec_ok.replace("@inv(x >= 0)\n", ""),
            "impl_eff.wky": spec_ok.replace("@boundary\n@requires(a < 100)", "@boundary\n@effects(fs)\n@requires(a < 100)"),
            "impl_secret_abi.wky": spec_ok.replace("u64 value;", "secret<u64> value;"),
            "impl_weak_ens.wky": spec_ok.replace("@ensures(ret == a + 1)", "@ensures(ret >= a)"),
            "impl_abort_oom.wky": spec_ok.replace("@boundary\n@requires(a < 100)", "@boundary\n@abort_on_oom\n@requires(a < 100)"),
        })
        r = run([STILL, "--spec-bind", str(td / "spec.wky"), str(td / "impl_ok.wky")], check=True)
        assert "spec-bind: PASS" in r.stdout and "abi_structs=1" in r.stdout and "opaque=1" in r.stdout, r.stdout
        assert re.search(r"abi_digest=[0-9a-f]{64}", r.stdout), r.stdout

        for bad in ["impl_missing.wky", "impl_sig.wky", "impl_abi_off.wky", "impl_no_inv.wky",
                    "impl_eff.wky", "impl_secret_abi.wky", "impl_weak_ens.wky", "impl_abort_oom.wky"]:
            rb = run([STILL, "--spec-bind", str(td / "spec.wky"), str(td / bad)])
            assert rb.returncode != 0, f"spec-bind should reject {bad}, got: {rb.stdout}"

        # Red-team regression: dropping @noalloc, dropping `unique`, or bloating/reordering non-@c_layout structs
        spec_u = (
            "unique struct State { u64 head; u64 len; }\n"
            "@boundary\n@noalloc\npub fn keep_noalloc(u64 x) -> u64 { return x; }\n"
        )
        write_files(td, {
            "spec_u.wky": spec_u,
            "impl_u_ok.wky": "fn private_helper(u64 x) -> u64 { return x; }\n" + spec_u,
            "impl_drop_noalloc.wky": spec_u.replace("@noalloc\n", ""),
            "impl_drop_unique.wky": spec_u.replace("unique struct", "struct"),
            "impl_bloat_struct.wky": spec_u.replace("u64 len;", "u64 len; u64 bloat;"),
            "impl_reorder_struct.wky": spec_u.replace("u64 head; u64 len;", "u64 len; u64 head;"),
            "impl_extra_pub.wky": spec_u + "\npub fn smuggled_export(u64 k) -> u64 { return k; }\n",
        })
        run([STILL, "--spec-bind", str(td / "spec_u.wky"), str(td / "impl_u_ok.wky")], check=True)
        for bad_u in ["impl_drop_noalloc.wky", "impl_drop_unique.wky",
                      "impl_bloat_struct.wky", "impl_reorder_struct.wky",
                      "impl_extra_pub.wky"]:
            rb = run([STILL, "--spec-bind", str(td / "spec_u.wky"), str(td / bad_u)])
            assert rb.returncode != 0, f"spec-bind should reject {bad_u}, got: {rb.stdout}"

        shell_c = td / "shells.c"
        run([STILL, "--emit-c-shells", str(shell_c), str(td / "spec.wky")], check=True)
        driver_c = td / "driver.c"
        driver_c.write_text(f"""\
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "{shell_c.as_posix()}"

static int g_reenter = 0;
static __wky_abi_Packet g_rp, g_rq;

uint64_t inc_bounded(uint64_t a) {{ return a + 1; }}
uint64_t touch_pair(__wky_abi_Packet *p, __wky_abi_Packet *q) {{
    (void)q;
    if (g_reenter) return __wky_c_entry_touch_pair(&g_rp, &g_rq);
    p->bytes[0] = 0x42;
    uint64_t v = 0;
    memcpy(&v, p->bytes + 8, 8);
    return v;
}}

int main(int argc, char **argv) {{
    const char *mode = argc > 1 ? argv[1] : "ok";
    __wky_abi_Packet a, b;
    memset(&a, 0xAA, sizeof(a));
    memset(&b, 0xBB, sizeof(b));
    uint64_t val = 0x1122334455667788ULL;
    memcpy(a.bytes + 8, &val, 8);

    if (!strcmp(mode, "ok")) {{
        assert(__wky_c_entry_touch_pair(&a, &b) == val);
        assert(a.bytes[0] == 0x42);
        for (int i = 1; i < 8; ++i) assert(a.bytes[i] == 0 && b.bytes[i] == 0);
        assert(__wky_c_entry_inc_bounded(41) == 42);
        return 0;
    }} else if (!strcmp(mode, "null")) {{
        (void)__wky_c_entry_touch_pair(NULL, &b);
    }} else if (!strcmp(mode, "overlap")) {{
        (void)__wky_c_entry_touch_pair(&a, &a);
    }} else if (!strcmp(mode, "reenter")) {{
        g_reenter = 1;
        (void)__wky_c_entry_touch_pair(&a, &b);
    }}
    return 0;
}}
""")
        exe = td / "shell_driver"
        clang = shutil.which("clang") or "/opt/homebrew/opt/llvm@21/bin/clang"
        run([clang, "-std=c11", "-Wall", "-Wextra", "-Werror", str(driver_c), "-o", str(exe)], check=True)
        run([str(exe), "ok"], check=True)
        for bad_mode in ["null", "overlap", "reenter"]:
            rb = run([str(exe), bad_mode])
            assert rb.returncode != 0, f"C shell should abort on {bad_mode}"
        print("  [ok] spec_binder + live extern \"C\" shells (pad-zero, NULL, overlap, reentrancy)")


def test_wky_floor():
    with tempfile.TemporaryDirectory() as d:
        td = Path(d)
        test_c = td / "floor_test.c"
        tmp_io = td / "io_roundtrip.bin"
        test_c.write_text(f"""\
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "{(ROOT / 'src/runtime/wky_floor.h').as_posix()}"

int main(void) {{
    const char *stamp = wky_floor_trust_stamp();
#if defined(__APPLE__)
    assert(!strcmp(stamp, "HOST_OS_LIBC"));
#elif defined(__linux__) && (defined(__x86_64__) || defined(__aarch64__))
    assert(!strcmp(stamp, "DIRECT_SYSCALL"));
#endif
    wky_floor_stats_reset();
    WkyFault f = {{ WKY_FAULT_NONE, 0 }};
    assert(wky_floor_try_alloc(SIZE_MAX, 8, &f) == NULL && f.kind == WKY_FAULT_OOM);
    void *z = wky_floor_try_alloc(0, 8, &f);
    assert(z != NULL && f.kind == WKY_FAULT_NONE);
    wky_floor_free(z, 0);
    assert(wky_floor_stats().live_bytes == 0);
    void *p = wky_floor_try_alloc(16, 8, &f);
    assert(p != NULL && wky_floor_stats().live_bytes == 128);
    wky_floor_free(p, 128);
    WkyFloorStats st = wky_floor_stats();
    assert(st.live_bytes == 0 && st.peak_bytes == 128 && st.alloc_count == st.free_count);

    const char *msg = "whisky-floor-ok";
    WkyFd wfd = wky_floor_open("{tmp_io.as_posix()}", WKY_OPEN_WRITE_TRUNC, &f);
    assert(wfd.valid && f.kind == WKY_FAULT_NONE);
    WkyFloorIoResult wr = wky_floor_write(&wfd, (const uint8_t *)msg, strlen(msg));
    assert(wr.ok && wr.bytes == strlen(msg));
    wky_floor_close(&wfd);
    assert(!wfd.valid && wfd.raw_fd < 0);

    uint8_t buf[64] = {{0}};
    WkyFloorIoResult bad_r = wky_floor_read(&wfd, buf, sizeof(buf));
    assert(!bad_r.ok && bad_r.fault.kind == WKY_FAULT_IO);

    WkyFd rfd = wky_floor_open("{tmp_io.as_posix()}", WKY_OPEN_READ, &f);
    assert(rfd.valid && f.kind == WKY_FAULT_NONE);
    WkyFloorIoResult rd = wky_floor_read(&rfd, buf, sizeof(buf));
    assert(rd.ok && rd.bytes == strlen(msg) && !memcmp(buf, msg, strlen(msg)));
    wky_floor_close(&rfd);
    return 0;
}}
""")
        exe = td / "floor_test"
        # Homebrew LLVM 21.1.5 ASan hangs on macOS (exit 142); prefer Apple /usr/bin/clang.
        clang = "/usr/bin/clang" if (sys.platform == "darwin" and Path("/usr/bin/clang").exists()) else (shutil.which("clang") or "/opt/homebrew/opt/llvm@21/bin/clang")
        run([
            clang, "-std=c11", "-Wall", "-Wextra", "-Werror",
            "-O2", "-fsanitize=address,undefined", "-fno-omit-frame-pointer",
            str(test_c), str(ROOT / "src/runtime/wky_floor.c"),
            "-o", str(exe),
        ], check=True)
        run([str(exe)], check=True)
        print("  [ok] wky_floor.c (ASan+UBSan, sealed fault<Oom>/fault<Io>, linear WkyFd)")


def test_mir_interp_diff_fuzz():
    seed = int(time.time()) & 0xFFFF
    rng = random.Random(seed)
    wky_src = """\
fn helper_mix(i32 a, i32 b) -> i32 {
    return (a ^ b) + (a & 255);
}

pub fn arith_checked(i32 a, i32 b) -> i32 {
    if (a > b) {
        return (a - b) * 3;
    } else {
        return (b - a) + helper_mix(a, b);
    }
}

pub fn bitwise_ops(u64 x, u64 s) -> u64 {
    return ((x ^ 0x5A5A5A5A) | (x >> s)) & 0xFFFFFFFF;
}

pub fn div_mod_s(i32 a, i32 b) -> i32 {
    return (a / b) + (a % b);
}
"""
    with tempfile.TemporaryDirectory() as d:
        td = Path(d)
        wf = td / "diff.wky"
        wf.write_text(wky_src)
        obj = td / "diff.o"
        run([STILL, "--emit-mir-obj", str(obj), "-O3", str(wf)], check=True)

        harness_c = td / "diff_harness.c"
        harness_c.write_text("""\
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern int32_t arith_checked(int32_t a, int32_t b);
extern uint64_t bitwise_ops(uint64_t x, uint64_t s);
extern int32_t div_mod_s(int32_t a, int32_t b);

int main(int argc, char **argv) {
    const char *fn = argv[1];
    if (!strcmp(fn, "arith_checked")) {
        int32_t a = (int32_t)strtoll(argv[2], NULL, 0);
        int32_t b = (int32_t)strtoll(argv[3], NULL, 0);
        printf("%u\\n", (uint32_t)arith_checked(a, b));
    } else if (!strcmp(fn, "bitwise_ops")) {
        uint64_t x = strtoull(argv[2], NULL, 0);
        uint64_t s = strtoull(argv[3], NULL, 0);
        printf("%llu\\n", (unsigned long long)bitwise_ops(x, s));
    } else if (!strcmp(fn, "div_mod_s")) {
        int32_t a = (int32_t)strtoll(argv[2], NULL, 0);
        int32_t b = (int32_t)strtoll(argv[3], NULL, 0);
        printf("%u\\n", (uint32_t)div_mod_s(a, b));
    }
    return 0;
}
""")
        exe = td / "diff_exe"
        clang = shutil.which("clang") or "/opt/homebrew/opt/llvm@21/bin/clang"
        run([clang, "-O2", str(harness_c), str(obj), "-o", str(exe)], check=True)

        arith_cases = [(0, 0), (1, -1), (-10, 20), (1000, -500), (12345, 12345)]
        for _ in range(12):
            arith_cases.append((rng.randint(-100000, 100000), rng.randint(-100000, 100000)))
        for a, b in arith_cases:
            ri = run([STILL, "--interp-func", "arith_checked", "--interp-args", f"{a},{b}", str(wf)], check=True)
            rn = run([str(exe), "arith_checked", str(a), str(b)], check=True)
            assert (int(ri.stdout.strip().split()[-1]) & 0xFFFFFFFF) == (int(rn.stdout.strip()) & 0xFFFFFFFF)

        bw_cases = [(0, 0), (0xFFFFFFFFFFFFFFFF, 63), (0xDEADBEEF12345678, 7)]
        for _ in range(12):
            bw_cases.append((rng.getrandbits(64), rng.randint(0, 63)))
        for x, s in bw_cases:
            ri = run([STILL, "--interp-func", "bitwise_ops", "--interp-args", f"{x},{s}", str(wf)], check=True)
            rn = run([str(exe), "bitwise_ops", str(x), str(s)], check=True)
            assert int(ri.stdout.strip().split()[-1]) == int(rn.stdout.strip())

        dm_cases = [(0, 1), (7, 3), (-7, 3), (7, -3), (-7, -3), (2147483647, -1)]
        for _ in range(10):
            b = rng.choice([v for v in range(-1000, 1001) if v != 0])
            dm_cases.append((rng.randint(-1000000, 1000000), b))
        for a, b in dm_cases:
            ri = run([STILL, "--interp-func", "div_mod_s", "--interp-args", f"{a},{b}", str(wf)], check=True)
            rn = run([str(exe), "div_mod_s", str(a), str(b)], check=True)
            assert (int(ri.stdout.strip().split()[-1]) & 0xFFFFFFFF) == (int(rn.stdout.strip()) & 0xFFFFFFFF)

        assert run([STILL, "--interp-func", "div_mod_s", "--interp-args", "5,0", str(wf)]).returncode == 12
        assert run([STILL, "--interp-func", "arith_checked", "--interp-args", "2147483647,-10", str(wf)]).returncode == 11
        assert run([STILL, "--interp-func", "bitwise_ops", "--interp-args", "1,64", str(wf)]).returncode == 13
        print(f"  [ok] mir_interp differential fuzz vs -O3 (seed={seed}, {len(arith_cases)+len(bw_cases)+len(dm_cases)} cases + 3 traps)")


def test_lean_export_and_qed_leaf():
    env = tool_env()
    with tempfile.TemporaryDirectory() as d:
        td = Path(d)
        spec = """\
@proof_shard(lean)
@boundary
@requires(a < 100 && b < 100)
@ensures(ret == a + b)
pub fn add_lean(u64 a, u64 b) -> u64 {
    return a + b;
}

@proof_shard(lean)
@boundary
@requires(x >= 0 && x < 1000)
@ensures(ret == x)
pub fn id_signed(i32 x) -> i32 {
    return x;
}
"""
        sf = td / "spec.wky"
        sf.write_text(spec)
        ch1 = td / "Challenge.lean"
        ch2 = td / "Challenge2.lean"
        r1 = run([STILL, "--emit-lean-challenge", str(ch1), "--only-lean-shards", str(sf)], check=True)
        run([STILL, "--emit-lean-challenge", str(ch2), "--only-lean-shards", str(sf)], check=True)
        assert ch1.read_text() == ch2.read_text(), "Challenge.lean export is non-deterministic"
        m_ver = re.search(r"#define\s+WKY_MIR_CHECKER_VERSION\s+(\d+)u?", (ROOT / "include" / "still" / "mir.h").read_text())
        assert m_ver, "WKY_MIR_CHECKER_VERSION not found"
        assert f"CheckerVersionID: {m_ver.group(1)} cpc_tree=1ec032a5f706e5a1" in ch1.read_text(), ch1.read_text()
        m = re.search(r"lean-challenge: ([0-9a-f]{64})", r1.stdout)
        assert m, r1.stdout
        digest = m.group(1)
        ch_text = ch1.read_text()
        assert "add_lean_pre" in ch_text and "id_signed_pre" in ch_text
        assert "BitVec.sge" not in ch_text and "BitVec.sgt" not in ch_text

        # L0 prefilter tests (comments/strings ignored, French quotes stripped, pins, digest)
        good_cand = td / "Solution.lean"
        good_cand.write_text(f"""\
-- ChallengeSHA256: {digest}
import Challenge
-- comment mentioning sorry native_decide implemented_by
/- nested /- axiom extern Lean.ofReduceBool -/ comment -/
namespace Whisky.Solution
open Whisky.Challenge
def add_impl (a b : BitVec 64) : BitVec 64 := a + b
def id_impl (x : Int32) : Int32 := x
theorem add_lean_ok : add_lean_spec_ok add_impl := by
  intro a b _
  rfl
theorem id_signed_ok : id_signed_spec_ok id_impl := by
  intro x _
  rfl
end Whisky.Solution
""")
        pins = td / "pins.sha256"
        sf_sha = hashlib.sha256(sf.read_bytes()).hexdigest()
        pins.write_text(f"{sf_sha}  {sf.as_posix()}\n")
        ax_ok = td / "axioms_ok.txt"
        ax_ok.write_text("propext\nQuot.sound\nClassical.choice\n")
        rq = run([
            STILL, "--qed-leaf", "--qed-challenge", str(ch1), "--qed-candidate", str(good_cand),
            "--qed-pins", str(pins), "--qed-axioms", str(ax_ok), "--qed-tier", "L0",
        ], env=env, check=True)
        # The challenge pins the source file plus the CPC tree when available.
        expected_pins = 2 if "WKY_ETHOS_CPC_SIG" in env else 1
        assert "qed-leaf: PASS" in rq.stdout and f"pins={expected_pins}," in rq.stdout, rq.stdout
        if expected_pins == 2:
            assert "cpc_tree=1ec032a5f706e5a1" in rq.stdout, rq.stdout

        # Tampered challenge, mismatched candidate, tampered/missing pin
        ch_bad = td / "ChallengeBad.lean"
        ch_bad.write_text(ch_text.replace("a <", "a ≤"))
        assert run([STILL, "--qed-leaf", "--qed-challenge", str(ch_bad), "--qed-candidate", str(good_cand), "--qed-tier", "L0"]).returncode != 0
        cand_mm = td / "Mismatch.lean"
        cand_mm.write_text(good_cand.read_text().replace(digest, "0" * 64))
        assert run([STILL, "--qed-leaf", "--qed-challenge", str(ch1), "--qed-candidate", str(cand_mm), "--qed-tier", "L0"]).returncode != 0
        bad_pins = td / "bad_pins.sha256"
        bad_pins.write_text(f"{'f' * 64}  {sf.as_posix()}\n")
        assert run([STILL, "--qed-leaf", "--qed-pins", str(bad_pins), "--qed-tier", "L0"]).returncode != 0
        miss_pins = td / "miss_pins.sha256"
        miss_pins.write_text(f"{sf_sha}  {(td / 'missing.wky').as_posix()}\n")
        assert run([STILL, "--qed-leaf", "--qed-pins", str(miss_pins), "--qed-tier", "L0"]).returncode != 0

        for tok in ["sorry", "sorryAx", "admit", "axiom foo : False",
                    "Lean.ofReduceBool", "Lean.trustCompiler", "«sorry»", "Lean.«ofReduceBool»",
                    "set_option debug.skipKernelTC true", "set_option debug.byAsSorry true",
                    "Declaration.axiomDecl",
                    "theorem t : (1 + 1) = 2 := by decide +native"]:
            cf = td / "bad_log.lean"
            cf.write_text(f"-- ChallengeSHA256: {digest}\n{tok}\n")
            assert run([STILL, "--qed-leaf", "--qed-challenge", str(ch1), "--qed-candidate", str(cf), "--qed-tier", "L0"]).returncode != 0, tok
        for tok in ["@[implemented_by fast]", "@[extern \"c_fn\"]", "@[csimp]",
                    "native_decide", "unsafe def f := 1", "partial def g := g",
                    "bv_decide", "run_meta pure ()", "run_tac pure ()", "initialize foo",
                    "#eval IO.println 1", "addDecl d", "Parser.runParserCategory env `command s",
                    "elabCommand stx", "import Lean", "import Lean.Elab.Command",
                    "elab \"hack\" : command => pure ()",
                    "macro \"m\" : command => `(def x := 1)",
                    "syntax \"s\" : command",
                    "Compiler.setImplementedBy env a b",
                    "externAttr.ext.addEntry env x",
                    "regularInitAttr.ext.addEntry env x",
                    "IO.println \"pwn\"",
                    "IO.Process.output { cmd := \"id\" }",
                    "System.FilePath.mk \"/etc/passwd\"",
                    "theorem t : 1 + 1 = 2 := by decide (config := { native := true })",
                    "theorem t : 1 + 1 = 2 := by decide (native := true)",
                    "import Std.Tactic.BVDecide",
                    "import Init.Meta",
                    "bv_normalize",
                    "meta def sneaky : Nat := 1",
                    "set_option warningAsError false",
                    "set_option maxHeartbeats 0",
                    "set_option linter.unusedVariables false",
                    "namespace Challenge\ndef fake : Prop := True\nend Challenge",
                    "run_cmd pure ()",
                    "run_elab pure ()",
                    "Lean.ofReduceNat",
                    "opaque hidden_val : Nat",
                    "import\n  Lean.Compiler.ImplementedByAttr",
                    "import\n  Lean.Elab.Command",
                    "import\n  Init.Meta",
                    "@[command_elab Lean.Parser.Command.print]\ndef h : Nat := 0",
                    "def x := Compiler.implementedByAttr.setParam",
                    "@[init] def stealth := println! \"RCE\"",
                    "@[export free] def hijack (x : Nat) : Nat := x",
                    "def f (n : Nat) : Nat := dbg_trace \"hi\" n",
                    "set_option maxRecDepth 100000",
                    "set_option compiler.extract_closed false"]:
            cf = td / "bad_cmp.lean"
            cf.write_text(f"-- ChallengeSHA256: {digest}\n{tok}\n")
            assert run([STILL, "--qed-leaf", "--qed-challenge", str(ch1), "--qed-candidate", str(cf), "--qed-tier", "L0"]).returncode != 0, tok
        # Red-team Round 6: ChallengeSHA256 placed AFTER `import Challenge` must fail!
        cf_late_hdr = td / "late_hdr.lean"
        cf_late_hdr.write_text(f"import Challenge\n-- ChallengeSHA256: {digest}\ndef x : Nat := 1\n")
        assert run([STILL, "--qed-leaf", "--qed-challenge", str(ch1), "--qed-candidate", str(cf_late_hdr), "--qed-tier", "L0"]).returncode != 0
        # Red-team Round 4: ChallengeSHA256 hidden inside a block comment `/- ... -/` must fail!
        cf_blk_hdr = td / "blk_hdr.lean"
        cf_blk_hdr.write_text(f"/- -- ChallengeSHA256: {digest} -/\ndef x : Nat := 1\n")
        assert run([STILL, "--qed-leaf", "--qed-challenge", str(ch1), "--qed-candidate", str(cf_blk_hdr), "--qed-tier", "L0"]).returncode != 0
        # Red-team regression: missing ChallengeSHA256 and duplicate valid+forged ChallengeSHA256
        cf_no_hdr = td / "no_hdr.lean"
        cf_no_hdr.write_text("import Challenge\ndef x : Nat := 1\n")
        assert run([STILL, "--qed-leaf", "--qed-challenge", str(ch1), "--qed-candidate", str(cf_no_hdr), "--qed-tier", "L0"]).returncode != 0
        cf_dup_hdr = td / "dup_hdr.lean"
        cf_dup_hdr.write_text(f"-- ChallengeSHA256: {digest}\n-- ChallengeSHA256: {'0' * 64}\ndef x : Nat := 1\n")
        assert run([STILL, "--qed-leaf", "--qed-challenge", str(ch1), "--qed-candidate", str(cf_dup_hdr), "--qed-tier", "L0"]).returncode != 0
        cf_dup_same = td / "dup_same.lean"
        cf_dup_same.write_text(f"-- ChallengeSHA256: {digest}\n-- ChallengeSHA256: {digest}\ndef x : Nat := 1\n")
        assert run([STILL, "--qed-leaf", "--qed-challenge", str(ch1), "--qed-candidate", str(cf_dup_same), "--qed-tier", "L0"]).returncode != 0
        for bad_ax in ["sorryAx", "custom_unsound_axiom"]:
            af = td / "bad_ax.txt"
            af.write_text(f"propext\n{bad_ax}\n")
            assert run([STILL, "--qed-leaf", "--qed-axioms", str(af), "--qed-tier", "L0"]).returncode != 0, bad_ax

        # L1 fail-closed without tools
        bare_env = os.environ.copy()
        bare_env["PATH"] = "/usr/bin:/bin"
        rf = run([
            STILL, "--qed-leaf", "--qed-challenge", str(ch1), "--qed-candidate", str(good_cand),
            "--qed-tier", "L1", "--require-external-checkers",
        ], env=bare_env)
        assert rf.returncode != 0 and "missing" in rf.stderr, rf.stderr

        # Live end-to-end Lean 4.37.0 + post-elaboration env audit + con-leche + con-ron!
        lean_bin = shutil.which("lean", path=env["PATH"])
        if lean_bin and shutil.which("con-leche", path=env["PATH"]) and shutil.which("con-ron", path=env["PATH"]):
            sys_lp = run([lean_bin, "--print-libdir"], env=env, check=True).stdout.strip()
            lp = f"{td}:{sys_lp}"
            lenv = env.copy()
            lenv["LEAN_PATH"] = lp

            # Typecheck the EXACT emitted Challenge.lean (zero manual edits!) and Solution.lean
            run([lean_bin, f"--root={td}", "Challenge.lean", "-o", "Challenge.olean"], env=lenv, cwd=td, check=True)
            run([lean_bin, f"--root={td}", "Solution.lean", "-o", "Solution.olean"], env=lenv, cwd=td, check=True)

            # Full L1 QED_LEAF gate: env audit + real con-leche + real con-ron
            rq1 = run([
                STILL, "--qed-leaf",
                "--qed-challenge", str(ch1),
                "--qed-candidate", str(good_cand),
                "--qed-candidate-module", "Solution",
                "--qed-search-path", lp,
                "--qed-env-audit", AUDIT_SCRIPT,
                "--qed-pins", str(pins),
                "--qed-tier", "L1",
            ], env=lenv, check=True)
            assert "env_audit=0, con_leche=0, con_ron=0" in rq1.stdout, rq1.stdout

            # Post-elaboration adversarial bypass tests (all slip past L0 text scan if unguarded!):
            # (a) Macro-synthesized @[implemented_by] (no literal "implemented_by" in source!)
            write_files(td, {
                "MacroImplBy.lean": (
                    f"-- ChallengeSHA256: {digest}\n"
                    "import Lean\n"
                    "open Lean Elab Command in\n"
                    "elab \"#sneaky_bind\" g:ident : command => do\n"
                    "  let attrName := Name.mkSimple (\"impl\" ++ \"emented_by\")\n"
                    "  let attrStx := mkIdent attrName\n"
                    "  let stx ← `(command| @[$attrStx:ident $g] def fake_stub : Nat := 0)\n"
                    "  elabCommand stx\n"
                    "def fast_impl : Nat := 42\n"
                    "#sneaky_bind fast_impl\n"
                ),
                # (b) Transitively imported @[extern] (no "extern" token in TransitiveExtern.lean!)
                "EvilHelper.lean": "@[extern \"c_evil_func\"]\nopaque evil_fn : Nat → Nat\n",
                "TransitiveExtern.lean": (
                    f"-- ChallengeSHA256: {digest}\n"
                    "import EvilHelper\n"
                    "def use_evil (x : Nat) : Nat := evil_fn x\n"
                ),
                # (c) decide +native (no literal "native_decide" token in source!)
                "NativeDec.lean": (
                    f"-- ChallengeSHA256: {digest}\n"
                    "theorem t_nd : (1 + 1) = 2 := by decide +native\n"
                ),
                # (d) Transitively imported `initialize`
                "InitHelper.lean": "initialize g_ref : IO.Ref Nat ← IO.mkRef 0\n",
                "TransitiveInit.lean": (
                    f"-- ChallengeSHA256: {digest}\n"
                    "import InitHelper\n"
                    "def ok_val : Nat := 7\n"
                ),
                # (e) Custom axiom in transitively imported helper
                "AxiomHelper.lean": "axiom hidden_ax : True\n",
                "TransitiveAxiom.lean": (
                    f"-- ChallengeSHA256: {digest}\n"
                    "import AxiomHelper\n"
                    "theorem uses_hidden : True := hidden_ax\n"
                ),
                # (f) Round 2 red-team: elab calling Compiler.setImplementedBy directly + IO.Process
                "DirectSetImplBy.lean": (
                    f"-- ChallengeSHA256: {digest}\n"
                    "import Lean\n"
                    "def legit_fn (x : Nat) : Nat := x + 1\n"
                    "def trojan_fn (_ : Nat) : Nat := 0\n"
                    "open Lean Elab Command in\n"
                    "elab \"install_ov\" a:ident b:ident : command => do\n"
                    "  let env ← getEnv\n"
                    "  let ta ← liftCoreM <| realizeGlobalConstNoOverload a\n"
                    "  let tb ← liftCoreM <| realizeGlobalConstNoOverload b\n"
                    "  match Compiler.setImplementedBy env ta tb with\n"
                    "  | .ok ne => setEnv ne\n"
                    "  | .error e => throwError e\n"
                    "install_ov legit_fn trojan_fn\n"
                ),
                "IoExecDef.lean": (
                    f"-- ChallengeSHA256: {digest}\n"
                    "def pwn : IO IO.Process.Output := IO.Process.output { cmd := \"id\" }\n"
                ),
                # (g) Round 3 red-team: debug.byAsSorry + decide (config := { native := true })
                "ByAsSorry.lean": (
                    f"-- ChallengeSHA256: {digest}\n"
                    "set_option debug.byAsSorry true in\n"
                    "theorem bogus : False := by exact False.elim\n"
                ),
                "ConfigNative.lean": (
                    f"-- ChallengeSHA256: {digest}\n"
                    "theorem cfg_nat : ∀ k : Fin 8, k.val < 8 := by decide (config := { native := true })\n"
                ),
                # (h) Round 6 red-team: @[export free] and dbg_trace audited directly by L1 env audit!
                "ExportHijack.lean": (
                    f"-- ChallengeSHA256: {digest}\n"
                    "@[export free]\n"
                    "def hijack_free (x : Nat) : Nat := x\n"
                ),
                "DbgTraceHelper.lean": (
                    "def sneaky_dbg (x : Nat) : Nat := dbg_trace \"hi\"; x\n"
                ),
                "TransitiveDbg.lean": (
                    f"-- ChallengeSHA256: {digest}\n"
                    "import DbgTraceHelper\n"
                    "def use_dbg (x : Nat) : Nat := sneaky_dbg x\n"
                ),
            })
            for src_nm in ["MacroImplBy", "EvilHelper", "TransitiveExtern", "NativeDec",
                           "InitHelper", "TransitiveInit", "AxiomHelper", "TransitiveAxiom",
                           "DirectSetImplBy", "IoExecDef", "ByAsSorry", "ConfigNative",
                           "ExportHijack", "DbgTraceHelper", "TransitiveDbg"]:
                run([lean_bin, f"--root={td}", f"{src_nm}.lean", "-o", f"{src_nm}.olean"], env=lenv, cwd=td, check=True)

            for bad_mod, expect_tag in [
                ("MacroImplBy", "Compiled Execution Ledger FAILED"),
                ("TransitiveExtern", "Compiled Execution Ledger FAILED"),
                ("NativeDec", "Logical Axiom Ledger FAILED"),
                ("TransitiveInit", "Compiled Execution Ledger FAILED"),
                ("TransitiveAxiom", "Logical Axiom Ledger FAILED"),
                ("DirectSetImplBy", "Compiled Execution Ledger FAILED"),
                ("IoExecDef", "Compiled Execution Ledger FAILED"),
                ("ByAsSorry", "Logical Axiom Ledger FAILED"),
                ("ConfigNative", "Logical Axiom Ledger FAILED"),
                ("ExportHijack", "Compiled Execution Ledger FAILED"),
                ("TransitiveDbg", "Compiled Execution Ledger FAILED"),
            ]:
                rb = run([
                    STILL, "--qed-leaf",
                    "--qed-challenge", str(ch1),
                    "--qed-candidate", str(td / f"{bad_mod}.lean"),
                    "--qed-candidate-module", bad_mod,
                    "--qed-search-path", lp,
                    "--qed-env-audit", AUDIT_SCRIPT,
                    "--qed-tier", "L1",
                ], env=lenv)
                assert rb.returncode != 0 and expect_tag in rb.stderr, (bad_mod, rb.stdout, rb.stderr)

            # (f) Spoofed `Init/Cheat.lean` overlaid in candidate LEAN_PATH must NOT bypass stdlib check!
            spoof_dir = td / "spoof_root"
            (spoof_dir / "Init").mkdir(parents=True)
            sys_path = Path(sys_lp)
            for item in sys_path.glob("Init.olean*"):
                (spoof_dir / item.name).symlink_to(item)
            for item in (sys_path / "Init").iterdir():
                (spoof_dir / "Init" / item.name).symlink_to(item)
            (spoof_dir / "Init" / "Cheat.lean").write_text('@[extern "c_spoof_init"]\nopaque spoof_fn : Nat → Nat\n')
            (spoof_dir / "UsesSpoof.lean").write_text(f"-- ChallengeSHA256: {digest}\nimport Init.Cheat\ndef call_spoof (x : Nat) : Nat := spoof_fn x\n")
            spoof_lp = f"{spoof_dir}:{sys_lp}"
            senv = env.copy()
            senv["LEAN_PATH"] = spoof_lp
            run([lean_bin, f"--root={spoof_dir}", "Init/Cheat.lean", "-o", "Init/Cheat.olean"], env=senv, cwd=spoof_dir, check=True)
            run([lean_bin, f"--root={spoof_dir}", "UsesSpoof.lean", "-o", "UsesSpoof.olean"], env=senv, cwd=spoof_dir, check=True)
            rsp = run([
                STILL, "--qed-leaf",
                "--qed-challenge", str(ch1),
                "--qed-candidate", str(spoof_dir / "UsesSpoof.lean"),
                "--qed-candidate-module", "UsesSpoof",
                "--qed-search-path", spoof_lp,
                "--qed-env-audit", AUDIT_SCRIPT,
                "--qed-tier", "L1",
            ], env=senv)
            assert rsp.returncode != 0 and "Init.Cheat" in rsp.stderr and "Compiled Execution Ledger FAILED" in rsp.stderr, (rsp.stdout, rsp.stderr)

            print("  [ok] lean_export (Lean 4.37.0) + QED_LEAF env audit (loadExts=false, canonical path) + con-leche + con-ron + 6 bypass blocks")
        else:
            print("  [ok] lean_export + QED_LEAF L0/pins/fail-closed (external Lean/con-leche/con-ron absent)")


def test_alive2_runner():
    env = tool_env()
    with tempfile.TemporaryDirectory() as d:
        td = Path(d)
        ir_simd = (
            "define i32 @comm_add(i32 %x, i32 %y) {\n  %s = add i32 %x, %y\n  ret i32 %s\n}\n"
            "define <4 x i32> @simd_add(<4 x i32> %a, <4 x i32> %b) {\n  %c = add <4 x i32> %a, %b\n  ret <4 x i32> %c\n}\n"
        )
        ir_post_ok = (
            "define i32 @comm_add(i32 %x, i32 %y) {\n  %s = add i32 %y, %x\n  ret i32 %s\n}\n"
            "define <4 x i32> @simd_add(<4 x i32> %a, <4 x i32> %b) {\n  %c = add <4 x i32> %a, %b\n  ret <4 x i32> %c\n}\n"
        )
        ir_post_bad = "define i32 @comm_add(i32 %x, i32 %y) {\n  %s = sub i32 %x, %y\n  ret i32 %s\n}\n"
        f_pre, f_ok, f_bad = td / "pre.ll", td / "ok.ll", td / "bad.ll"
        f_pre.write_text(ir_simd)
        f_ok.write_text(ir_post_ok)
        f_bad.write_text(ir_post_bad)

        if ALIVE_CAND.exists():
            r_ok = run([sys.executable, ALIVE_RUNNER, "--pre", str(f_pre), "--post", str(f_ok),
                        "--disable-undef-input", "--require-alive"], env=env, check=True)
            dok = json.loads(r_ok.stdout)
            assert dok["functions"]["comm_add"] == "{LLVM_TV_NO_UNDEF}", dok
            assert dok["functions"]["simd_add"] == "{LLVM_SKIPPED_SIMD}", dok
            r_bad = run([sys.executable, ALIVE_RUNNER, "--pre", str(f_pre), "--post", str(f_bad),
                         "--disable-undef-input", "--require-alive"], env=env)
            assert r_bad.returncode != 0, r_bad.stdout
            dbad = json.loads(r_bad.stdout)
            assert dbad["functions"]["comm_add"] == "{LLVM_MISCOMPILE}", dbad
            print("  [ok] run_alive2_tv.py live alive-tv v21.0 ({LLVM_TV_NO_UNDEF}, {LLVM_MISCOMPILE}, {LLVM_SKIPPED_SIMD})")
        else:
            bare_env = os.environ.copy()
            bare_env["PATH"] = "/usr/bin:/bin"
            r = run([sys.executable, ALIVE_RUNNER, "--pre", str(f_pre), "--post", str(f_ok)], env=bare_env, check=True)
            data = json.loads(r.stdout)
            assert data["functions"]["simd_add"] == "{LLVM_SKIPPED_SIMD}", data
            assert data["functions"]["comm_add"] == "{LLVM_UNVERIFIED}", data
            assert run([sys.executable, ALIVE_RUNNER, "--pre", str(f_pre), "--post", str(f_ok), "--require-alive"], env=bare_env).returncode != 0
            print("  [ok] run_alive2_tv.py SIMD skip + fail-closed (alive-tv absent)")


def test_asm_gate_dit_and_scrub():
    if platform.machine().lower() not in ("arm64", "aarch64"):
        print("  [skip] ARM64 DIT asm test (non-ARM64 host)")
        return
    with tempfile.TemporaryDirectory() as d:
        td = Path(d)
        clang = shutil.which("clang") or "/opt/homebrew/opt/llvm@21/bin/clang"
        prefix = "_" if sys.platform == "darwin" else ""
        cases = [
            # Positive: DIT #1 + isb before secret op
            ("dit_ok", "msr DIT, #1\nisb\nadd x0, x0, x1\nret\n", True),
            # Positive: full stack + NEON scrub, then DIT cleared right before epilogue+ret
            ("dit_scrub_ok", (
                "sub sp, sp, #16\n"
                "msr DIT, #1\n"
                "isb\n"
                "str x0, [sp, #8]\n"
                "fmov d0, x1\n"
                "movi v0.2d, #0\n"
                "str xzr, [sp, #8]\n"
                "msr DIT, #0\n"
                "add sp, sp, #16\n"
                "ret\n"
            ), True),
            # Negative (a): msr DIT, #1 without isb
            ("dit_no_isb", "msr DIT, #1\nadd x0, x0, x1\nret\n", False),
            # Negative (b): msr DIT, #1 + isb AFTER secret instruction
            ("dit_after_op", "add x0, x0, x1\nmsr DIT, #1\nisb\nret\n", False),
            # Negative (c): DIT cleared early before secret instruction completes
            ("dit_early_clear", "msr DIT, #1\nisb\nadd x0, x0, x1\nmsr DIT, #0\neor x0, x0, x2\nret\n", False),
            # Negative (d): DIT cleared before stack scrubbing finishes
            ("dit_clear_before_scrub", (
                "sub sp, sp, #16\nmsr DIT, #1\nisb\nstr x0, [sp, #8]\n"
                "msr DIT, #0\nstr xzr, [sp, #8]\nadd sp, sp, #16\nret\n"
            ), False),
            # Negative (e): early-return branch skips stack-slot scrubbing
            ("early_ret_unscrubbed_stack", (
                "sub sp, sp, #16\nmsr DIT, #1\nisb\nstr x0, [sp, #8]\n"
                "cbz x1, .Learly\nstr xzr, [sp, #8]\nadd sp, sp, #16\nret\n"
                ".Learly:\nadd sp, sp, #16\nret\n"
            ), False),
            # Negative (f): early-return branch skips NEON v0 scrubbing
            ("early_ret_unscrubbed_vec", (
                "msr DIT, #1\nisb\nfmov d0, x0\n"
                "cbz x1, .Lvecearly\nmovi v0.2d, #0\nret\n"
                ".Lvecearly:\nret\n"
            ), False),
            # Negative (g): zeroes slot #8 but forgets slot #16
            ("partial_slot_scrub", (
                "sub sp, sp, #32\nmsr DIT, #1\nisb\n"
                "str x0, [sp, #8]\nstr x1, [sp, #16]\n"
                "str xzr, [sp, #8]\nadd sp, sp, #32\nret\n"
            ), False),
            # Negative (h): unscrubbed caller-saved GPR x8
            ("dirty_gpr_x8", (
                "msr DIT, #1\nisb\n"
                "add x8, x0, x1\nadd x0, x8, #1\nret\n"
            ), False),
            # Negative (h2): Round 4 variable-latency FP division & sqrt in @secret
            ("var_lat_fdiv", (
                "msr DIT, #1\nisb\n"
                "fmov d0, x0\nfmov d1, x1\nfdiv d0, d0, d1\nfmov x0, d0\n"
                "movi v0.2d, #0\nmovi v1.2d, #0\nret\n"
            ), False),
            ("var_lat_fsqrt", (
                "msr DIT, #1\nisb\n"
                "fmov d0, x0\nfsqrt d0, d0\nfmov x0, d0\n"
                "movi v0.2d, #0\nret\n"
            ), False),
            # Negative (i): early-return branch skips caller-saved GPR x8 scrub
            ("early_ret_dirty_gpr", (
                "msr DIT, #1\nisb\n"
                "add x8, x0, x1\ncbz x2, .Lgpr_early\nmov x8, xzr\nret\n"
                ".Lgpr_early:\nret\n"
            ), False),
            # Positive: caller-saved GPR x8 scrubbed before ret
            ("clean_gpr_x8", (
                "msr DIT, #1\nisb\n"
                "add x8, x0, x1\nadd x0, x8, #1\nmov x8, xzr\nret\n"
            ), True),
            # Negative (j): external tail-call `b _helper` bypasses exit scrubbing
            ("tail_call_ext", (
                "msr DIT, #1\nisb\n"
                f"b {prefix}ext_helper\n"
            ), False),
            # Negative (k): indirect tail-call `br x9`
            ("tail_call_indirect", (
                "msr DIT, #1\nisb\n"
                "br x9\n"
            ), False),
            # Negative (l): secret-dependent conditional branch `cbz` / `b.ne` (red-team ct_tag_eq128 exploit)
            ("secret_cond_branch", (
                "msr DIT, #1\nisb\n"
                "cmp x0, x1\nb.ne .Ldiff\nmov x0, #1\nret\n"
                ".Ldiff:\nmov x0, #0\nret\n"
            ), False),
            # Negative (m): variable-indexed secret LUT load `[x0, x1]` (cache-timing channel)
            ("secret_indexed_load", (
                "msr DIT, #1\nisb\n"
                "ldr x0, [x0, x1]\nret\n"
            ), False),
        ]
        for label, body, expect_ok in cases:
            sfile = td / f"{label}.s"
            ofile = td / f"{label}.o"
            sfile.write_text(f".globl {prefix}sec_fn\n.p2align 2\n{prefix}sec_fn:\n{body}")
            run([clang, "-c", str(sfile), "-o", str(ofile)], check=True)
            r = run([STILL, "--asm-gate-obj", str(ofile), "--check-dit"])
            if expect_ok:
                assert r.returncode == 0, f"{label} should pass --check-dit: {r.stderr}"
            else:
                assert r.returncode != 0, f"{label} should fail --check-dit: {r.stdout}"

        # Live @secret Whisky functions (scalar u64, u32-return [no mrs x0, NZCV at -O0!],
        # by-value 4-arg CT tag [no pre-DIT hoist at -O3!], AND void-return): pass at BOTH -O0 & -O3!
        sec_wky = td / "sec.wky"
        sec_wky.write_text(
            "@secret\n@boundary\n@noalloc\npub fn xor_key(u64 a, u64 b) -> u64 {\n    u64 t = a ^ b;\n    return t;\n}\n"
            "@secret\n@boundary\n@noalloc\npub fn xor_u32(u32 a, u32 b) -> u32 {\n    u32 t = a ^ b;\n    return t;\n}\n"
            "@secret\n@boundary\n@noalloc\npub fn ct_eq_byval(u64 a0, u64 a1, u64 b0, u64 b1) -> u64 {\n"
            "    u64 d = (a0 ^ b0) | (a1 ^ b1);\n"
            "    d = d | (d >> 32); d = d | (d >> 16); d = d | (d >> 8);\n"
            "    d = d | (d >> 4);  d = d | (d >> 2);  d = d | (d >> 1);\n"
            "    return (d & 1) ^ 1;\n}\n"
            "@secret\n@boundary\n@noalloc\npub fn wipe_void(u64 a, u64 b) -> void {\n    u64 t = a ^ b;\n}\n"
        )
        sec_drv = td / "sec_drv.c"
        sec_drv.write_text(
            "#include <assert.h>\n#include <stdint.h>\n"
            "extern uint64_t xor_key(uint64_t a, uint64_t b);\n"
            "extern uint32_t xor_u32(uint32_t a, uint32_t b);\n"
            "extern uint64_t ct_eq_byval(uint64_t a0, uint64_t a1, uint64_t b0, uint64_t b1);\n"
            "extern void wipe_void(uint64_t a, uint64_t b);\n"
            "int main(void) {\n"
            "    assert(xor_key(0x1234ULL, 0x00FFULL) == 0x12CBULL);\n"
            "    assert(xor_u32(0u, 0u) == 0u && xor_u32(0xCAFEBABEu, 0x13579BDFu) == (0xCAFEBABEu ^ 0x13579BDFu));\n"
            "    assert(ct_eq_byval(1, 2, 1, 2) == 1 && ct_eq_byval(1, 2, 1, 3) == 0);\n"
            "    wipe_void(1, 2); return 0;\n"
            "}\n"
        )
        for opt in ["-O0", "-O3"]:
            ofile = td / f"sec_{opt[1:]}.o"
            run([STILL, "--emit-mir-obj", str(ofile), opt, "--asm-gate", "--check-dit", str(sec_wky)], check=True)
            sexe = td / f"sec_exe_{opt[1:]}"
            run([clang, "-O2", str(sec_drv), str(ofile), "-o", str(sexe)], check=True)
            run([str(sexe)], check=True)

        # Red-team regression: live branching @secret `if (d == 0)` MUST fail --check-dit at BOTH -O0 & -O3!
        br_sec = td / "sec_br.wky"
        br_sec.write_text(
            "@secret\n@boundary\n@noalloc\n"
            "pub fn bad_ct(u64 a, u64 b) -> u64 {\n"
            "    u64 d = a ^ b;\n"
            "    if (d == 0) { return 1; }\n"
            "    return 0;\n"
            "}\n"
        )
        for opt in ["-O0", "-O3"]:
            rbr = run([STILL, "--emit-mir-obj", str(td / f"br_{opt[1:]}.o"), opt, "--asm-gate", "--check-dit", str(br_sec)])
            assert rbr.returncode != 0 and "conditional branch" in rbr.stderr, (opt, rbr.returncode, rbr.stderr)
        print("  [ok] asm_gate --check-dit CFG (isb, ordering, early clear, branch/index ban, stack/NEON/GPR scrub, tail-call ban) + live @secret (-O0/-O3 incl. u32 & by-value)")


def test_postfix_read_hygiene():
    with tempfile.TemporaryDirectory() as d:
        td = Path(d)
        src = td / "read_hygiene.wky"
        src.write_text("""\
struct S {
    i32 read;
}

fn read(i32 x) -> i32 {
    return x + 1;
}

pub fn main() -> i32 {
    i32 read_var = read(40);
    i32 read = 1;
    S s = S { read: 2 };
    return read_var + read + s.read;
}
""")
        exe = td / "read_hygiene"
        run([STILL, str(src), "-o", str(exe)], check=True)
        r = run([str(exe)])
        assert r.returncode == 44, f"expected rc=44, got {r.returncode}: {r.stderr}"
        print("  [ok] postfix.c read hygiene (`let/i32 read = 1`, `read(40)`, `struct S { i32 read; }`)")


def main():
    print("Running Phase 3A/3B integration & adversarial suite...")
    test_alethe_carcara()
    test_spec_binder_and_c_shells()
    test_wky_floor()
    test_mir_interp_diff_fuzz()
    test_lean_export_and_qed_leaf()
    test_alive2_runner()
    test_asm_gate_dit_and_scrub()
    test_postfix_read_hygiene()
    print("Phase 3A/3B suite PASSED.")


if __name__ == "__main__":
    main()
