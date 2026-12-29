#!/usr/bin/env python3
"""Phase 5 — Production Builds, Untrusted VC Cache v4, API Compat, Release Policy & Manifest Suite.

Tests every Phase 5 exit-gate requirement from WHISKY_PLAN.md:
  1. Modular VC cache v4 invalidation (private body edit keeps caller cached;
     callee taint/effect edit invalidates caller; v3 stale shard, swapped shard,
     and draft shard fail closed; --release ignores populated/poisoned cache).
  2. API compatibility (stronger @requires, new error/fault return, param access-mode
     change, loosened @max_stack, new transitive extern FFI, and distinct
     unknown_compatibility escalation).
  3. --release + --release-policy + --emit-release-manifest (artifact SHA-256 binding,
     source SHA-256 binding, policy violations fail closed & remove unapproved artifact,
     --draft & --bounds-check=never forbidden, clean vs poisoned-cache release agreement).
  4. Separated build/verifier/manifest/artifact metrics.
"""

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
STILL = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT / "build-cmake" / "still"


def build_env():
    env = os.environ.copy()
    env.pop("WKY_NO_VC_CACHE", None)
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


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def parse_cache_stats(stdout: str):
    m = re.search(
        r"vc-cache: hits=(\d+) misses=(\d+) writes=(\d+) funcs=(\d+) proved_insns=(\d+) obligations=(\d+)",
        stdout,
    )
    assert m, f"missing vc-cache stats:\n{stdout}"
    return tuple(int(m.group(i)) for i in range(1, 7))


def run(args: list[str], env=None):
    return subprocess.run([str(STILL)] + args, capture_output=True, text=True, env=env or ENV)


def test_vc_cache_v4_hardening(td: Path):
    cdir = td / "cache_v4"
    src = td / "mod2.wky"
    base_src = """
@boundary
@no_abort
@requires(x >= 0 && x < 100)
@ensures(ret == x + 2)
pub fn i32 leaf(i32 x) {
    return x + 2;
}

@boundary
@no_abort
@requires(a >= 0 && a < 50)
@ensures(ret == a + 3)
pub fn i32 caller(i32 a) {
    return leaf(a) + 1;
}
"""
    src.write_text(base_src)
    r0 = run(["--verify-contracts", "--vc-cache-stats", f"--vc-cache-dir={cdir}", str(src)])
    assert r0.returncode == 0, (r0.stdout, r0.stderr)
    h, m, w, f, _, _ = parse_cache_stats(r0.stdout)
    assert (f, h, m, w) == (2, 0, 2, 2), (f, h, m, w)

    # 1. Private body change in leaf (same signature & contract) -> caller stays cached (1h/1m)!
    priv_src = base_src.replace("return x + 2;", "i32 t = x + 1;\n    return t + 1;")
    src.write_text(priv_src)
    r1 = run(["--verify-contracts", "--vc-cache-stats", f"--vc-cache-dir={cdir}", str(src)])
    assert r1.returncode == 0, (r1.stdout, r1.stderr)
    h, m, w, f, _, _ = parse_cache_stats(r1.stdout)
    assert (f, h, m, w) == (2, 1, 1, 1), (f, h, m, w)

    # 2. Verify shard schema v4 contains edition, abi, fn_taint, fn_eff, cpc_sig, cpc_tree
    shards = sorted(cdir.glob("*.wvc"))
    assert len(shards) == 3, shards  # original leaf + refactored leaf + caller
    txt0 = shards[0].read_text()
    for field in ("wky_vc_shard v4", "edition=", "abi=", "draft=", "verify_all=", "fn_taint=", "fn_eff=", "cpc_sig=", "cpc_tree="):
        assert field in txt0, f"missing {field} in shard:\n{txt0}"

    # 3. Transitive effect/taint change inside leaf without changing @requires/@ensures invalidates caller!
    cdir_eff = td / "cache_eff"
    src_eff = td / "mod_eff.wky"
    eff_base = """
@boundary
@no_abort
@requires(x >= 0 && x < 100)
@ensures(ret == x + 1)
pub fn i32 leaf(i32 x) {
    return x + 1;
}
@no_abort
@requires(a >= 0 && a < 50)
@ensures(ret == a + 2)
pub fn i32 caller(i32 a) {
    return leaf(a) + 1;
}
"""
    src_eff.write_text(eff_base)
    assert run(["--verify-contracts", f"--vc-cache-dir={cdir_eff}", str(src_eff)]).returncode == 0
    # Add @effects(stdout) on leaf -> changes caller's transitive fn_eff!
    src_eff.write_text(eff_base.replace("pub fn i32 leaf", "@effects(stdout)\npub fn i32 leaf"))
    r_eff = run(["--verify-contracts", "--vc-cache-stats", f"--vc-cache-dir={cdir_eff}", str(src_eff)])
    assert r_eff.returncode == 0, (r_eff.stdout, r_eff.stderr)
    h, m, w, f, _, _ = parse_cache_stats(r_eff.stdout)
    assert (f, h, m, w) == (2, 0, 2, 2), f"transitive effect change failed to invalidate caller: {(f, h, m, w)}"

    # 4. Swapped shard attack (copy leaf's shard contents onto caller's key filename) MUST fail closed!
    cdir_swap = td / "cache_swap"
    src.write_text(base_src)
    assert run(["--verify-contracts", f"--vc-cache-dir={cdir_swap}", str(src)]).returncode == 0
    sw_shards = sorted(cdir_swap.glob("*.wvc"))
    assert len(sw_shards) == 2
    sw_shards[0].write_text(sw_shards[1].read_text())
    r_sw = run(["--verify-contracts", f"--vc-cache-dir={cdir_swap}", str(src)])
    assert r_sw.returncode != 0 and "integrity FAILED" in r_sw.stderr, (r_sw.stdout, r_sw.stderr)

    # 5. Legacy v3 shard placed at valid key filename MUST fail closed!
    sw_shards[0].write_text(sw_shards[1].read_text().replace("wky_vc_shard v4", "wky_vc_shard v3"))
    r_v3 = run(["--verify-contracts", f"--vc-cache-dir={cdir_swap}", str(src)])
    assert r_v3.returncode != 0 and "integrity FAILED" in r_v3.stderr, (r_v3.stdout, r_v3.stderr)

    # 6. Draft shard cannot satisfy non-draft verification (separate key + verified header)
    cdir_dr = td / "cache_draft"
    r_d1 = run(["--verify-contracts", "--draft", "--vc-cache-stats", f"--vc-cache-dir={cdir_dr}", str(src)])
    assert r_d1.returncode == 0, (r_d1.stdout, r_d1.stderr)
    r_nd = run(["--verify-contracts", "--vc-cache-stats", f"--vc-cache-dir={cdir_dr}", str(src)])
    assert r_nd.returncode == 0, (r_nd.stdout, r_nd.stderr)
    h, m, w, f, _, _ = parse_cache_stats(r_nd.stdout)
    assert (f, h, m, w) == (2, 0, 2, 2), f"draft shard leaked into non-draft verify: {(f, h, m, w)}"

    print("  [ok] VC cache v4 (private-edit reuse, transitive effect inv, swap/v3 fail-closed, draft isolation)")


def test_api_compatibility(td: Path):
    base = td / "api_base.wky"
    base.write_text("""
@boundary
@no_abort
@max_stack(128)
@requires(x >= 0 && x < 100)
@ensures(ret == x + 1)
pub fn i32 inc(i32 x) {
    return x + 1;
}
""")
    # 1. Stronger precondition rejected
    stronger = td / "api_stronger.wky"
    stronger.write_text(base.read_text().replace("x < 100", "x < 50"))
    r = run(["--anchor-base", str(base), str(stronger)])
    assert r.returncode != 0 and "breaking_delta" in r.stderr, (r.stdout, r.stderr)

    # 2. Newly introduced error/fault return rejected
    fault_new = td / "api_fault.wky"
    fault_new.write_text("""
@boundary
@no_abort
@max_stack(128)
@requires(x >= 0 && x < 100)
@ensures(ret == x + 1)
pub fn i32 inc(i32 x) {
    if (x == 99) { return err(1); }
    return x + 1;
}
""")
    r_flt = run(["--anchor-base", str(base), str(fault_new)])
    assert r_flt.returncode != 0 and "new error/fault return path" in r_flt.stderr, (r_flt.stdout, r_flt.stderr)

    # 3. Parameter access/aliasing mode change rejected (silent-read -> mut)
    mut_base = td / "api_mut_base.wky"
    mut_base.write_text("""
@boundary
@no_abort
@ensures(ret == x)
pub fn i32 id(i32 x) { return x; }
""")
    mut_new = td / "api_mut_new.wky"
    mut_new.write_text("""
@boundary
@no_abort
@ensures(ret == x)
pub fn i32 id(mut i32 x) { return x; }
""")
    r_am = run(["--anchor-base", str(mut_base), str(mut_new)])
    assert r_am.returncode != 0 and "access/aliasing mode" in r_am.stderr, (r_am.stdout, r_am.stderr)

    # 4. Loosened @max_stack budget rejected
    stk_new = td / "api_stk.wky"
    stk_new.write_text(base.read_text().replace("@max_stack(128)", "@max_stack(256)"))
    r_stk = run(["--anchor-base", str(base), str(stk_new)])
    assert r_stk.returncode != 0 and "@max_stack" in r_stk.stderr, (r_stk.stdout, r_stk.stderr)

    # 5. New transitive extern FFI / unsafe dependency rejected by delta_check
    ffi_base = td / "api_ffi_base.wky"
    ffi_base.write_text("""
@no_abort
@ensures(ret == x + 1)
pub fn i32 inc(i32 x) {
    return x + 1;
}
""")
    ffi_new = td / "api_ffi.wky"
    ffi_new.write_text("""
extern fn i32 ext_hook(i32 v);
fn i32 wrap(i32 v) {
    unsafe { return ext_hook(v); }
}
@no_abort
@ensures(ret == x + 1)
pub fn i32 inc(i32 x) {
    i32 t = wrap(x);
    return x + 1;
}
""")
    r_ffi = run(["--anchor-base", str(ffi_base), str(ffi_new)])
    assert r_ffi.returncode != 0 and ("unverified FFI" in r_ffi.stderr or "unsafe" in r_ffi.stderr), (r_ffi.stdout, r_ffi.stderr)

    # 6. Unknown compatibility (>WKY_DELTA_MAX_NODES delta expression) escalates distinctly
    wdelta = td / "unk.wdelta"
    big_delta = " && ".join(["x == 1"] * 12)
    wdelta.write_text(f"function: inc;\ndrop_inputs: {big_delta};\n")
    r_unk = run(["--anchor-base", str(base), "--delta-file", str(wdelta), str(stronger)])
    assert r_unk.returncode != 0 and "unknown_compatibility" in r_unk.stderr, (r_unk.stdout, r_unk.stderr)

    print("  [ok] API compatibility (stronger req, new fault, mode change, @max_stack, new FFI, unknown_compatibility)")


def test_release_mode_policy_and_manifest(td: Path):
    if not HAS_STRICT:
        print("  [skip] cvc5/ethos unavailable; skipping live --release tests")
        return

    src = td / "rel_lib.wky"
    src.write_text("""
@no_abort
@total
@max_stack(256)
@requires(x >= 0 && x < 1000)
@ensures(ret == x + 1)
fn i32 add_one(i32 x) {
    return x + 1;
}

@boundary
@no_abort
@total
@max_stack(256)
@ensures((a >= 0 && a < 500 && ret == a + 2) || ((a < 0 || a >= 500) && ret == -1))
pub fn i32 add_two_checked(i32 a) {
    if (a < 0 || a >= 500) {
        return -1;
    }
    i32 t = add_one(a);
    return add_one(t);
}
""")
    # Confirm unguarded pub @requires entry trap is rejected by --release (--forbid-entry-traps)
    trap_src = td / "trap_entry.wky"
    trap_src.write_text(
        "@boundary\n@no_abort\n@total\n@requires(x >= 0 && x < 1000)\n"
        "@ensures(ret == x + 1)\npub fn i32 unsafe_entry(i32 x) { return x + 1; }\n"
    )
    r_tr = run(["--release", "--emit-mir-obj", str(td / "trap.o"), str(trap_src)])
    assert r_tr.returncode != 0 and "__wky_precond_trap" in r_tr.stderr, (r_tr.stdout, r_tr.stderr)
    pol = td / "policy.toml"
    pol.write_text(
        'owner = "security-team"\n'
        "max_stack_bytes = 512\n"
        'allow_effects = ["pure"]\n'
        "allow_trusted_extern = false\n"
        "forbid_incomplete_generics = true\n"
    )

    # 1. Clean --release build with --release-policy and --emit-release-manifest
    obj_clean = td / "rel_clean.o"
    man_clean = td / "manifest_clean.json"
    t0 = time.perf_counter()
    rc = run([
        "--release",
        "--release-policy", str(pol),
        "--emit-mir-obj", str(obj_clean),
        "--emit-release-manifest", str(man_clean),
        "--vc-cache-stats",
        str(src),
    ])
    t_rel_clean = time.perf_counter() - t0
    assert rc.returncode == 0, (rc.stdout, rc.stderr)
    assert obj_clean.is_file() and man_clean.is_file()
    h, m, w, f, proved, obs = parse_cache_stats(rc.stdout)
    assert (f, h, m, w) == (2, 0, 2, 0), f"--release must not read/write VC cache: {(f, h, m, w)}"

    mc = json.loads(man_clean.read_text())
    assert mc["schema"] == "wky_release_manifest_v1"
    assert mc["compile_mode"] == "release"
    assert mc["strict_cert"] is True and mc["verify_all"] is True and mc["draft_mode"] is False
    assert mc["vc_cache_used"] is False and mc["concurrency_checked"] is True and mc["asm_gate_checked"] is True
    assert mc["policy"]["status"] == "PASS" and mc["policy"]["owner"] == "security-team"
    assert mc["artifact_sha256"] == sha256_file(obj_clean)
    assert re.fullmatch(r"[0-9a-f]{64}", mc["source_sha256"])
    assert mc["coverage"]["verified"] == 2 and mc["coverage"]["failed"] == 0 and mc["coverage"]["unresolved"] == 0
    assert len(mc["proof_identities"]) == 2
    for pi in mc["proof_identities"]:
        assert len(pi["mir_hash"]) == 64 and len(pi["proof_digest"]) == 64
        assert pi["evidence"]["no_abort"] == "verified"
        assert pi["evidence"]["total"] == "verified"
        assert pi["evidence"]["asm_gate"] == "verified"

    # 2. Poisoned WKY_VC_CACHE_DIR release MUST ignore cache completely and agree identically!
    poison = td / "poison_cache"
    poison.mkdir()
    assert run(["--verify-contracts", f"--vc-cache-dir={poison}", str(src)]).returncode == 0
    for sh in poison.glob("*.wvc"):
        sh.write_text("POISONED_GARBAGE\n")
    obj_pois = td / "rel_pois.o"
    man_pois = td / "manifest_pois.json"
    env_pois = dict(ENV, WKY_VC_CACHE_DIR=str(poison))
    rp = run([
        "--release",
        "--release-policy", str(pol),
        "--emit-mir-obj", str(obj_pois),
        "--emit-release-manifest", str(man_pois),
        "--vc-cache-stats",
        f"--vc-cache-dir={poison}",
        str(src),
    ], env=env_pois)
    assert rp.returncode == 0, (rp.stdout, rp.stderr)
    hp, mp, wp, fp, _, _ = parse_cache_stats(rp.stdout)
    assert (fp, hp, mp, wp) == (2, 0, 2, 0)
    mp_j = json.loads(man_pois.read_text())
    assert mp_j["source_sha256"] == mc["source_sha256"]
    assert mp_j["mir_sha256"] == mc["mir_sha256"]
    assert mp_j["artifact_sha256"] == mc["artifact_sha256"]
    assert mp_j["coverage"] == mc["coverage"]
    assert mp_j["trust_ledger"] == mc["trust_ledger"]
    assert mp_j["proof_identities"] == mc["proof_identities"]

    # 3. Forbidden flags & policy violations fail closed (and remove unapproved release artifact!)
    assert run(["--release", "--draft", str(src)]).returncode == 2
    assert run(["--release", "--bounds-check=never", str(src)]).returncode == 2

    bad_pol = td / "bad_policy.toml"
    bad_pol.write_text("unknown_knob = true\n")
    assert run(["--release", "--release-policy", str(bad_pol), str(src)]).returncode == 2

    tight_pol = td / "tight_policy.toml"
    tight_pol.write_text("max_stack_bytes = 64\n")
    obj_rej = td / "should_be_deleted.o"
    r_stk = run([
        "--release", "--release-policy", str(tight_pol),
        "--emit-mir-obj", str(obj_rej), str(src),
    ])
    assert r_stk.returncode != 0 and "exceeds policy budget" in r_stk.stderr, (r_stk.stdout, r_stk.stderr)
    assert not obj_rej.exists(), "rejected release artifact must be deleted!"

    draft_src = td / "draft_fn.wky"
    draft_src.write_text("@draft\npub fn i32 f(i32 x) { return x; }\n")
    assert run(["--release", str(draft_src)]).returncode != 0

    ffi_src = td / "ffi_fn.wky"
    ffi_src.write_text("extern fn i32 raw_ffi(i32 x);\npub fn i32 f(i32 x) { return raw_ffi(x); }\n")
    assert run(["--release", str(ffi_src)]).returncode != 0

    eff_pol = td / "eff_policy.toml"
    eff_pol.write_text('allow_effects = ["pure"]\n')
    eff_src = td / "eff_fn.wky"
    eff_src.write_text("@boundary\n@no_abort\n@total\n@effects(alloc)\npub fn i32 f(i32 x) { owner<i32> p = try_own(1); return x; }\n")
    r_ep = run(["--release", "--release-policy", str(eff_pol), str(eff_src)])
    assert r_ep.returncode != 0 and "allow_effects" in r_ep.stderr, (r_ep.stdout, r_ep.stderr)

    # Generic template with forbid_incomplete_generics = true must fail closed
    gen_src = td / "gen_tmpl.wky"
    gen_src.write_text("struct Box<T> { T v; }\n@boundary\n@no_abort\n@total\npub fn i32 f(i32 x) { return x; }\n")
    r_gn = run(["--release", "--release-policy", str(pol), "--emit-mir-obj", str(td / "gen.o"), str(gen_src)])
    assert r_gn.returncode != 0 and "incomplete generic coverage" in r_gn.stderr, (r_gn.stdout, r_gn.stderr)

    # Full linked --release executable with pure main() binds artifact_sha256 to the exact binary
    exe_src = td / "rel_app.wky"
    exe_src.write_text(src.read_text() + "\npub fn i32 main() { return add_two_checked(40) == 42 ? 0 : 1; }\n")
    exe_bin = td / "rel_app"
    exe_man = td / "rel_app_manifest.json"
    r_ex = run([
        "--release", "--release-policy", str(pol),
        "-o", str(exe_bin), "--emit-release-manifest", str(exe_man),
        str(exe_src),
    ])
    assert r_ex.returncode == 0, (r_ex.stdout, r_ex.stderr)
    assert exe_bin.is_file() and exe_man.is_file()
    me = json.loads(exe_man.read_text())
    assert me["artifact_sha256"] == sha256_file(exe_bin)
    rr_ex = subprocess.run([str(exe_bin)], capture_output=True, text=True, env=ENV)
    assert rr_ex.returncode == 0, (rr_ex.returncode, rr_ex.stderr)

    hello_src = td / "release_hello.wky"
    hello_src.write_text('pub fn i32 main() { str message = "hi"; println(message); return 0; }\n')
    hello_bin = td / "release_hello"
    hello_manifest = td / "release_hello.json"
    hello = run(["--release", "--emit-release-manifest", str(hello_manifest),
                 "-o", str(hello_bin), str(hello_src)])
    assert hello.returncode == 0, (hello.stdout, hello.stderr)
    hello_result = subprocess.run([str(hello_bin)], capture_output=True, text=True, env=ENV, check=True)
    assert hello_result.stdout == "hi\n", hello_result
    hello_evidence = json.loads(hello_manifest.read_text())
    assert "__wky_print_str" in hello_evidence["trust_ledger"]["trusted_externs"], hello_evidence
    hello_denied = run(["--release", "--release-policy", str(eff_pol),
                        "-o", str(td / "denied_hello"), str(hello_src)])
    assert hello_denied.returncode != 0 and "allow_effects" in hello_denied.stderr, hello_denied

    # 4. Separate metrics snapshot (build vs artifact vs verifier)
    metrics = {
        "release_build_ms": round(t_rel_clean * 1000.0, 2),
        "verifier_elapsed_ms": mc["cache_stats"]["elapsed_ms"],
        "obligations_checked": obs,
        "proved_trap_free_insns": proved,
        "artifact_bytes": mc["artifact_bytes"],
        "manifest_bytes": man_clean.stat().st_size,
        "cache_hits": h,
    }
    assert metrics["artifact_bytes"] > 0 and metrics["manifest_bytes"] > 0 and metrics["obligations_checked"] > 0
    print(f"  [ok] --release + policy + manifest verified (clean==poisoned, metrics={json.dumps(metrics)})")


def main():
    print(f"Running Phase 5 production-builds & release-policy suite (strict_cert={HAS_STRICT})...")
    with tempfile.TemporaryDirectory(prefix="wky-p5-") as d:
        td = Path(d)
        test_vc_cache_v4_hardening(td)
        test_api_compatibility(td)
        test_release_mode_policy_and_manifest(td)
    print("Phase 5 production-builds & release-policy suite PASSED!")


if __name__ == "__main__":
    main()
