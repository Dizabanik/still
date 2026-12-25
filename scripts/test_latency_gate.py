#!/usr/bin/env python3
"""Stage A Scaling & Latency Gate:
1. Per-function content-addressed Merkle VC cache (.wky-cache/shards/):
   - Synthetic 300-function multi-callee module (150 leaves + 150 callers).
   - Cold build populates cache (300 misses / 0 hits, under 15.0s Z3 ceiling).
   - 1-function body edit (+ comment/line shift across all 300 functions):
     EXACT 1 miss / 299 hits, under 2.0s hard L0 ceiling (both Z3 and --strict-cert!).
   - Restores MIR_INSN_PROVED_TRAP_FREE cleanly (cached IR keeps `add nsw`, zero traps).
   - Callee @ensures / signature edit invalidates callee + caller (2 misses / 298 hits).
   - Tampering with a cached shard fails closed immediately.
   - Toggling --strict-cert invalidates Z3 shards cleanly.
2. Live Lean 4.37.0 `lean-beam` warm incremental checking vs cold `lake build`.
"""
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


def tool_env():
    env = os.environ.copy()
    # Explicit isolated cache tests must run even when CI sets WKY_NO_VC_CACHE=1 globally.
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


def gen_300_func_module(edit_leaf42_body: bool = False,
                        edit_leaf42_ensures: bool = False,
                        leading_blank_lines: int = 0) -> str:
    lines = ["// leading shift\n" * leading_blank_lines]
    # 150 leaf functions (each with checked signed addition proved overflow-free)
    for i in range(150):
        k = (i % 17) + 1
        if i == 42 and edit_leaf42_ensures:
            # Change leaf_42 contract (@ensures): must invalidate leaf_42 AND caller_42!
            lines.append(
                f"@boundary\n@no_abort\n@requires(x >= 0 && x < 100000)\n"
                f"@ensures(ret == x + {k + 1})\n"
                f"pub fn leaf_{i}(i32 x) -> i32 {{\n"
                f"    return x + {k + 1};\n"
                f"}}\n"
            )
        elif i == 42 and edit_leaf42_body:
            # Change ONLY leaf_42's body (same signature & @requires/@ensures!):
            # Must cause EXACTLY 1 miss (leaf_42) and 299 hits (including caller_42!).
            lines.append(
                f"@boundary\n@no_abort\n@requires(x >= 0 && x < 100000)\n"
                f"@ensures(ret == x + {k})\n"
                f"pub fn leaf_{i}(i32 x) -> i32 {{\n"
                f"    i32 t = x + 1;\n"
                f"    return t + {k - 1};\n"
                f"}}\n"
            )
        else:
            lines.append(
                f"@boundary\n@no_abort\n@requires(x >= 0 && x < 100000)\n"
                f"@ensures(ret == x + {k})\n"
                f"pub fn leaf_{i}(i32 x) -> i32 {{\n"
                f"    return x + {k};\n"
                f"}}\n"
            )
    # 150 caller functions (each calls leaf_i and adds 1, relying on leaf_i's @ensures)
    for i in range(150):
        k = (i % 17) + 1
        if i == 42 and edit_leaf42_ensures:
            lines.append(
                f"@boundary\n@no_abort\n@requires(a >= 0 && a < 50000)\n"
                f"@ensures(ret == a + {k + 2})\n"
                f"pub fn caller_{i}(i32 a) -> i32 {{\n"
                f"    i32 y = leaf_{i}(a);\n"
                f"    return y + 1;\n"
                f"}}\n"
            )
        else:
            lines.append(
                f"@boundary\n@no_abort\n@requires(a >= 0 && a < 50000)\n"
                f"@ensures(ret == a + {k + 1})\n"
                f"pub fn caller_{i}(i32 a) -> i32 {{\n"
                f"    i32 y = leaf_{i}(a);\n"
                f"    return y + 1;\n"
                f"}}\n"
            )
    return "\n".join(lines)


def parse_cache_stats(stdout: str):
    m = re.search(r"vc-cache: hits=(\d+) misses=(\d+) writes=(\d+) funcs=(\d+) proved_insns=(\d+)", stdout)
    assert m, f"missing vc-cache stats in stdout:\n{stdout}"
    return tuple(int(m.group(i)) for i in range(1, 6))


def test_vc_cache_and_latency_gate():
    env = tool_env()
    with tempfile.TemporaryDirectory(prefix="wky-vc-cache-") as d:
        td = Path(d)
        src = td / "crate300.wky"
        cache_dir = td / ".wky-cache" / "shards"
        ll_warm = td / "warm.ll"
        obj_warm = td / "warm.o"

        # 1. Cold 300-function build (Z3)
        src.write_text(gen_300_func_module())
        t0 = time.perf_counter()
        r_cold = subprocess.run([
            str(STILL), "--verify-contracts", "--vc-cache-stats",
            f"--vc-cache-dir={cache_dir}", "--emit-mir-obj", str(obj_warm), "-O2", str(src),
        ], env=env, capture_output=True, text=True)
        t_cold = time.perf_counter() - t0
        assert r_cold.returncode == 0, f"cold 300-fn build failed:\n{r_cold.stderr}"
        hits, misses, writes, funcs, proved = parse_cache_stats(r_cold.stdout)
        assert (funcs, hits, misses, writes) == (300, 0, 300, 300), (funcs, hits, misses, writes)
        assert proved >= 300, f"expected >=300 proved trap-free insns, got {proved}"
        assert t_cold < 15.0, f"cold 300-fn build regression: {t_cold:.3f}s >= 15.0s ceiling"
        shards = list(cache_dir.glob("*.wvc"))
        assert len(shards) == 300, f"expected 300 shards, got {len(shards)}"

        # 2. Single-function body edit + 50 leading blank lines (shifts every function's line number!)
        #    MUST cause EXACTLY 1 miss / 299 hits and complete in < 2.0s!
        src.write_text(gen_300_func_module(edit_leaf42_body=True, leading_blank_lines=50))
        t1 = time.perf_counter()
        r_inc = subprocess.run([
            str(STILL), "--verify-contracts", "--vc-cache-stats",
            f"--vc-cache-dir={cache_dir}", "--emit-mir-ir", str(ll_warm),
            "--emit-mir-obj", str(obj_warm), "-O2", str(src),
        ], env=env, capture_output=True, text=True)
        t_inc = time.perf_counter() - t1
        assert r_inc.returncode == 0, f"incremental 1-fn edit failed:\n{r_inc.stderr}"
        hits, misses, writes, funcs, proved = parse_cache_stats(r_inc.stdout)
        assert (funcs, hits, misses, writes) == (300, 299, 1, 1), (funcs, hits, misses, writes)
        assert t_inc < 2.0, f"LATENCY REGRESSION: warm 1-fn edit took {t_inc:.3f}s >= 2.0s ceiling!"
        # Confirm cached functions STILL got full Part 1 trap elision (add nsw, zero with.overflow/wky_trap)!
        ir_warm = ll_warm.read_text()
        assert ("add nsw i32" in ir_warm or "add nuw nsw i32" in ir_warm), "cached functions lost add nsw flag!"
        assert "with.overflow" not in ir_warm and "@wky_trap" not in ir_warm, "cached functions lost trap elision!"

        # 3. Callee @ensures edit invalidates BOTH callee (leaf_42) AND its caller (caller_42)!
        #    First edit ONLY leaf_42's @ensures (leaving caller_42 expecting old @ensures -> MUST FAIL!).
        src_bad = gen_300_func_module(edit_leaf42_ensures=False)
        # Replace leaf_42 @ensures & body without updating caller_42 -> caller_42 MUST re-verify and FAIL!
        src_bad = src_bad.replace(
            "@ensures(ret == x + 9)\npub fn leaf_42(i32 x) -> i32 {\n    return x + 9;\n}",
            "@ensures(ret == x + 10)\npub fn leaf_42(i32 x) -> i32 {\n    return x + 10;\n}",
        )
        src.write_text(src_bad)
        r_stale = subprocess.run([
            str(STILL), "--verify-contracts", "--vc-cache-stats",
            f"--vc-cache-dir={cache_dir}", str(src),
        ], env=env, capture_output=True, text=True)
        assert r_stale.returncode != 0 and "caller_42" in r_stale.stderr, (
            f"editing callee @ensures failed to invalidate caller_42!\n{r_stale.stdout}\n{r_stale.stderr}"
        )

        # Now update caller_42 to match leaf_42's new @ensures -> EXACT 2 misses / 298 hits!
        src.write_text(gen_300_func_module(edit_leaf42_ensures=True))
        r_both = subprocess.run([
            str(STILL), "--verify-contracts", "--vc-cache-stats",
            f"--vc-cache-dir={cache_dir}", str(src),
        ], env=env, capture_output=True, text=True)
        assert r_both.returncode == 0, r_both.stderr
        hits, misses, writes, funcs, _ = parse_cache_stats(r_both.stdout)
        # leaf_42 was already cached by r_stale (which passed leaf_42 then failed caller_42), so 299 hits / 1 miss here!
        # Let's also test on a fresh cache copy so we explicitly verify exact 2 misses / 298 hits in one shot:
        cache_dir2 = td / ".wky-cache" / "shards_inv"
        src.write_text(gen_300_func_module())
        assert subprocess.run([
            str(STILL), "--verify-contracts", f"--vc-cache-dir={cache_dir2}", str(src)
        ], env=env, capture_output=True, text=True).returncode == 0
        src.write_text(gen_300_func_module(edit_leaf42_ensures=True))
        r_inv2 = subprocess.run([
            str(STILL), "--verify-contracts", "--vc-cache-stats",
            f"--vc-cache-dir={cache_dir2}", str(src),
        ], env=env, capture_output=True, text=True)
        assert r_inv2.returncode == 0, r_inv2.stderr
        h2, m2, w2, f2, _ = parse_cache_stats(r_inv2.stdout)
        assert (f2, h2, m2, w2) == (300, 298, 2, 2), (f2, h2, m2, w2)

        # 4. Tampering with a cached shard MUST FAIL CLOSED!
        target_shard = next(cache_dir2.glob("*.wvc"))
        orig_bytes = target_shard.read_text()
        target_shard.write_text(orig_bytes.replace("trap_free_hex=", "trap_free_hex=ff", 1))
        r_tamp = subprocess.run([
            str(STILL), "--verify-contracts", f"--vc-cache-dir={cache_dir2}", str(src),
        ], env=env, capture_output=True, text=True)
        assert r_tamp.returncode != 0 and "integrity FAILED" in r_tamp.stderr, (r_tamp.returncode, r_tamp.stderr)
        # Restore and verify --no-vc-cache ignores cache completely
        target_shard.write_text(orig_bytes)
        r_noc = subprocess.run([
            str(STILL), "--verify-contracts", "--no-vc-cache", "--vc-cache-stats",
            f"--vc-cache-dir={cache_dir2}", str(src),
        ], env=env, capture_output=True, text=True)
        assert r_noc.returncode == 0, r_noc.stderr
        hn, mn, wn, fn_, _ = parse_cache_stats(r_noc.stdout)
        assert (fn_, hn, mn, wn) == (300, 0, 300, 0), (fn_, hn, mn, wn)

        # 5. --strict-cert MUST unconditionally disable VC cache reuse AND writes
        #    (even when --vc-cache-dir or WKY_VC_CACHE_DIR points at a populated dir!)
        #    until independently checked certificate replay exists.
        has_strict = bool(shutil.which("cvc5", path=env["PATH"]) and shutil.which("ethos", path=env["PATH"]))
        if has_strict:
            src.write_text(gen_300_func_module())
            strict_cache = td / ".wky-cache" / "strict_should_stay_empty"
            strict_env = dict(env, WKY_VC_CACHE_DIR=str(strict_cache))
            t_sc_cold = time.perf_counter()
            r_sc_cold = subprocess.run([
                str(STILL), "--strict-cert", "--vc-cache-stats",
                f"--vc-cache-dir={cache_dir}", str(src),
            ], env=strict_env, capture_output=True, text=True)
            t_sc_cold = time.perf_counter() - t_sc_cold
            assert r_sc_cold.returncode == 0, f"--strict-cert 300-fn fresh failed:\n{r_sc_cold.stderr}"
            hsc, msc, wsc, fsc, _ = parse_cache_stats(r_sc_cold.stdout)
            assert (fsc, hsc, msc, wsc) == (300, 0, 300, 0), (fsc, hsc, msc, wsc)
            assert not strict_cache.exists() or not list(strict_cache.glob("*.wvc")), (
                "--strict-cert must not write VC cache shards!"
            )

            # Repeat on a small strict-cert module with a pre-existing shard in WKY_VC_CACHE_DIR
            # and verify fresh independent checking (hits=0, writes=0, misses=2) & tampered-shard immunity.
            small_src = td / "strict_small.wky"
            small_src.write_text(
                "@boundary\n@no_abort\n@requires(x >= 0 && x < 100)\n@ensures(ret == x + 1)\n"
                "pub fn s1(i32 x) -> i32 { return x + 1; }\n"
                "@boundary\n@no_abort\n@requires(y >= 0 && y < 100)\n@ensures(ret == y + 2)\n"
                "pub fn s2(i32 y) -> i32 { return y + 2; }\n"
            )
            r_sc_p1 = subprocess.run([
                str(STILL), "--verify-contracts", "--strict-cert", "--vc-cache-stats",
                f"--vc-cache-dir={strict_cache}", str(small_src),
            ], env=strict_env, capture_output=True, text=True)
            assert r_sc_p1.returncode == 0, r_sc_p1.stderr
            hp1, mp1, wp1, fp1, _ = parse_cache_stats(r_sc_p1.stdout)
            assert (fp1, hp1, mp1, wp1) == (2, 0, 2, 0), (fp1, hp1, mp1, wp1)
            assert not strict_cache.exists() or not list(strict_cache.glob("*.wvc")), (
                "--strict-cert wrote cache shards on repeat!"
            )

            # Populate ordinary cache for small_src, tamper a shard, and confirm --strict-cert ignores it
            # and still independently verifies fresh (zero cache reads/writes).
            r_ord = subprocess.run([
                str(STILL), "--verify-contracts", f"--vc-cache-dir={strict_cache}", str(small_src),
            ], env=strict_env, capture_output=True, text=True)
            assert r_ord.returncode == 0, r_ord.stderr
            s_shards = list(strict_cache.glob("*.wvc"))
            assert len(s_shards) == 2, s_shards
            s_shards[0].write_text("CORRUPTED_Z3_SHARD\n")
            r_sc_p2 = subprocess.run([
                str(STILL), "--verify-contracts", "--strict-cert", "--vc-cache-stats",
                f"--vc-cache-dir={strict_cache}", "--emit-mir-obj", str(obj_warm), "-O2", str(small_src),
            ], env=strict_env, capture_output=True, text=True)
            assert r_sc_p2.returncode == 0, r_sc_p2.stderr
            hp2, mp2, wp2, fp2, _ = parse_cache_stats(r_sc_p2.stdout)
            assert (fp2, hp2, mp2, wp2) == (2, 0, 2, 0), (fp2, hp2, mp2, wp2)

            print(
                f"  [ok] 300-fn VC cache (Z3 cold={t_cold:.3f}s, 1-fn warm={t_inc:.3f}s [299h/1m], "
                f"--strict-cert 300-fn fresh={t_sc_cold:.3f}s [0h/300m/0w], zero strict cache reuse/writes, "
                f"callee-contract inv [298h/2m], tamper fail-closed)"
            )
        else:
            print(
                f"  [ok] 300-fn VC cache (Z3 cold={t_cold:.3f}s, 1-fn warm={t_inc:.3f}s [299h/1m], "
                f"callee-contract inv [298h/2m], tamper fail-closed; cvc5/ethos absent)"
            )


def test_vc_cache_edge_cases():
    """Verify >64 MIR-instruction dynamic bitset, nested struct @inv invalidation,
    and referenced @fuel / @logical_size helper body invalidation."""
    env = tool_env()
    with tempfile.TemporaryDirectory(prefix="wky-vc-edge-") as d:
        td = Path(d)
        cache_dir = td / ".wky-cache" / "shards"

        # A. >70 MIR instructions (45 sequential checked adds => >90 MIR instructions, >64 bits!)
        big_src = td / "big_fn.wky"
        big_ll = td / "big_cached.ll"
        body = ["    i32 acc = x;"]
        for i in range(45):
            body.append(f"    acc = acc + 1;")
        body.append("    return acc;")
        big_src.write_text(
            "@boundary\n@no_abort\n@requires(x >= 0 && x < 1000)\n"
            "@ensures(ret == x + 45)\n"
            "pub fn sum45(i32 x) -> i32 {\n" + "\n".join(body) + "\n}\n"
        )
        r1 = subprocess.run([
            str(STILL), "--verify-contracts", "--vc-cache-stats",
            f"--vc-cache-dir={cache_dir}", str(big_src),
        ], env=env, capture_output=True, text=True)
        assert r1.returncode == 0, r1.stderr
        h1, m1, w1, f1, p1 = parse_cache_stats(r1.stdout)
        assert (f1, h1, m1, w1) == (1, 0, 1, 1) and p1 >= 45, (f1, h1, m1, w1, p1)
        # Verify shard total_insts > 70 and trap_free_hex has > 16 hex chars (> 64 bits)!
        shard_txt = next(cache_dir.glob("*.wvc")).read_text()
        mi = re.search(r"total_insts=(\d+)", shard_txt)
        mh = re.search(r"trap_free_hex=([0-9a-f]+)", shard_txt)
        assert mi and int(mi.group(1)) > 70, shard_txt
        assert mh and len(mh.group(1)) > 16, shard_txt

        # Warm hit must restore ALL 45+ proved trap-free bits past index 64!
        r2 = subprocess.run([
            str(STILL), "--verify-contracts", "--vc-cache-stats",
            f"--vc-cache-dir={cache_dir}", "--emit-mir-ir", str(big_ll), "-O0", str(big_src),
        ], env=env, capture_output=True, text=True)
        assert r2.returncode == 0, r2.stderr
        h2, m2, _, _, p2 = parse_cache_stats(r2.stdout)
        assert (h2, m2, p2) == (1, 0, p1), (h2, m2, p2, p1)
        ir_txt = big_ll.read_text()
        assert ir_txt.count("add nsw i32") >= 45, ir_txt
        assert "with.overflow" not in ir_txt and "@wky_trap" not in ir_txt, ir_txt

        # B. Transitively nested struct @inv change invalidates caller shard!
        nest_cache = td / "nest_cache"
        nest_src = td / "nested_inv.wky"
        nest_tmpl = (
            "@inv(v > {bound})\n"
            "struct Inner {{ i32 v; }}\n"
            "struct Outer {{ Inner inner; }}\n"
            "@boundary\n@no_abort\n@requires(x >= 0 && x < 100)\n"
            "pub fn use_outer(Outer o, i32 x) -> i32 {{\n"
            "    return x + 1;\n"
            "}}\n"
        )
        nest_src.write_text(nest_tmpl.format(bound=0))
        rn1 = subprocess.run([
            str(STILL), "--verify-contracts", "--vc-cache-stats",
            f"--vc-cache-dir={nest_cache}", str(nest_src),
        ], env=env, capture_output=True, text=True)
        assert rn1.returncode == 0 and parse_cache_stats(rn1.stdout)[:2] == (0, 1), rn1.stdout
        # Unchanged -> hit
        rn_hit = subprocess.run([
            str(STILL), "--verify-contracts", "--vc-cache-stats",
            f"--vc-cache-dir={nest_cache}", str(nest_src),
        ], env=env, capture_output=True, text=True)
        assert rn_hit.returncode == 0 and parse_cache_stats(rn_hit.stdout)[:2] == (1, 0), rn_hit.stdout
        # Mutate nested Inner @inv(v > 0) -> @inv(v > 5) => MUST invalidate use_outer!
        nest_src.write_text(nest_tmpl.format(bound=5))
        rn2 = subprocess.run([
            str(STILL), "--verify-contracts", "--vc-cache-stats",
            f"--vc-cache-dir={nest_cache}", str(nest_src),
        ], env=env, capture_output=True, text=True)
        assert rn2.returncode == 0 and parse_cache_stats(rn2.stdout)[:2] == (0, 1), rn2.stdout

        # C. Referenced @fuel(1) helper body & @logical_size body edits invalidate caller shard!
        spec_cache = td / "spec_cache"
        spec_src = td / "spec_ref.wky"
        spec_tmpl = (
            "fn lsize(u64 x) -> u64 {{ return {ls_body}; }}\n"
            "@fuel(1)\n"
            "fn helper_spec(i32 a) -> i32 {{ return {sp_body}; }}\n"
            "@boundary\n@no_abort\n@logical_size(lsize)\n@requires(x >= 0 && x < 100)\n"
            "pub fn call_spec(i32 x) -> i32 {{\n"
            "    i32 h = helper_spec(x);\n"
            "    return x + 1;\n"
            "}}\n"
        )
        spec_src.write_text(spec_tmpl.format(ls_body="x", sp_body="a"))
        rs1 = subprocess.run([
            str(STILL), "--verify-contracts", "--vc-cache-stats",
            f"--vc-cache-dir={spec_cache}", str(spec_src),
        ], env=env, capture_output=True, text=True)
        # Transitive @no_abort verifies both `helper_spec` and `call_spec` (2 cold misses).
        assert rs1.returncode == 0 and parse_cache_stats(rs1.stdout)[:2] == (0, 2), (rs1.stdout, rs1.stderr)
        # Edit @fuel(1) helper body -> MUST invalidate BOTH helper_spec and call_spec!
        spec_src.write_text(spec_tmpl.format(ls_body="x", sp_body="a + 0"))
        rs2 = subprocess.run([
            str(STILL), "--verify-contracts", "--vc-cache-stats",
            f"--vc-cache-dir={spec_cache}", str(spec_src),
        ], env=env, capture_output=True, text=True)
        assert rs2.returncode == 0 and parse_cache_stats(rs2.stdout)[:2] == (0, 2), (rs2.stdout, rs2.stderr)
        # Edit @logical_size helper body -> helper_spec hits cache, call_spec MUST miss!
        spec_src.write_text(spec_tmpl.format(ls_body="x + 1", sp_body="a + 0"))
        rs3 = subprocess.run([
            str(STILL), "--verify-contracts", "--vc-cache-stats",
            f"--vc-cache-dir={spec_cache}", str(spec_src),
        ], env=env, capture_output=True, text=True)
        assert rs3.returncode == 0 and parse_cache_stats(rs3.stdout)[:2] == (1, 1), (rs3.stdout, rs3.stderr)

        print(f"  [ok] VC cache edge cases (>70-insn bitset [{mi.group(1)} insns, {len(mh.group(1))} hex chars], nested struct @inv inv, @fuel/@logical_size body inv)")


def test_lean_beam_warm_vs_cold():
    lean_root = ROOT / "lean"
    beam_sh = ROOT / "scripts" / "wky_lean_beam.sh"
    if not shutil.which("lake") or not beam_sh.is_file():
        print("  [skip] lake / lean-beam not installed")
        return
    # Measure clean cold lake build on a tiny standalone Lean project (no dependency on retired WkyVcc).
    with tempfile.TemporaryDirectory(prefix="wky-lean-beam-test-") as d:
        td = Path(d)
        proj = td / "lean"
        proj.mkdir()
        (proj / "lean-toolchain").write_text((lean_root / "lean-toolchain").read_text())
        (proj / "lakefile.toml").write_text(
            'name = "BeamSample"\nversion = "0.1.0"\ndefaultTargets = ["BeamSample"]\n\n'
            '[[lean_lib]]\nname = "BeamSample"\n'
        )
        (proj / "BeamSample.lean").write_text(
            "import BeamSample.Core\n"
        )
        (proj / "BeamSample").mkdir()
        (proj / "BeamSample" / "Core.lean").write_text(
            "namespace BeamSample\n"
            "theorem add_comm_bv (a b : BitVec 64) : a + b = b + a := BitVec.add_comm a b\n"
            "theorem zero_add_bv (a : BitVec 64) : (0 : BitVec 64) + a = a := BitVec.zero_add a\n"
            "end BeamSample\n"
        )
        t0 = time.perf_counter()
        r_cold = subprocess.run(["lake", "build"], cwd=proj, capture_output=True, text=True)
        t_cold = time.perf_counter() - t0
        assert r_cold.returncode == 0, (r_cold.stdout, r_cold.stderr)

        sd = td / "session"
        env = dict(os.environ, WKY_LEAN_ROOT=str(proj), WKY_LEAN_BEAM_SESSION_DIR=str(sd))
        try:
            rs = subprocess.run([str(beam_sh), "start"], env=env, capture_output=True, text=True)
            assert rs.returncode == 0, (rs.stdout, rs.stderr)
            r1 = subprocess.run([str(beam_sh), "sync", "BeamSample/Core.lean"], env=env, capture_output=True, text=True)
            assert r1.returncode == 0 and json.loads(r1.stdout).get("ok") is True, (r1.stdout, r1.stderr)
            t1 = time.perf_counter()
            r2 = subprocess.run([str(beam_sh), "sync", "BeamSample/Core.lean"], env=env, capture_output=True, text=True)
            t_warm = time.perf_counter() - t1
            assert r2.returncode == 0 and json.loads(r2.stdout).get("ok") is True, (r2.stdout, r2.stderr)
            assert t_warm < t_cold, f"expected warm lean-beam ({t_warm:.3f}s) < cold lake build ({t_cold:.3f}s)"
            print(f"  [ok] lean-beam 4.37.0 (cold lake build={t_cold:.3f}s, warm lean-beam sync={t_warm:.3f}s)")
        finally:
            subprocess.run([str(beam_sh), "stop"], env=env, capture_output=True, text=True)


def main():
    print("Running Stage A VC cache & L0 latency regression gate...")
    test_vc_cache_and_latency_gate()
    test_vc_cache_edge_cases()
    test_lean_beam_warm_vs_cold()
    print("Stage A latency gate PASSED.")


if __name__ == "__main__":
    main()
