#!/usr/bin/env python3
"""End-to-end Phase 2 anti-gaming tests: Genesis spec strength & post-O3 asm-gate."""
import subprocess
import sys
import tempfile
from pathlib import Path

STILL = Path(sys.argv[1]).resolve()


def run_still(args, tmp: Path, files: dict):
    paths = {}
    for name, content in files.items():
        p = tmp / name
        p.write_text(content)
        paths[name] = str(p)
    resolved = [paths.get(a, a) for a in args]
    return subprocess.run([str(STILL)] + resolved, capture_output=True, text=True, timeout=30)


def main():
    with tempfile.TemporaryDirectory(prefix="wky-p2-") as d:
        tmp = Path(d)

        # --- 1. Genesis Spec Strength ---
        # 1a. Vacuous/contradictory spec rejected
        r = run_still(
            ["--check-genesis", "g.wky"], tmp,
            {"g.wky": "@boundary\n@requires(cap > 0 && cap == 0)\n@ensures(ret == cap)\npub fn f(u64 cap) -> u64 { return cap; }\n"},
        )
        assert r.returncode != 0 and "vacuous/contradictory" in r.stderr, r.stderr

        # 1b. Day-one under-constrained spec (`ensures(ret < cap)` without uniqueness) rejected
        r = run_still(
            ["--check-genesis", "--genesis-file", "g.wgen", "g.wky"], tmp,
            {
                "g.wky": "@boundary\n@requires(cap > 0)\n@ensures(ret < cap)\npub fn f(u64 cap, u64 idx) -> u64 { return 0; }\n",
                "g.wgen": "function: f;\nexcluded_inputs: |cap, idx| cap == 0;\n",
            },
        )
        assert r.returncode != 0 and "UNDER-CONSTRAINED" in r.stderr, r.stderr

        # 1c. Missing / inaccurate excluded_inputs rejected
        r = run_still(
            ["--check-genesis", "--genesis-file", "g.wgen", "g.wky"], tmp,
            {
                "g.wky": (
                    "@boundary\n"
                    "@requires(cap > 0 && (cap & (cap - 1)) == 0)\n"
                    "@ensures(ret == (idx & (cap - 1)))\n"
                    "pub fn next_index(u64 cap, u64 idx) -> u64 { return idx & (cap - 1); }\n"
                ),
                "g.wgen": "function: next_index;\nexcluded_inputs: |cap, idx| cap == 0;\n",
            },
        )
        assert r.returncode != 0 and "excluded_inputs is NOT bidirectionally exact" in r.stderr, r.stderr

        # 1d. Valid RingBuffer Genesis spec passes & prints Genesis Spec Card
        r = run_still(
            ["--check-genesis", "--genesis-file", "g.wgen", "g.wky"], tmp,
            {
                "g.wky": (
                    "@boundary\n"
                    "@requires(cap > 0 && (cap & (cap - 1)) == 0)\n"
                    "@ensures(ret == (idx & (cap - 1)))\n"
                    "pub fn next_index(u64 cap, u64 idx) -> u64 { return idx & (cap - 1); }\n"
                ),
                "g.wgen": "function: next_index;\nexcluded_inputs: |cap, idx| cap == 0 || (cap & (cap - 1)) != 0;\n",
            },
        )
        assert r.returncode == 0, f"valid genesis failed:\n{r.stderr}"
        assert "WHISKY GENESIS SPEC CARD" in r.stdout, r.stdout
        assert "5 constructive witnesses" in r.stdout, r.stdout

        # 1e. Degenerate stub refutation catches `ensures(ret == 0)` (`const_0`)
        r = run_still(
            ["--check-genesis", "g.wky"], tmp,
            {"g.wky": "@boundary\n@requires(true)\n@ensures(ret == 0)\npub fn zero(u64 x) -> u64 { return 0; }\n"},
        )
        assert r.returncode != 0 and "degenerate stub 'const_0'" in r.stderr, r.stderr

        # 1f. @unique_mod(OkEq): missing error_inputs rejected; single-input Ok rejected; valid >= 3 Ok strata passes
        ok_src = (
            "@boundary\n"
            "@unique_mod(OkEq)\n"
            "@requires(true)\n"
            "@ensures(ret == (idx & (cap - 1)))\n"
            "pub fn try_next(u64 cap, u64 idx) -> u64 { return idx; }\n"
        )
        r = run_still(["--check-genesis", "ok.wky"], tmp, {"ok.wky": ok_src})
        assert r.returncode != 0 and "requires explicit `error_inputs:`" in r.stderr, r.stderr

        r = run_still(
            ["--check-genesis", "--genesis-file", "ok.wgen", "ok.wky"], tmp,
            {
                "ok.wky": (
                    "@boundary\n@unique_mod(OkEq)\n@requires(true)\n@ensures(ret == x + 1)\n"
                    "pub fn one_ok(u64 x) -> u64 { return x + 1; }\n"
                ),
                "ok.wgen": "function: one_ok;\nerror_inputs: |x| x != 0;\n",
            },
        )
        assert r.returncode != 0 and "fewer than 3 distinct Ok inputs" in r.stderr, r.stderr

        r = run_still(
            ["--check-genesis", "--genesis-file", "ok.wgen", "ok.wky"], tmp,
            {
                "ok.wky": ok_src,
                "ok.wgen": "function: try_next;\nerror_inputs: |cap, idx| cap == 0 || (cap & (cap - 1)) != 0;\n",
            },
        )
        assert r.returncode == 0 and ">= 3 distinct" in r.stdout, f"{r.stdout}\n{r.stderr}"

        # 1g. @unique_mod(obs): trivial constant observer rejected; non-trivial observer accepted
        r = run_still(
            ["--check-genesis", "obs_bad.wky"], tmp,
            {
                "obs_bad.wky": (
                    "@boundary\n@unique_mod(ret ^ ret)\n@requires(true)\n@ensures(ret >= x)\n"
                    "pub fn bad_obs(u64 x) -> u64 { return x; }\n"
                )
            },
        )
        assert r.returncode != 0 and "observer is trivial/constant" in r.stderr, r.stderr

        r = run_still(
            ["--check-genesis", "obs_ok.wky"], tmp,
            {
                "obs_ok.wky": (
                    "@boundary\n@unique_mod(ret & 1)\n@requires(true)\n@ensures((ret & 1) == ((x + 1) & 1))\n"
                    "pub fn parity(u64 x) -> u64 { return x + 1; }\n"
                )
            },
        )
        assert r.returncode == 0, f"valid observer failed:\n{r.stderr}"

        # 1h. refined_type / type_excluded exact projection catches newtype laundering
        r = run_still(
            ["--check-genesis", "--genesis-file", "rt.wgen", "rt.wky"], tmp,
            {
                "rt.wky": (
                    "@boundary\n@requires(cap > 0)\n@ensures(ret == cap + 1)\n"
                    "pub fn next_c(u64 cap) -> u64 { return cap + 1; }\n"
                ),
                "rt.wgen": (
                    "function: next_c;\n"
                    "excluded_inputs: |cap| cap == 0;\n"
                    "refined_type: ValidCap |v| v > 0 && (v & (v - 1)) == 0;\n"
                    "type_excluded: ValidCap |v| v == 0;\n"
                ),
            },
        )
        assert r.returncode != 0 and "ValidCap" in r.stderr and "NOT bidirectionally exact" in r.stderr, r.stderr

        r = run_still(
            ["--check-genesis", "--genesis-file", "rt_ok.wgen", "rt.wky"], tmp,
            {
                "rt.wky": (
                    "@boundary\n@requires(cap > 0)\n@ensures(ret == cap + 1)\n"
                    "pub fn next_c(u64 cap) -> u64 { return cap + 1; }\n"
                ),
                "rt_ok.wgen": (
                    "function: next_c;\n"
                    "excluded_inputs: |cap| cap == 0;\n"
                    "refined_type: ValidCap |v| v > 0 && (v & (v - 1)) == 0;\n"
                    "type_excluded: ValidCap |v| v == 0 || (v & (v - 1)) != 0;\n"
                ),
            },
        )
        assert r.returncode == 0 and "ValidCap excludes:" in r.stdout, f"{r.stdout}\n{r.stderr}"

        # --- 2. Post-O3 Machine Gatekeeper (live ARM64 -O3 objects) ---
        # 2a. Clean trap-free @boundary compiles & passes post-O3 asm-gate
        obj_ok = tmp / "clean.o"
        r = run_still(
            ["--emit-mir-obj", str(obj_ok), "-O3", "--asm-gate", "clean.wky"], tmp,
            {"clean.wky": "@boundary\npub fn mask(u64 cap, u64 idx) -> u64 { return idx & (cap - 1); }\n"},
        )
        # Note: `cap - 1` emits u64 sub-overflow trap in mir_to_llvm (checked_binop),
        # so asm-gate MUST catch it post-O3!
        assert r.returncode != 0 and "reachable trap" in r.stderr, f"expected trap caught:\n{r.stderr}"

        obj_pure = tmp / "pure.o"
        r = run_still(
            ["--emit-mir-obj", str(obj_pure), "-O3", "--asm-gate", "pure.wky"], tmp,
            {"pure.wky": "@boundary\npub fn mix(u64 a, u64 b) -> u64 { return (a ^ b) & 255; }\n"},
        )
        assert r.returncode == 0, f"clean pure bitwise failed asm-gate:\n{r.stderr}"

        # 2b. Standalone --asm-gate-obj passes on clean object
        r = subprocess.run([str(STILL), "--asm-gate-obj", str(obj_pure)], capture_output=True, text=True, timeout=30)
        assert r.returncode == 0 and "asm-gate: PASS" in r.stdout, f"{r.stdout}\n{r.stderr}"

        # 2c. @secret function using division fails constant-time check post-O3
        obj_ct_bad = tmp / "ct_bad.o"
        r = run_still(
            ["--emit-mir-obj", str(obj_ct_bad), "-O3", "--asm-gate", "ct_bad.wky"], tmp,
            {"ct_bad.wky": "@boundary\n@secret\npub fn div_sec(u64 a, u64 b) -> u64 { return a / b; }\n"},
        )
        # Either trap (div0) or variable-latency udiv/sdiv caught post-O3!
        assert r.returncode != 0 and ("trap" in r.stderr or "variable-latency" in r.stderr), r.stderr

        # Test pure CT violation directly via --check-ct on an object with unsigned div (no abort) via C
        c_div = tmp / "div.c"
        o_div = tmp / "div.o"
        c_div.write_text("#include <stdint.h>\nuint64_t secret_div(uint64_t a, uint64_t b) { return a / b; }\n")
        subprocess.run(["clang", "-O2", "-c", str(c_div), "-o", str(o_div)], check=True, timeout=30)
        r = subprocess.run([str(STILL), "--asm-gate-obj", str(o_div), "--check-ct"], capture_output=True, text=True, timeout=30)
        assert r.returncode != 0 and "variable-latency" in r.stderr, f"expected CT div caught:\n{r.stderr}"

        # 2d. @max_stack budget enforced post-O3 (and stack-canary ___stack_chk_fail caught!)
        c_stk = tmp / "stk.c"
        o_stk_prot = tmp / "stk_prot.o"
        o_stk = tmp / "stk.o"
        c_stk.write_text(
            "#include <stdint.h>\n"
            "extern void sink(volatile uint8_t *p);\n"
            "void big_frame(void) { volatile uint8_t buf[256]; buf[0] = 1; sink(buf); }\n"
        )
        subprocess.run(["clang", "-O2", "-fstack-protector-strong", "-c", str(c_stk), "-o", str(o_stk_prot)], check=True, timeout=30)
        r = subprocess.run([str(STILL), "--asm-gate-obj", str(o_stk_prot)], capture_output=True, text=True, timeout=30)
        assert r.returncode != 0 and "stack_chk_fail" in r.stderr, r.stderr
        subprocess.run(["clang", "-O2", "-fno-stack-protector", "-c", str(c_stk), "-o", str(o_stk)], check=True, timeout=30)
        r = subprocess.run([str(STILL), "--asm-gate-obj", str(o_stk), "--max-stack-bytes", "64"],
                           capture_output=True, text=True, timeout=30)
        assert r.returncode != 0 and "exceeds budget" in r.stderr, f"expected stack budget failure:\n{r.stderr}"

        # 2e. Assurance Tuple weakening: dropping @secret or loosening @max_stack caught by delta_check
        r = run_still(
            ["--anchor-base", "old.wky", "new.wky"], tmp,
            {
                "old.wky": "@boundary\n@secret\npub fn k(u64 a) -> u64 { return a ^ 1; }\n",
                "new.wky": "@boundary\npub fn k(u64 a) -> u64 { return a ^ 1; }\n",
            },
        )
        assert r.returncode != 0 and "dropped @secret" in r.stderr, r.stderr

        r = run_still(
            ["--anchor-base", "old.wky", "new.wky"], tmp,
            {
                "old.wky": "@boundary\n@max_stack(128)\npub fn k(u64 a) -> u64 { return a ^ 1; }\n",
                "new.wky": "@boundary\n@max_stack(512)\npub fn k(u64 a) -> u64 { return a ^ 1; }\n",
            },
        )
        assert r.returncode != 0 and "loosened @max_stack" in r.stderr, r.stderr

    print("PASS: phase2-gates (Genesis vacuity/uniqueness/excluded_inputs/stubs/OkEq/observer/refined_type, post-O3 ARM64 asm-gate trap/CT/stack, delta @secret/@max_stack)")


if __name__ == "__main__":
    main()
