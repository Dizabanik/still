#!/usr/bin/env python3
"""Reproducible proof-driven optimization benchmark runner.
Compares Whisky (--verify-contracts -O3) vs Whisky (--draft -O3) vs C (-O3) vs Rust (-O3)
with exact checksum parity across all 4 binaries."""

import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
STILL = sys.argv[1] if len(sys.argv) > 1 else str(REPO / "build-cmake" / "still")
REPS = 7


def parse_lines(out):
    res = {}
    for line in out.strip().splitlines():
        parts = line.split()
        if len(parts) >= 3 and parts[1].startswith("ns=") and parts[2].startswith("chk="):
            res[parts[0]] = (int(parts[1].split("=")[1]), int(parts[2].split("=")[1]))
    return res


def run_reps(cmd, reps=REPS):
    agg = {}
    chks = {}
    for _ in range(reps):
        r = subprocess.run(cmd, capture_output=True, text=True, check=True)
        for name, (ns, chk) in parse_lines(r.stdout).items():
            agg.setdefault(name, []).append(ns / 1e6)
            chks[name] = chk
    return agg, chks


def main():
    with tempfile.TemporaryDirectory() as tmp:
        td = Path(tmp)
        wky_bin = td / "proof_wky"
        drf_bin = td / "draft_wky"
        c_bin = td / "proof_c"
        rs_bin = td / "proof_rs"

        r = subprocess.run(
            [STILL, "--verify-contracts", "--no-vc-cache", "-O3", "--target-cpu=native",
             str(HERE / "bench.wky"), "-o", str(wky_bin)],
            capture_output=True, text=True,
        )
        assert r.returncode == 0, f"Whisky proved bench compile failed:\n{r.stdout}\n{r.stderr}"

        r2 = subprocess.run(
            [STILL, "--verify-contracts", "--no-vc-cache", "--draft", "-O3", "--target-cpu=native",
             str(HERE / "bench.wky"), "-o", str(drf_bin)],
            capture_output=True, text=True,
        )
        assert r2.returncode == 0, f"Whisky draft bench compile failed:\n{r2.stdout}\n{r2.stderr}"

        cc = "/opt/homebrew/opt/llvm/bin/clang" if Path("/opt/homebrew/opt/llvm/bin/clang").exists() else "cc"
        subprocess.run([cc, "-std=c11", "-O3", "-march=native", str(HERE / "bench.c"), "-o", str(c_bin)], check=True)
        subprocess.run(["rustc", "--edition=2021", "-C", "opt-level=3", "-C", "target-cpu=native",
                        "-C", "codegen-units=1", "-C", "panic=abort", "-C", "overflow-checks=no",
                        str(HERE / "bench.rs"), "-o", str(rs_bin)], check=True)

        for b in (wky_bin, drf_bin, c_bin, rs_bin):
            subprocess.run([str(b)], capture_output=True, text=True, check=True)

        wky, wchk = run_reps([str(wky_bin)])
        drf, dchk = run_reps([str(drf_bin)])
        cv, cchk = run_reps([str(c_bin)])
        rs, rchk = run_reps([str(rs_bin)])

        print(f"Proof-Driven Optimization Benchmarks ({REPS} runs, -O3, native CPU)")
        print(f"{'Benchmark':<24} {'Proved ms':>9} {'Draft ms':>9} {'C ms':>8} {'Rust ms':>8} {'drf/prv':>8} {'w/c':>6} {'w/rs':>6}  chk")
        print("-" * 92)
        for name in wky:
            wm = statistics.median(wky[name])
            dm = statistics.median(drf[name])
            cm = statistics.median(cv[name])
            rm = statistics.median(rs[name])
            ok = (wchk[name] == dchk[name] == cchk[name] == rchk[name])
            dp = f"{dm/wm:>8.2f}" if wm > 0 else "     inf"
            wc = f"{wm/cm:>6.2f}" if cm > 0 else "   n/a"
            wr = f"{wm/rm:>6.2f}" if rm > 0 else "   n/a"
            print(f"{name:<24} {wm:>9.3f} {dm:>9.3f} {cm:>8.3f} {rm:>8.3f} {dp} {wc} {wr}  {'OK' if ok else 'DIFF'}")
            assert ok, f"Checksum mismatch on {name}: wky={wchk[name]} drf={dchk[name]} c={cchk[name]} rs={rchk[name]}"


if __name__ == "__main__":
    main()
