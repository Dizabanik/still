#!/usr/bin/env python3
"""Reproducible Whisky vs C++20 vs Rust systems microbenchmark runner.
Uses internal monotonic timers and verifies exact checksum parity across all 3 languages."""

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
        wky_bin = td / "sys_wky"
        cc_bin = td / "sys_cc"
        rs_bin = td / "sys_rs"

        r = subprocess.run([STILL, "-O3", "--target-cpu=native", str(HERE / "bench.wky"), "-o", str(wky_bin)],
                           capture_output=True, text=True)
        assert r.returncode == 0, f"Whisky systems bench compile failed:\n{r.stdout}\n{r.stderr}"
        cxx = "/opt/homebrew/opt/llvm/bin/clang++" if Path("/opt/homebrew/opt/llvm/bin/clang++").exists() else "c++"
        subprocess.run([cxx, "-std=c++20", "-O3", "-march=native", "-ffp-contract=off",
                        str(HERE / "bench.cc"), "-o", str(cc_bin)], check=True)
        subprocess.run(["rustc", "--edition=2021", "-C", "opt-level=3", "-C", "target-cpu=native",
                        "-C", "codegen-units=1", "-C", "panic=abort", "-C", "overflow-checks=no",
                        str(HERE / "bench.rs"), "-o", str(rs_bin)], check=True)

        # Warmup once
        for b in (wky_bin, cc_bin, rs_bin):
            subprocess.run([str(b)], capture_output=True, text=True, check=True)

        wky, wchk = run_reps([str(wky_bin)])
        cc, cchk = run_reps([str(cc_bin)])
        rs, rchk = run_reps([str(rs_bin)])

        print(f"Whisky vs C++20 vs Rust Systems Benchmarks ({REPS} runs, -O3, native CPU)")
        print(f"{'Benchmark':<24} {'Whisky ms':>10} {'C++20 ms':>10} {'Rust ms':>10} {'w/cpp':>7} {'w/rs':>7}  chk")
        print("-" * 80)
        for name in wky:
            wm = statistics.median(wky[name])
            cm = statistics.median(cc[name])
            rm = statistics.median(rs[name])
            ok = (wchk[name] == cchk[name] == rchk[name])
            print(f"{name:<24} {wm:>10.2f} {cm:>10.2f} {rm:>10.2f} {wm/cm:>7.2f} {wm/rm:>7.2f}  {'OK' if ok else 'DIFF'}")
            assert ok, f"Checksum mismatch on {name}: wky={wchk[name]} cpp={cchk[name]} rs={rchk[name]}"


if __name__ == "__main__":
    main()
