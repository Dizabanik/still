#!/usr/bin/env python3
"""Reproducible Whisky vs C++20 vs Rust concurrency benchmark runner.
Reports ops/sec, ns/op, and p50/p99/p99.9 batch latency across repeated runs."""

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
        if len(parts) >= 3 and parts[1].startswith("ops=") and parts[2].startswith("ns="):
            name = parts[0]
            ops = int(parts[1].split("=")[1])
            ns = int(parts[2].split("=")[1])
            res[name] = (ops, ns)
    return res


def pct(vals, p):
    s = sorted(vals)
    idx = min(len(s) - 1, max(0, int(round((p / 100.0) * (len(s) - 1)))))
    return s[idx]


def run_reps(cmd, reps=REPS):
    agg = {}
    for _ in range(reps):
        r = subprocess.run(cmd, capture_output=True, text=True, check=True)
        for name, (ops, ns) in parse_lines(r.stdout).items():
            agg.setdefault(name, []).append(ns / max(ops, 1))
    return agg


def main():
    with tempfile.TemporaryDirectory() as tmp:
        td = Path(tmp)
        wky_bin = td / "bench_wky"
        cc_bin = td / "bench_cc"
        rs_bin = td / "bench_rs"

        r = subprocess.run([STILL, "-O3", "--target-cpu=native", str(HERE / "bench.wky"), "-o", str(wky_bin)],
                           capture_output=True, text=True)
        assert r.returncode == 0, f"Whisky bench compile failed:\n{r.stdout}\n{r.stderr}"
        cxx = "/opt/homebrew/opt/llvm/bin/clang++" if Path("/opt/homebrew/opt/llvm/bin/clang++").exists() else "c++"
        subprocess.run([cxx, "-std=c++20", "-O3", "-march=native", "-pthread", str(HERE / "bench.cc"), "-o", str(cc_bin)], check=True)
        subprocess.run(["rustc", "-C", "opt-level=3", "-C", "target-cpu=native", str(HERE / "bench.rs"), "-o", str(rs_bin)], check=True)

        # Warmup once
        for b in (wky_bin, cc_bin, rs_bin):
            subprocess.run([str(b)], capture_output=True, text=True, check=True)

        wky = run_reps([str(wky_bin)])
        cc = run_reps([str(cc_bin)])
        rs = run_reps([str(rs_bin)])

        print(f"Whisky vs C++20 vs Rust Concurrency Benchmarks ({REPS} runs, -O3)")
        print(f"{'Benchmark':<28} {'Lang':<7} {'M ops/s':>9} {'p50 ns/op':>10} {'p99 ns/op':>10} {'p99.9 ns/op':>12}")
        print("-" * 80)
        for name in wky:
            for lang, data in (("Whisky", wky), ("C++20", cc), ("Rust", rs)):
                if name not in data:
                    continue
                vals = data[name]
                p50 = pct(vals, 50)
                p99 = pct(vals, 99)
                p999 = pct(vals, 99.9)
                mops = 1000.0 / max(p50, 0.001)
                print(f"{name:<28} {lang:<7} {mops:>9.2f} {p50:>10.2f} {p99:>10.2f} {p999:>12.2f}")


if __name__ == "__main__":
    main()
