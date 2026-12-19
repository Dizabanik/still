#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare Whisky and C loops calling the same separately compiled C callback."""
import argparse
import json
from pathlib import Path
import platform
import random
import shutil
import statistics
import tempfile

from bench_memory import digest
from bench_process import run_measured
from test_c_struct_layout import run


ROOT = Path(__file__).resolve().parents[1]
SOURCES = ROOT / "bench/managed"


def oracle(rounds, seed):
    cycles, tail = divmod(rounds, 16)
    state = seed + cycles * 120 + tail * (tail - 1) // 2
    return f"{state % 2**64}\n".encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--still", type=Path, default=ROOT / "build-cmake/still")
    parser.add_argument("--clang", default=shutil.which("clang-21") or "clang")
    parser.add_argument("--rounds", type=int, default=100_000_000)
    parser.add_argument("--seed", type=int, default=12345)
    parser.add_argument("--samples", type=int, default=9)
    parser.add_argument("--warmups", type=int, default=2)
    parser.add_argument("--verify-only", action="store_true")
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    if not 0 <= args.rounds <= 100_000_000 or not 0 <= args.seed < 2**64 or args.samples < 3 or args.warmups < 0:
        parser.error("invalid input range or sample count")
    still = args.still.resolve()
    with tempfile.TemporaryDirectory(prefix="still-bench-c-callback-") as directory:
        work = Path(directory)
        binaries = {"whisky": work / "whisky", "c": work / "native"}
        implementation = SOURCES / "c_callback_native.c"
        c_source = SOURCES / "c_callback.c"
        whisky_source = SOURCES / "c_callback.wky"
        run([args.clang, "-std=c11", "-O3", "-c", implementation, "-o", "callback.o"], work)
        run([args.clang, "-std=c11", "-O3", c_source, "callback.o", "-o", binaries["c"]], work)
        run([still, "-O3", whisky_source, "--link-object", "callback.o", "-o", binaries["whisky"]], work)
        for rounds, seed in ((0, 0), (1, 21), (15, 11), (16, 20), (17, 2**64 - 2), (args.rounds, args.seed)):
            expected = oracle(rounds, seed)
            for binary in binaries.values():
                assert run([binary, str(rounds), str(seed)], work) == expected

        report = {"rounds": args.rounds, "seed": args.seed, "platform": platform.platform(),
                  "clang": run([args.clang, "--version"], work).decode().splitlines()[0],
                  "still": run([still, "--version"], work).decode().strip(),
                  "sha256": {name: digest(path) for name, path in {
                      "still": still, "c_source": c_source, "whisky_source": whisky_source,
                      "callback_source": implementation, "callback_object": work / "callback.o",
                      **binaries}.items()},
                  "warmups": args.warmups, "cases": {name: [] for name in binaries},
                  "native_work": "Same callback object for both. The compiler cannot see the callback body. "
                                 "Whisky also checks for null before dispatch."}
        if args.verify_only:
            print("C callback benchmark passed independent output checks")
        else:
            rng = random.Random(253)
            expected = oracle(args.rounds, args.seed)
            for sample in range(-args.warmups, args.samples):
                order = list(binaries)
                rng.shuffle(order)
                for position, name in enumerate(order):
                    output, measurement = run_measured(
                        [binaries[name], str(args.rounds), str(args.seed)], work)
                    assert output == expected
                    if sample >= 0:
                        report["cases"][name].append({**measurement, "sample": sample, "order": position})
            for name, samples in report["cases"].items():
                times = [sample["elapsed_ms"] for sample in samples]
                median = statistics.median(times)
                print(f"{name}: {statistics.fmean(times):.3f} ms mean, {median:.3f} ms median, "
                      f"{statistics.median(abs(t - median) for t in times):.3f} ms MAD")
        if args.json:
            args.json.parent.mkdir(parents=True, exist_ok=True)
            args.json.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
