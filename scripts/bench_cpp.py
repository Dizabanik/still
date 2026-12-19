#!/usr/bin/env python3
"""Compare checked Whisky class calls and ordinary C++ calls to one native method."""
import argparse
import json
from pathlib import Path
import platform
import random
import shutil
import statistics
import sys
import tempfile

from bench_process import run_measured
from bench_memory import digest
from test_c_struct_layout import IMPORTER, run


ROOT = Path(__file__).resolve().parents[1]
SOURCES = ROOT / "bench/managed"


def oracle(rounds, seed):
    final = seed
    checksum = rounds * seed
    for index in range(min(rounds, 8)):
        count = (rounds - 1 - index) // 8 + 1
        amount = (index ^ seed) & 7
        final += amount * count
        checksum += amount * (count * (rounds - index) - 4 * count * (count - 1))
    mask = (1 << 64) - 1
    return f"{checksum & mask} {final & mask}\n".encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--still", type=Path, default=ROOT / "build-cmake/still")
    parser.add_argument("--clang", default=shutil.which("clang-21") or "clang")
    parser.add_argument("--rounds", type=int, default=20_000_000)
    parser.add_argument("--seed", type=int, default=12345)
    parser.add_argument("--samples", type=int, default=9)
    parser.add_argument("--warmups", type=int, default=2)
    parser.add_argument("--class-exchange", action="store_true",
                        help="include an owned class return and a reference argument")
    parser.add_argument("--verify-only", action="store_true")
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    if not 0 <= args.rounds <= 100_000_000 or not 0 <= args.seed < 2**64 or args.samples < 3 or args.warmups < 0:
        parser.error("invalid input range or sample count")
    still = args.still.resolve()
    inputs = [str(args.rounds), str(args.seed)]
    with tempfile.TemporaryDirectory(prefix="still-bench-cpp-") as directory:
        work = Path(directory)
        source = work / ("cpp_counter_exchange.wky" if args.class_exchange else "cpp_counter.wky")
        shutil.copyfile(SOURCES / source.name, source)
        (work / "implementation.cpp").write_text('#define WKY_BENCH_IMPLEMENTATION\n#include "cpp_counter.hpp"\n')
        run([args.clang, "-std=c++17", "-O3", "-c", "-I", SOURCES, "implementation.cpp", "-o", "native.o"], work)
        run([sys.executable, IMPORTER, SOURCES / "cpp_counter.hpp", "--clang", args.clang,
             "--class", "bench::Counter", "--cpp-bitcode", "binding.bc", "-o", "counter-bindings.wky"], work)
        run([args.clang, "-x", "ir", "-O3", "-c", "binding.bc", "-o", "binding.o"], work)
        cxx_flags = ["-DWKY_BENCH_CLASS_EXCHANGE"] if args.class_exchange else []
        run([args.clang, "-std=c++17", "-O3", *cxx_flags, SOURCES / "cpp_counter.cpp", "native.o",
             "-l" + ("c++" if sys.platform == "darwin" else "stdc++"), "-o", "cpp"], work)
        binaries = {"whisky_object": work / "whisky-object",
                    "whisky_bitcode": work / "whisky-bitcode", "cpp": work / "cpp"}
        run([still, "-O3", source, "--link-c++", "--link-object", "binding.o",
             "--link-object", "native.o", "-o", binaries["whisky_object"]], work)
        run([still, "-O3", source, "--link-c++", "--link-bitcode", "binding.bc",
             "--link-object", "native.o", "-o", binaries["whisky_bitcode"]], work)
        for rounds, seed in ((0, 0), (1, 3), (9, 17), (41, 2**64 - 2), (args.rounds, args.seed)):
            expected = oracle(rounds, seed)
            for binary in binaries.values():
                assert run([binary, str(rounds), str(seed)], work) == expected

        verified_pins = None
        if args.class_exchange:
            instrumented = work / "whisky-metrics"
            run([still, "-O3", "--memory-metrics", source, "--link-c++", "--link-bitcode", "binding.bc",
                 "--link-object", "native.o", "-o", instrumented], work)
            verified_pins = []
            for measured_rounds in (0, 1, 41):
                pins = 2 * measured_rounds
                assert run([instrumented, str(measured_rounds), "3", "pins"], work) == (
                    f"{pins}\n".encode() + oracle(measured_rounds, 3))
                verified_pins.append({"rounds": measured_rounds, "resource_pins": pins})

        report = {"rounds": args.rounds, "seed": args.seed, "class_exchange": args.class_exchange,
                  "platform": platform.platform(),
                  "clang": run([args.clang, "--version"], work).decode().splitlines()[0],
                  "still": run([still, "--version"], work).decode().strip(),
                  "sha256": {name: digest(path) for name, path in {
                      "still": still, "cpp_source": SOURCES / "cpp_counter.cpp",
                      "whisky_source": source, "header": SOURCES / "cpp_counter.hpp",
                      "binding_bitcode": work / "binding.bc", "native_object": work / "native.o",
                      **binaries}.items()},
                  "warmups": args.warmups, "cases": {name: [] for name in binaries},
                  "instrumented_pin_counts": verified_pins,
                  "native_work": "Same separately compiled C++ method and native heap allocation pattern. "
                                 "Whisky includes resource validation, pinning and adapter calls."}
        rng = random.Random(253)
        if not args.verify_only:
            for sample in range(-args.warmups, args.samples):
                order = list(binaries)
                rng.shuffle(order)
                for position, name in enumerate(order):
                    output, measurement = run_measured([binaries[name], *inputs], work)
                    assert output == oracle(args.rounds, args.seed)
                    if sample >= 0:
                        report["cases"][name].append({**measurement, "sample": sample, "order": position})
            for name, samples in report["cases"].items():
                times = [sample["elapsed_ms"] for sample in samples]
                median = statistics.median(times)
                print(f"{name}: {statistics.fmean(times):.3f} ms mean, {median:.3f} ms median, "
                      f"{statistics.median(abs(t - median) for t in times):.3f} ms MAD")
        else:
            print("C++ class benchmark passed independent output checks")
        if args.json:
            args.json.parent.mkdir(parents=True, exist_ok=True)
            args.json.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
