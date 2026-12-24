# Optimization and benchmarks

The ordinary compiler uses LLVM with `-O2` by default. Change the
optimization level with `-O0` through `-O3`. Benchmark the flags you
intend to ship, including bounds checks. If you need to inspect emitted
code, give its artifacts explicit paths.

```sh
mkdir -p build
still -O3 --emit-ir build/program.ll \
  --optimization-report=build/opt.json program.wky -o build/program
```

The optimization report counts static IR operations before and after the
passes and can track tagged operations per source site. Use timings or
a runtime profiler when you need execution counts.

## Profile-guided optimization

Use Clang and `llvm-profdata` from the same LLVM 21 toolchain.
Build an instrumented executable, run representative inputs, then merge
the collected raw profile.

```sh
still --pgo-gen --emit-obj build/instrumented.o \
  program.wky -o build/instrumented
LLVM_PROFILE_FILE=build/run.profraw ./build/instrumented
llvm-profdata merge -output=build/run.profdata build/run.profraw
still -O3 --pgo-use=build/run.profdata --emit-obj build/program.o \
  program.wky -o build/program
```

## Compare equivalent workloads

The matched benchmark runner rebuilds Whisky, C and Rust implementations
and checks their results against independent oracles. It records individual
samples, medians, median absolute deviations, toolchain details and
artifact hashes. Use `--verify-only` for validation and run measurements
separately on an idle host.

```sh
python3 scripts/bench.py --still build-cmake/still \
  --filter runtime_mix --quick --verify-only --sanitize-c --json build-cmake/verified.json
python3 scripts/bench.py --still build-cmake/still \
  --filter runtime_mix --runs 9 --warmups 2 --json build-cmake/measurements.json
```

A comparison applies to the reported workload and configuration. Historical
cases can differ in scheduling, bounds checks or buffering policy. The
[benchmark guide](../../bench/README.md) lists the matched workloads,
measurement controls and specialized harnesses.
