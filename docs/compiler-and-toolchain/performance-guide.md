# Optimization and benchmarks

When a bounds check proves unnecessary, it may disappear before the
program runs. LLVM IR gives you a way to see the result at a particular
optimization level. Still defaults to `-O2`. This example requests both
the `-O3` program and the report associated with that build.

```sh
mkdir -p build
still -O3 --emit-ir build/program.ll \
  --optimization-report=build/opt.json program.wky -o build/program
```

The report counts static IR operations before and after the passes and can
attribute tagged operations to source sites. Profile a running program for
execution frequencies. For proof-driven check removal, compare verified
and draft IR for the same function and review the public entry guard.
[Proof facts and lowering](verification.md#follow-facts-into-code-generation)

## Profile-guided optimization

Static optimization can see that a branch has two successors, but it
may have no way to know that real inputs almost always take one of them.
Profile-guided optimization supplies that information from an
instrumented run. Use the same LLVM 21 toolchain to collect and merge it.

```sh
still --pgo-gen --emit-obj build/instrumented.o \
  program.wky -o build/instrumented
LLVM_PROFILE_FILE=build/run.profraw ./build/instrumented
llvm-profdata merge -output=build/run.profdata build/run.profraw
still -O3 --pgo-use=build/run.profdata --emit-obj build/program.o \
  program.wky -o build/program
```

## Compare equivalent workloads

Check each implementation's result before measuring. Use an idle host
and record optimization level, bounds policy, toolchain and hardware.
The matched runner rebuilds Whisky, C and Rust workloads, checks
independent expected results, and records sample timings, medians,
median absolute deviations and artifact hashes.

```sh
python3 scripts/bench.py --still build-cmake/still \
  --filter runtime_mix --quick --verify-only --sanitize-c --json build-cmake/verified.json
python3 scripts/bench.py --still build-cmake/still \
  --filter runtime_mix --runs 9 --warmups 2 --json build-cmake/measurements.json
```

Report the workload and relevant constraints with the timing. A case that
changes buffering, allocation, or the bounds policy is measuring a
different configuration. [Benchmark workloads and harnesses](../../bench/README.md)
