# Did we remove the check?

[Whisky manual](../README.md) / [Low-latency systems and HFT](../README.md#low-latency-systems-and-hft)

Save the [complete quote example](quotes.md#separate-feed-policy-from-arithmetic)
as `quote.wky`. We know the subtraction fits.
To see how Still used that fact, keep the target and optimization level
fixed and compare these outputs for the same source.

```sh
wky build --emit-mir-ir proved.ll quote.wky
wky build --reinstate-checks --emit-mir-ir guarded.ll quote.wky
```

A checked entry wrapper and a private body can coexist. Find the
caller's actual destination before counting traps. If LLVM has
inlined the helper, inspect the caller. For the native CPU use
`--target-cpu=native` only when the deployment hardware is compatible.

When a bounds check proves unnecessary, it may disappear before the
program runs. LLVM IR gives you a way to see the result at a particular
optimization level. Still defaults to `-O2`. This example requests both
the `-O3` program and the report associated with that build.

```sh
mkdir -p build
wky build -O3 --emit-ir build/program.ll \
  --optimization-report=build/opt.json program.wky -o build/program
```

The report counts static IR operations before and after the passes and can
attribute tagged operations to source sites. Profile a running program for
execution frequencies. Both commands for `quote.wky` run the proofs.
`--reinstate-checks` lets you isolate their effect on check removal.
A draft build also changes which proofs run.
[Proof facts and lowering](../verification/modes.md#follow-facts-into-code-generation)

## Which function did the object check inspect?

When a `@no_abort` helper or lambda has been inlined, Still follows
the calls back to the surviving callers. A reachable trap there or a
stack budget violation can fail the check. A `@boundary` or `@secret`
function still needs its own symbol. On supported targets the secret
data check follows address calculations, including the base pointer,
and looks for secret-dependent branches and variable-latency instructions
such as division.

For an exported function with a precondition, compare the entry
wrapper with its private `__wky_proven_` body. LLVM attributes such
as `willreturn`, `memory(none)` and `speculatable` may apply to an
eligible proved body. Its wrapper may still trap on invalid input.
Check the attributes of the function that actually gets called.

## Profile-guided optimization

Static optimization can see that a branch has two successors, but it
may have no way to know that real inputs almost always take one of them.
Profile-guided optimization supplies that information from an
instrumented run. Use the same LLVM 21 toolchain to collect and merge it.

```sh
wky build --pgo-gen --emit-obj build/instrumented.o \
  program.wky -o build/instrumented
LLVM_PROFILE_FILE=build/run.profraw ./build/instrumented
llvm-profdata merge -output=build/run.profdata build/run.profraw
wky build -O3 --pgo-use=build/run.profdata --emit-obj build/program.o \
  program.wky -o build/program
```

## Which function runs next?

Consider a loop that calls four [boxed functions](../generics/boxes.md)
in turn. If `i` starts at zero and increases by one, `i & 3` picks
`0, 1, 2, 3, 0, 1, …`. Unrolling four iterations can expose the whole
cycle to LLVM. Now choose the function with `(acc ^ i) & 3`, where
`acc` is the previous result. The next choice depends on what the
last function returned.

The [lambda benchmark](../../scripts/bench_lambdas.py) runs both
cases. From the repository root, with `clang++` or `g++` and `rustc`
on your path, run

```sh
python3 scripts/bench_lambdas.py build-cmake/still 7
```

Compare `box_lambda_dispatch` with `box_lambda_dynamic_vec`. The
second case also indexes a vector, so the timing difference includes
more than the cost of choosing a function. The other cases exercise a
generic traversal, a mutable generator, a filter and fold, and a native
callback. For each workload the script checks that Whisky, C++20 and
Rust print the same checksum, warms up each program, then reports
median elapsed times for seven runs.

At `-O2` and `-O3` outside draft mode, Still looks for a small LLVM
`switch` in the loop header. The counter must step by one in either
direction. Masks `1`, `3` and `7` suggest unrolling by 2, 4 and 8
respectively. The [pass](../../src/backend/mir_to_llvm/loop_version_opt.c)
skips loops with existing loop metadata, calls left in the switch
arms or more than 64 instructions in the matched blocks. This is a
hint to LLVM. Inspect the optimized code to see whether the dispatch
survived.

## Where did the scalar loop go?

In a [sum of squares](../sequences/pipelines.md), look for several
independent accumulators. Still recognizes some `u8` and `u16`
square and dot-product loops with wider accumulation. It can process
a group of elements together and finish the tail one element at a
time. For some small vector loops it can increase the unroll factor
from two to four.

Contiguous slice fills can lower to `memset` for byte values or zero,
and to repeated vector stores plus a scalar tail for supported wider
elements. A strided view still needs to respect the gaps. Compare
lengths just below and above the vector width as well as exact multiples.

The [inference and math benchmark](../../scripts/bench_math_fn_and_infer.py)
compares verified builds with checks reinstated, C++ and Rust. It also
measures cold and warm verification.

```sh
python3 scripts/bench_math_fn_and_infer.py build-cmake/still
```

## How much did the proof change?

The [proof optimization benchmarks](../../bench/proof_opt/bench.wky)
include filling a slice and copying it in reverse. From the checkout,
with a C compiler and `rustc` available, run

```sh
python3 bench/proof_opt/run_bench.py build-cmake/still
```

The runner builds verified and draft Whisky, C and Rust at `-O3`
for the host CPU. It warms up each binary, reports medians of seven
runs and compares checksums. A ratio `drf/prv` above one means the
draft program took longer. Look at the IR before attributing the
difference to any one eliminated check. If a time rounds to zero,
inspect what work survived optimization before interpreting the ratio.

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
