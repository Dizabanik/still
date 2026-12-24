# Benchmarks

Run from the repository root. The [workload manifest](manifest.json)
selects sources, inputs and comparisons. The runner compiles the Whisky,
C and Rust sources for each invocation.

```sh
python3 scripts/bench.py --list
python3 scripts/bench.py --still build-cmake/still --filter runtime_mix \
  --quick --verify-only --sanitize-c
python3 scripts/bench.py --still build-cmake/still --filter runtime_mix \
  --runs 9 --warmups 2 --json build-cmake/bench.json
```

`runtime_mix` passes the quick correctness check on the current
compiler. The other five matched workloads still need updates to their
Whisky fixtures for MIR's read-only slices or definite initialization
rules. `bench-verify` runs the whole matched set and currently reports
those failures.

## Read the timing

The interval measures the entire process from launch to exit, including
initialization and output. Compilation, independent oracle calculation
and sanitizer builds happen outside that interval. Each language runs in
seeded randomized order with the same warmup and sample counts.

Before reporting a sample, the matched suite checks the timed input
against an independent model. It retains the samples, median, median
absolute deviation, build commands, compiler versions, and binary and
source hashes. Use `--iterations` to increase work inside the process
if startup dominates. Measure on an idle system with the same build
and power settings for the compared runs.

## Workloads

| Matched workload | Work inside the program |
| --- | --- |
| `runtime_mix` | Runtime-seeded integer recurrence |
| `dynamic_gather` | Checked indexed reads and writes with varying active lengths |
| `indexed_graph` | Dependent traversal and updates over inline nodes |
| `overlap_views` | Ordered writes through overlapping ranges |
| `matrix4` | Integer matrix and vector recurrence using explicit buffers |
| `ring_pipeline` | Fill, process and drain fixed buffers on one thread |

## Archived workload sources

The historical suite and several specialized harnesses predate the MIR
migration. Cases using cooperative channels, descriptor operations or
generated C++ class adapters require the compiler from the corresponding
historical checkout.

Published measurements apply to the workload, flags and toolchain used
at the time. [September 2026 measurements](COMPILER_FIXES_2026-09-12.md) ·
[Future workload scenarios](future-contracts.json) ·
[Optimization guide](../docs/compiler-and-toolchain/performance-guide.md)
