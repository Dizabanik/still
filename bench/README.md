# Benchmarks

Run from the repository root. The [workload manifest](manifest.json)
selects sources, inputs and comparisons. The runner builds Whisky and
Rust plus the C or C++ reference named by the workload.

```sh
python3 scripts/bench.py --list
cmake --build build-cmake --target bench-verify
python3 scripts/bench.py --still build-cmake/still \
  --runs 9 --warmups 2 --json build-cmake/bench.json
```

`bench-verify` checks all six matched workloads against their oracles
with quick inputs and untimed C sanitizer builds. The Whisky fixtures
initialize inline buffers before use and retain active-range checks
where the logical length is smaller than the buffer.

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

## Standard library benchmarks

The `stdlib` suite compares Whisky's vectors and sorts with Rust's `Vec`
and slice sorts, and C++'s `std::vector`, `std::sort` and
`std::stable_sort`. Validation compares all three outputs to an
independent model. Timing includes startup, input generation, collection
operations and output.

```sh
cmake --build build-cmake --target bench-stdlib-verify
python3 scripts/bench.py --suite stdlib --still build-cmake/still \
  --runs 9 --warmups 2 --json build-cmake/stdlib-bench.json
```

The verification target also runs untimed C++ ASan and UBSan builds.
The default sort comparison uses unstable algorithms. The stable
comparison uses Whisky's mergesort and the stable sorts from each
reference library. The implementations can use different strategies
to satisfy the same ordering and stability requirements.

**TODO — Sort optimization.** Time the sorting step separately from input
generation and output. Profile `std.algo.sort` and `std.algo.mergesort`
against C++ and Rust across sizes, using random, nearly sorted and
duplicate-heavy inputs as well as wide records. Use those results to tune
the partition and merge loops while preserving MIR safety checks, the
default sort's heap-free behavior and mergesort's stability.

The vector matrix repeats short workloads in each process and sweeps
element count, layout and reservation policy. Every run appends values,
consumes them in reverse order and checks a position-weighted checksum.

| Element | Timed vector sizes | Capacity policy |
| --- | ---: | --- |
| `u8` | 64 and 2,097,152 | Reserved |
| `i64` | 4,096 and 5,000,000 | Growing and reserved, respectively |
| `f64` | 4,096 and 1,048,576 | Reserved |
| 32-byte record | 655,360 | Reserved and growing |

Use `--filter stdlib_vec` to run the vector workloads independently.
The floating workloads use exact quarter-unit values. The record
checksum includes all four fields. Growing cases use each implementation's
normal capacity growth policy.

## Archived workload sources

The historical suite and several specialized harnesses predate the MIR
migration. Cases using cooperative channels, descriptor operations or
generated C++ class adapters require the compiler from the corresponding
historical checkout.

Published measurements apply to the workload, flags and toolchain used
at the time. [September 2026 measurements](COMPILER_FIXES_2026-09-12.md) ·
[Future workload scenarios](future-contracts.json) ·
[Optimization guide](../docs/compiler-and-toolchain/performance-guide.md)
