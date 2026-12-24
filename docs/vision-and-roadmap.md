# Project direction

MIR is the default Whisky compilation pipeline. Its verifier tracks
ownership and view origins before code generation. Contracts add proof
obligations for supported operations, and the direct native emitter can
produce Lean translation certificates for a narrower subset.
[Implementation status](../IMPLEMENTATION.md) · [MIR guide](compiler-and-toolchain/mir.md)

For numerical code today,
the [math module](stdlib/text-fs-math.md#complex-numbers-and-matrices)
provides complex-number records and matrix multiplication into a caller's
buffer. Function attributes control individual floating-point assumptions.
Future acceptance scenarios live in
[`tests/future-contracts.json`](../tests/future-contracts.json), with
corresponding workloads in
[`bench/future-contracts.json`](../bench/future-contracts.json).
