# Vir, the SSA verification path

[Whisky manual](../README.md) / [Inside Still](../README.md#inside-still)

A contract checker has to remember which version of a variable a
condition refers to. Suppose a loop increments an index. The bound at
the start of the iteration and the value after the increment describe
different states. Vir expresses supported MIR functions in static single
assignment form so the obligations can refer to each version explicitly.
An independent extractor inventories the expected obligations, including
the operation, its operands and the path conditions.

`still --vir-check file.wky` runs this checker on supported functions.
It uses cvc5 and Ethos for independent CPC evidence.
[Tool requirements](../verification/modes.md#choose-a-proof-mode)

## What the Lean models cover

| Model | Examples of the claims it treats |
| --- | --- |
| [M0](../../lean/WhiskyVir/SoundnessM0.lean) | Straight-line scalar operations, a branch and trap obligations |
| [M1](../../lean/WhiskyVir/SoundnessM1.lean) | Induction over loops, breaks, recursive measures and ghost erasure |
| [M2](../../lean/WhiskyVir/SoundnessM2.lean) | Array prefixes, swap, permutation and midpoint arithmetic |
| [M3](../../lean/WhiskyVir/SoundnessM3.lean) | Calls, disjoint loans, cleanup, rollback, representation and manifests |

[WhiskyProof](../../lean/WhiskyProof) contains reusable lemmas. To check a
candidate against a generated challenge, see [external proof checks](../verification/certificates.md).

## Arithmetic mode

The default bit-vector encoding models fixed-width values directly.
`--vir-math-int` selects mathematical integers for the supported linear
fragment. Mathematical integer reasoning still needs evidence that
machine operations stay within their range. Use bit-vector mode when
wrapping, shifts or bit patterns are essential to the claim.

The [Vir implementation](../../src/verify/vir) contains lowering, VC
generation, independent extraction and manifest validation. The
[Lean WhiskyVir models](../../lean/WhiskyVir) cover specific modeled
fragments. Use [the Vir fixtures](../../scripts/test_vir_phase2.py) and
[the modular proof fixtures](../../scripts/test_phase2_foundations.py)
to see supported operations and tests that deliberately break a claim.

## Why a custom verification IR

The design experiment compared a prototype encoding with Why3 1.8.2
over bounded array, loop, recursion and rollback examples. Direct
MIR coordinates and a shared obligation inventory made it easier to bind
a certificate to the originating Whisky operation. One independently
checked midpoint proof took 9575 ms for the 64-bit bit-vector encoding
and 48 ms for the corresponding mathematical integer encoding. The
prototype used hand-constructed SMT inputs while Why3 ran its full
frontend and VC generator. [Original experiment and results](https://github.com/Dizabanik/still/blob/6042ac9/docs/compiler-and-toolchain/d1-vir-experiment.md)
