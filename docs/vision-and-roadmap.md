# Project direction

A recurring problem in Whisky is how to give a compiler information the
programmer already knows. When a parser returns a slice, the programmer
knows which buffer holds the text. When the parser indexes that slice,
the programmer may have checked its length a few lines earlier. The
language can retain those facts in an origin annotation or a contract and
check them at the relevant use. [Ownership](language-guide/memory-and-errors.md) ·
[Contracts](compiler-and-toolchain/verification.md)

Another problem comes up when the specification changes. A proof can
remain valid after a caller loses a guarantee. A specification anchor
checks the compatibility question separately, and a declared delta
lets a review inspect an intentional break.
[Public specifications](compiler-and-toolchain/verification.md#compare-public-specifications)

The [implementation status](../IMPLEMENTATION.md) describes the current
feature set. Proposed work is expressed as
[language acceptance scenarios](../tests/future-contracts.json) and
[benchmark workloads](../bench/future-contracts.json).
