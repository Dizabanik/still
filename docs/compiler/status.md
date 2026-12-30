# Which guarantees apply to my program?

[Whisky manual](../README.md) / [Inside Still](../README.md#inside-still)

Suppose you've checked a decoder and a reviewer asks “could it read
outside the packet?” Start with the operation you used.

* An ordinary slice subscript has a bounds check under the default
  safe policy. If the check fails, the program can trap.
* A [fallible range](../sequences/reference.md) gives the caller a
  chance to recover. A [borrow](../ownership/intro.md) keeps the
  storage available until you're done with it.
* A successful [`@no_abort` proof](../verification/intro.md) covers the
  modeled failure cases in the verified body under its assumptions.
  Read the inventory to see what was established in callers and callees.
* An unsafe pointer passed in by C may have no trustworthy extent.
  Review the [native boundary](../interop/unsafe.md) independently.

## Where the proofs end

The source verifier reasons about [MIR](mir.md). A solver certificate
checks a formula. It still matters whether the verifier generated the
right formula, covered every path, and applied the result at the right
instruction. [Vir](vir.md) has its own obligation checks. The Lean
models under [WhiskyVir](../../lean/WhiskyVir) formalize selected cases.

To prove a property of a particular function in Lean, extract
[its functional model](../verification/lean-model.md). Review the
statement as well as the proof. A successful check doesn't tell you
whether the theorem covered all inputs or all failure paths.

Still trusts its lowering, LLVM 21, the linker and the runtime. Object
inspection checks particular properties of the generated code. VCC is
retired. A [release manifest](../verification/release.md) identifies
evidence and dependencies for an artifact. It doesn't establish a
machine-checked proof of that executable.

## Reading older examples

Some regression fixtures intentionally preserve the old language.
Check [retired cases](../../tests/retired-contracts.json) before
copying them. For `drip`, `sip` or `chan<T>` see [structured work
and channels](../concurrency/intro.md). For boxed interface views use
[static interfaces](../generics/intro.md) or an [enum](../language/variants.md).
For `filter`, `press` or `dregs` see [typed results](../language/errors.md).
A growable buffer is now a [vector](../library/collections.md).

[Proposed language cases](../../tests/future-contracts.json) and
[future workloads](../../bench/future-contracts.json) record ideas.
For behavior in this checkout start with the [test harness](../../tests/README.md)
and [support summary](../../IMPLEMENTATION.md).
