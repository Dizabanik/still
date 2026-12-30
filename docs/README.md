# The Whisky manual

A message arrives in a buffer. Its first byte says how many more to read.
What if the sender stops halfway through? And when can we reuse the buffer?

[Install Whisky](learn/install.md), then [write your first program](learn/first-program.md).
We'll start with three bytes and end up with [a decoder](learn/decoder.md)
that returns part of the input without copying it. We'll see why
a bounds proof can succeed even when a message is incomplete.

## Running the examples

The examples use names such as `read.wky` for the Whisky code
shown on the page. The filename in a command can be any name
you've given that example.

| What would you like to see? | Command |
| --- | --- |
| The output of a program with `main` | `wky run read.wky` |
| Whether a function checks on its own | `wky check read.wky` |
| Which properties Still proved | `wky verify read.wky` |

For projects with several files, see [Working with `wky`](tools/wky.md).

By default `wky` asks for trap freedom and termination across the
program. Some examples concentrate on one language feature, use
infallible allocation or call libraries outside that proof coverage.
For those, `wky run --contracts example.wky` or
`wky check --contracts example.wky` selects [declared contracts](verification/modes.md).
This keeps the ownership and runtime checks. It gives a narrower
guarantee. Deliberately broken examples explain which check should fail.

If you're looking something up, try the [safety rules](verification/rules.md),
[attributes](language/attributes.md), [library declarations](api/README.md)
or [Still command-line reference](tools/commands.md).

## Writing safe programs

* **Who can use this memory?** [Borrow, copy or move](ownership/intro.md) ·
  [Returning and storing views](ownership/views.md) ·
  [Returning a writable view](ownership/mutable-views.md) · [Access modes and cleanup](ownership/reference.md) ·
  [Fixing borrow errors](ownership/pitfalls.md)
* **What if the input is bad?** [Typed errors](language/errors.md) ·
  [Propagating errors with `try`, `@from` and `else`](language/propagation.md) ·
  [Bounds and fallible slices](sequences/reference.md) · [Unsafe operations](interop/unsafe.md)
* **What should the compiler prove?** [Your first contract](verification/intro.md) ·
  [Inferred contracts](verification/inference.md) · [Choosing a rule](verification/rules.md) · [Mutable state and rollback](verification/state.md) ·
  [Loops, recursion and lemmas](verification/loops.md) · [Proofs by induction](verification/induction.md) ·
  [Proving a property in Lean](verification/lean-model.md)
* **What can this call do?** [Effect bounds](language/effects.md) ·
  [Blocking under a lock](concurrency/checks.md#blocking-under-a-lock)
* **What did it prove?** [Proof modes](verification/modes.md) ·
  [Reading the evidence](verification/review.md) · [Limits of the guarantees](compiler/status.md)

## The language

* [Names, numbers and conversions](language/numbers.md) · [Functions and operators](language/functions.md) ·
  [Executable specifications with `math fn`](language/math.md) ·
  [Lambdas and captures](language/lambdas.md) · [Effects and purity](language/effects.md) ·
  [Control flow](language/control.md) · [Formatted output](language/printing.md)
* [Tuples and destructuring](language/tuples.md) · [Structs and methods](language/records.md) ·
  [Enums, tagged unions and patterns](language/variants.md)
* [Arrays and slices](sequences/intro.md) · [Range syntax](sequences/reference.md) ·
  [Editing a sequence](sequences/edits.md) · [Iterators](sequences/iterators.md) ·
  [Pipelines and folds](sequences/pipelines.md) · [Iterator reference](sequences/iterator-reference.md)
* [Generics and interfaces](generics/intro.md) · [Compile-time values](generics/values.md) ·
  [Function arguments and effect polymorphism](generics/functions.md) ·
  [Storing functions with `box_lambda`](generics/boxes.md)
* [Parallel calls, tasks and cancellation](concurrency/intro.md) · [Channels, locks, atomics and progress](concurrency/checks.md)
* [SIMD and masks](performance/simd.md) · [Vector operations](performance/vectors.md)
* [Built-in names](language/builtins.md) · [Attributes](language/attributes.md)

## Low-latency systems and HFT

For a market data feed, [compute a midpoint in integer ticks](performance/quotes.md).
Find the quote that breaks the calculation, decide what to do with it,
and ask Still to keep allocation and blocking out of the arithmetic.
Then [receive a quote over UDP](performance/feed.md),
[hand prices to another thread](performance/queue.md) and see what
happens when the queue fills. [Measure the native program](performance/measurement.md)
to see the cost of the checks that remain. For a configurable price
limit, see [building a rule before the first order arrives](generics/boxes.md#which-part-allocates).

## Machine learning

[Multiply a batch by a weight matrix](ml/tensors.md) and see how Still
finds a shape mismatch. [Train and reload a classifier](ml/training.md)
using LibTorch and exchange data with Python through SafeTensors.
For a custom layer see [model state, hooks and kernels](ml/reference.md)
and [Torch operations](ml/operations.md).

## Libraries and native code

* [Library guide](library/README.md) · [All module declarations](api/README.md)
* [Vectors](library/collections.md) · [Sorting and searching](library/sorting.md) ·
  [Maps and sets](library/maps.md) · [Allocators and arenas](library/allocators.md)
* [Streams](library/streams.md) · [Text, files, JSON and math](library/data.md) ·
  [Processes](library/processes.md) · [Networking and host services](library/services.md)
* [C and C++ interop](interop/c.md) · [C library calls](interop/libc.md)

## Building and shipping a program

* [The `wky` command](tools/wky.md) · [Modules and projects](tools/projects.md) · [Testing](tools/testing.md) ·
  [Diagnostics](tools/diagnostics.md) · [Still command line](tools/commands.md)
* [Compatibility with existing callers](verification/compatibility.md) ·
  [Checking certificates and Lean proofs](verification/certificates.md) · [Release policy](verification/release.md)

## Inside Still

[Reading MIR](compiler/mir.md) · [Verifier coverage](compiler-and-toolchain/coverage-matrix.md) ·
[Vir](compiler/vir.md) · [Compiler source map](compiler/source.md) ·
[Testing changes to structs and interfaces](compiler/structs.md) ·
[Implementation status](../IMPLEMENTATION.md) · [Contributing](../CONTRIBUTING.md)
