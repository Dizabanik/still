# Whisky documentation

Whisky programs run as native executables. The compiler is called Still.
If you're new to the language, start with [Getting Still](getting-started/installation.md)
and [A first Whisky program](getting-started/hello-world.md).

## The language

- [Bindings and types](language-guide/basic-types-and-variables.md), [functions and operators](language-guide/functions-and-operators.md), and [control flow](language-guide/control-flow.md)
- [Arrays and slices](language-guide/slices-and-arrays.md), [iterators](language-guide/iterators.md), [tuples](language-guide/tuples-and-destructuring.md), [records](language-guide/structs-methods-and-impls.md), and [variants](language-guide/enums-and-tagged-unions.md)
- [Ownership and views](language-guide/memory-and-errors.md), [typed errors](language-guide/typed-errors.md), and [generic interfaces](language-guide/generics.md)
- [Printing](language-guide/formatted-io.md), [SIMD](language-guide/simd.md), [threads](language-guide/coroutines-and-channels.md), and [tensors and models](language-guide/tensors.md)

For a function that returns part of its input, start with
[ownership and views](language-guide/memory-and-errors.md). For one whose
caller relies on an exact result or on the absence of a trap, start with
[contracts](compiler-and-toolchain/verification.md).

## Libraries and interop

The [library guide](stdlib/README.md) explains how source imports and
native archives fit together. See
[collections](stdlib/collections.md), [allocators](stdlib/allocators.md),
[streams](stdlib/std-io.md), [text, files and math](stdlib/text-fs-math.md),
[processes](stdlib/std-process.md), and [host services](stdlib/services.md).
Native interfaces are covered in [C and C++ interop](design/c-cpp-interop.md)
and [C library calls](stdlib/stdc.md).

## Reference

- [Command-line options](compiler-and-toolchain/cli-reference.md), [project manifests](compiler-and-toolchain/projects-and-modules.md), and [diagnostics](compiler-and-toolchain/diagnostics-and-errors.md)
- [Parameter access and MIR](compiler-and-toolchain/mir.md), [concurrency checks](design/concurrency-and-threads.md), and [verification and release checks](compiler-and-toolchain/verification.md)
- [Optimization](compiler-and-toolchain/performance-guide.md) and [reviewing safety evidence](compiler-and-toolchain/reviewing-safety.md)

## Compiler development

[Source map](compiler-and-toolchain/source-architecture.md) ·
[Verifier coverage](compiler-and-toolchain/coverage-matrix.md) ·
[Vir](compiler-and-toolchain/d1-vir-experiment.md) ·
[Struct audit](compiler-and-toolchain/struct-readiness.md) ·
[Implementation status](../IMPLEMENTATION.md) ·
[Project direction](vision-and-roadmap.md)
