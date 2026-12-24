# Whisky documentation

Still uses MIR for regular builds and `--check`. The compiler checks
ownership and view lifetimes on this path and can prove annotated
function contracts. [Install still](getting-started/installation.md) ·
[Build your first program](getting-started/hello-world.md)

## Write and verify MIR code

- [Build and inspect MIR](compiler-and-toolchain/mir.md) for parameter access, ownership transfers and views.
- [Contracts and verification](compiler-and-toolchain/verification.md) for writing contracts, interpreting solver results, and checking Lean and object artifacts.
- [Review safety and proof evidence](compiler-and-toolchain/reviewing-safety.md) for reviewing call boundaries, specification changes and proof coverage.
- [Command-line reference](compiler-and-toolchain/cli-reference.md) to choose between checking source, building a binary and checking an artifact.

## Learn the language

| Topic | What it covers |
| --- | --- |
| [Bindings and types](language-guide/basic-types-and-variables.md) | Declarations, literals, arithmetic, conversions, and `orbit` |
| [Functions and operators](language-guide/functions-and-operators.md) | Calls, effects, attributes, and operator methods |
| [Control flow](language-guide/control-flow.md) | Branches, loops, matches, and `defer` |
| [Arrays and slices](language-guide/slices-and-arrays.md) | Inline storage, index checks, and subranges |
| [Tuples and destructuring](language-guide/tuples-and-destructuring.md) | Multiple return values and binding patterns |
| [Structs and methods](language-guide/structs-methods-and-impls.md) | Initialization, receivers, embedding, lifecycle, and static interfaces |
| [Enums and tagged unions](language-guide/enums-and-tagged-unions.md) | Variants, patterns, and owned payloads |
| [Generics](language-guide/generics.md) | Generic functions and structs, bounds, and associated types |
| [Memory](language-guide/memory-and-errors.md) | Owners, borrowed views, and raw pointers |
| [Typed errors](language-guide/typed-errors.md) | Options, results, propagation, and handlers |
| [Send values across threads](language-guide/coroutines-and-channels.md) | Transferring ownership and checking sendability |
| [Formatted printing](language-guide/formatted-io.md) | Interpolation, width, precision, and byte strings |

## Library and native code

- [Streams](stdlib/std-io.md)
- [Process arguments and exit](stdlib/std-process.md)
- [C library calls](stdlib/stdc.md)
- [Vectors and sorting](stdlib/collections.md)
- [Text, files, and math](stdlib/text-fs-math.md)
- [C ABI and C++ linking](design/c-cpp-interop.md)

## Build tools

- [Imports, manifests, and separate compilation](compiler-and-toolchain/projects-and-modules.md)
- [Diagnostics](compiler-and-toolchain/diagnostics-and-errors.md)
- [Optimization and benchmarking](compiler-and-toolchain/performance-guide.md)

## Work on the compiler

- [Implementation status](../IMPLEMENTATION.md)
- [Project direction](vision-and-roadmap.md)
- [Compiler source map](compiler-and-toolchain/source-architecture.md)
- [Struct and interface tests](compiler-and-toolchain/struct-readiness.md)
- [OS-thread concurrency checks](design/concurrency-and-threads.md)
- [Test harness](../tests/README.md)
