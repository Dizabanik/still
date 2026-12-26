# Code conventions

Use Whisky for the language, `wky` for its machine-readable abbreviation,
and `.wky` for source files. `still` is the compiler executable.

| Prefix | Use |
| --- | --- |
| `still_`, `Still` | Compiler lifecycle, diagnostics, reports and emission |
| `STILL_` | Compiler configuration, diagnostic constants and header guards |
| `wky_`, `Wky` | Language and runtime types or operations |
| `WKY_` | Runtime controls and execution policies |
| `__wky_`, `wky.` | Generated symbols, LLVM names and metadata |

Keep established subsystem prefixes such as `parser_` and `arena_` and
the names supplied by LLVM, libc and timbr. Use `snake_case` for C
functions, variables and files, `PascalCase` for types, and
`UPPER_SNAKE_CASE` for macros and constants.

`__wky_` names, `wky_main`, `wky_globals_init` and `wky_trap` are
reserved for generated code. Keep emitted names consistent with their runtime
definitions. Derive a literal's length with `sizeof("literal") - 1`.

## Whisky examples

Write `Type name` when the type is part of the example and
`auto name = expression;` when the initializer is sufficient.
Documentation signatures use `fn ReturnType name(Type parameter)`. The
arrow form is also accepted.
Use `//` for comments and write attributes before the declaration.

Show ownership transfers with `move` or `take` for named values. In an
unsafe example, show where the pointer comes from, its extent, and who
cleans it up. Use public printing and memory operations.

## Compiler source

Use C11 for the C compiler code and follow `.clang-format` and
`.editorconfig`. Keep headers self-contained. Shared declarations belong
in `include/still/` and private interfaces beside their implementation.
Register new translation units in `src/sources.list`. Put generated
runtime headers and build reports in the build directory.

When changing a value's representation, check its layout, moves,
replacement and drops together. Derive test outputs and benchmark oracles
independently of the compiler.
[Compiler source map](docs/compiler-and-toolchain/source-architecture.md)
