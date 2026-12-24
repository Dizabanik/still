# Whisky and still code conventions

## Names

Whisky is the language, `wky` is its machine-readable abbreviation, and
`.wky` is its source extension. `still` names the executable and compiler
distribution.

| Name | Use |
| --- | --- |
| `still_`, `Still` | Compiler lifecycle, diagnostics, reports, and emission |
| `STILL_` | Compiler configuration, diagnostic constants, and compiler header guards |
| `wky_`, `Wky` | Language semantics and runtime types |
| `WKY_` | Runtime controls and execution policies |
| `__wky_`, `wky.` | Generated symbols, LLVM names, and metadata |

Keep established subsystem prefixes such as `parser_` and `arena_`.
Preserve names owned by LLVM, libc and timbr. Use `snake_case` for C
functions, variables and files, `PascalCase` for types, and
`UPPER_SNAKE_CASE` for macros and constants.

`__wky_` names and `wky_main`, `wky_globals_init` and `wky_trap` are
reserved for generated code. Keep the emitted names aligned with runtime
definitions. Derive a literal's name length with `sizeof("literal") - 1`.

## Whisky examples

Use explicit `Type name` declarations and `let name = expression;`
when inference helps. In new general examples, prefer
`fn ReturnType name(Type parameter)`. MIR examples may use
`fn name(Type parameter) -> ReturnType`, matching its fixtures.

Use `//` comments and `@name` attributes. Use the public print and memory
operations instead of spelling private runtime symbols. Show ownership
transfers with `move` where a named value is consumed. In unsafe examples,
make the pointer's source, extent and cleanup visible.

## Compiler source

Use C11 and follow `.clang-format` and `.editorconfig`. Keep headers
self-contained. Put shared declarations in `include/still/` and private
interfaces beside their source. Add new compiler translation units to
`src/sources.list`. Generated runtime headers and build reports belong
in the build directory.

When changing a value's representation, check its type layout, moves,
replacement and drops together. Keep bounds and lifetime rules consistent
at type, lowering and runtime boundaries. Derive test outputs and
benchmark oracles independently of the compiler.
[Source map](docs/compiler-and-toolchain/source-architecture.md) ·
[Test harness](tests/README.md)
