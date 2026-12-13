# Compiler source architecture

The compiler is organized by stage and responsibility. Each `.c` file is a
separate translation unit. Compiler sources are listed explicitly in
[`src/sources.list`](../../src/sources.list), shared by CMake and Make.
The embedded runtimes have their own build rules and are not linked into the
compiler as ordinary source files.

```text
include/still/          Shared AST, lexer, parser, compiler, driver, and support interfaces
src/
  driver/              CLI, import expansion, source formatting, native linker invocation
  frontend/
    ast.c              AST cloning and type substitution
    lexer.c            Tokenization
    members.c          Shared visibility-aware embedding search
    types.c            Nominal and structural type equality
    parser/            Grammar, type deduction, and syntax desugaring
  backend/
    analysis/          Ownership, language semantics, safety, and effect verification
    concurrency/       Channels, coroutine frames, and select lowering
    lower/             Expressions, calls, statements, control flow, and value operations
    memory/            Managed operations and aggregate ownership layouts
    types/             Type registries, LLVM representations, and overload resolution
    constants.c        Constant expressions and global initializers
    context.c          Compiler and target initialization
    program.c          Whole-program declaration passes and embedded runtime linking
    emission.c         LLVM verification, optimization, and artifact output
    scope.c            Symbol environments and entry-block storage
    comptime.c         Compile-time interpretation
    generics.c         Function specialization
    intrinsics.c       Reduction and saturating operation lowering
    debug.c            Source debug metadata
    metadata.c         Optimization metadata
    report.c           Optimization reports
  runtime/             I/O and managed memory implementations embedded as LLVM bitcode
  support/             Arena allocation, diagnostics, and artifact hashing
```

## Parser responsibilities

`program.c` handles the top-level declaration walk. `bodies.c` records function
input during that pass, then parses bodies with all signatures available.
`declarations.c` checks generic templates even when unused. `storage.c` grows
parser registries without invalidating their arena-allocated entries.
Function and enum grammar
live in `functions.c` and `enums.c`. `types.c` parses types; `inference.c` deduces
expression types; `generics.c` handles generic struct and tuple specialization.
`members.c` owns member lookup and promotion.

Expression parsing is divided into precedence/unary operations (`expressions.c`),
primary expressions (`primary.c`), postfix calls/member/index operations
(`postfix.c`), and aggregate literals (`literals.c`). Operator-method desugaring
is in `operators.c`, and formatted printing is in `printing.c`.

`bindings.c` handles declarations, destructuring, and assignment syntax.
`statements.c` dispatches statement grammar and manages blocks. Branches, loops,
and switch parsing live in `control_flow.c`; tagged-union matching is in
`match.c`. `state.c` handles parser initialization and diagnostics.

The parser's private interface is `src/frontend/parser/internal.h`. Operations
used only within one file remain `static`. Token advancement, token predicates,
and local declaration lookup remain inline so the split does not add calls on
these hot paths. The shared `include/still/parser.h` exposes only the parser
state and the existing parser entry points.

## Dependency boundaries

The frontend and support layers do not depend on LLVM or backend internals.
The driver connects source loading, parsing, diagnostics, and backend emission.
The backend uses LLVM and the shared AST; its internal interfaces stay in
`src/backend/internal.h`. The `analysis/` directory includes checks over both
ASTs and generated LLVM instructions; it is part of the backend, rather than
an independent frontend pass.

`analysis/structures.c` validates collisions and finite aggregate layouts before
LLVM type bodies are created. `analysis/storage.c` computes conservative storage
effects for borrowed receiver pin elision; `analysis/safety.c` checks that
borrowed addresses do not escape. Parser and backend member lookup share the
breadth-first resolver in `frontend/members.c`.

Runtime sources depend on their own C interfaces and the system libraries.
They must not include compiler headers. Generated runtime bitcode headers belong
in the build directory and are consumed by `backend/program.c`.

Use `#include "still/..."` for shared compiler interfaces and paths such as
`#include "backend/internal.h"` for private cross-directory interfaces. A local
header can use its leaf name. Include headers, never implementation `.c` files.
These are internal compiler interfaces, not a supported embedding SDK.

## Extending the compiler

Add a source file to `src/sources.list` when it introduces a coherent
responsibility. Keep that list sorted, with one path per line. Both release and
debug builds use it. Name files for their responsibility inside their directory;
there is no need to repeat `parser_` or `codegen_` in every filename. Existing
function prefixes still distinguish subsystem and language interfaces.

Keep grammar changes near the relevant grammar module, with executable language
contracts in `tests/`. Representation changes often need coordinated updates
to type lowering, value operations, and runtime layout contracts. Do not move a
check into another stage merely to make a file shorter.

## Verifying a structural refactor

Run CTest and the benchmark correctness targets as described in
[`CONTRIBUTING.md`](../../CONTRIBUTING.md). For a refactor that should preserve
emission exactly, retain the original compiler and run:

```sh
python3 scripts/compare_compilers.py \
  --baseline /absolute/path/to/still-before \
  --candidate build-cmake/still \
  --json build-cmake/compiler-equivalence.json
```

This compares status, diagnostics, LLVM IR, bitcode, and object bytes over the
existing test corpus at each specified optimization level. It supplements the
independent runtime and IR assertions; identical output alone does not prove
the language implementation is correct. Compiler latency measurements should
use both binaries on the same machine, with the same toolchain and build flags,
in interleaved runs while the machine is otherwise idle:

```sh
python3 scripts/bench_compilers.py \
  --baseline /absolute/path/to/still-before \
  --candidate build-cmake/still \
  --samples 15 --warmups 3 --json build-cmake/compiler-latency.json
```

The paired benchmark validates independent execution checksums and requires
identical formatter output and emitted artifacts before timing check, format,
and build operations. It records every sample, median/MAD, process RSS, compiler
hash, source hash, and toolchain version. Small process timings remain noisy;
the runner reports them without imposing a speed threshold.
