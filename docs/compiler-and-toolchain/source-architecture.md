# Compiler source map

A parser diagnostic can be investigated in the source tree directly.
A move error from a generic function is often easier to follow from
its specialized MIR. The driver determines which representations a
command reaches. Ordinary builds go from source to MIR and then LLVM.
Formatting stops at the frontend, and a standalone object check starts
with an already emitted artifact.

| Stage | What to find |
| --- | --- |
| [Driver](../../src/driver/main) | Command dispatch, output selection, native linking and driver policy |
| [Source loading](../../src/driver/imports.c) | Relative imports, deduplication and embedded source modules |
| [Lexer](../../src/frontend/lexer.c) and [parser](../../src/frontend/parser) | Tokens, declarations, deferred body parsing, postfix syntax and inference |
| [MIR builder](../../src/mir/mir_build) | Concrete function bodies, projected storage, typed control flow and tensor operations |
| [MIR analyses](../../src/mir) | Structural checking, ownership, origins, interpretation and drop elaboration |
| [Source proofs](../../src/verify/contract_check) and [Vir](../../src/verify/vir) | Contracts, loop reasoning, independent obligation extraction and solver evidence |
| [LLVM lowering](../../src/backend/mir_to_llvm) and [C ABI](../../src/backend/mir_c_abi.c) | Native representation, operations, runtime linkage and calling convention |
| [Other verification](../../src/verify) | Contract comparison, Lean export, object gates and release evidence |
| [Runtime](../../src/runtime) and [library](../../lib) | Native support and Whisky APIs |

An ownership diagnostic may start in a source signature and become visible
only once a generic call has been specialized. Inspect the declaration and
the concrete call before editing the ownership or origin checks. A code
generation change involving ownership also needs the drop and cleanup paths.

The CMake and Make builds read [`src/sources.list`](../../src/sources.list).
Shared compiler declarations live in [`include/still`](../../include/still).
Stage-private interfaces live next to their implementations.
[Code conventions](../../CODE_STYLE.md) · [Tests](../../tests/README.md)
