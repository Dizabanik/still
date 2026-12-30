# Where should I look in Still?

[Whisky manual](../README.md) / [Inside Still](../README.md#inside-still)

`still --symbols` can see a function even when `still --check` rejects
its body. The first command stops after the frontend. The second runs
additional analysis and lowering. To reproduce an issue, start with the
smallest command that reaches the failing stage.

| Stage | What to find |
| --- | --- |
| [`wky`](../../wky) | Project discovery, profiles, incremental builds and invocation of Still |
| [Driver](../../src/driver/main) | Command dispatch, output selection, native linking and driver policy |
| [Source loading](../../src/driver/imports.c) | Relative imports, deduplication and embedded source modules |
| [Lexer](../../src/frontend/lexer.c) and [parser](../../src/frontend/parser) | Tokens, declarations, deferred body parsing, postfix syntax and inference |
| [MIR builder](../../src/mir/mir_build) | Concrete function bodies, projected storage, typed control flow and tensor operations |
| [Pipeline lowering](../../src/mir/mir_build/pipeline_lower.c) | Fused sequence traversals, accumulator invariants and vector reuse |
| [MIR analyses](../../src/mir) | Structural checking, ownership, origins, interpretation and drop elaboration |
| [Source proofs](../../src/verify/contract_check) and [Vir](../../src/verify/vir) | Contracts, loop reasoning, independent obligation extraction and solver evidence |
| [Helper inference](../../src/verify/contract_check/interproc_infer.c) | Candidate domains, checks at callers and transitive root status |
| [Induction](../../src/verify/contract_check/induction_verify.c) | Constructor cases, integer measures, strong and lexicographic induction, and strict proof replay |
| [Lean model](../../src/verify/lean_model_export.c) | Extracting functional definitions, reconstructing updated borrows and checking proof files |
| [Lean challenge](../../src/verify/lean_export.c) | Exporting fixed predicates for a separate proof candidate |
| [Tensor shapes](../../src/mir/mir_verify/tensor_verify.c) | Named axes, layer inputs and outputs, and shape propagation through submodules |
| [LLVM lowering](../../src/backend/mir_to_llvm) and [C ABI](../../src/backend/mir_c_abi.c) | Native representation, operations, runtime linkage and calling convention |
| [Other verification](../../src/verify) | Contract comparison, object gates and release evidence |
| [Runtime](../../src/runtime) and [library](../../lib) | Native support and Whisky APIs |

An ownership diagnostic may start in a source signature and become visible
only once a generic call has been specialized. Inspect the declaration and
the concrete call before editing the ownership or origin checks. A code
generation change involving ownership also needs the drop and cleanup paths.

The CMake and Make builds read [`src/sources.list`](../../src/sources.list).
Shared compiler declarations live in [`include/still`](../../include/still).
Stage-private interfaces live next to their implementations.
[Code conventions](../../CODE_STYLE.md) · [Tests](../../tests/README.md)

## Checking generated source

A nesting diagnostic is about parser depth. Expressions, statements
and types share a recursion guard at 128. Split a deeply nested
expression into local bindings, or name an intermediate type before
using it in a larger one.

A wide declaration is a different case. The contract parser accepts
`spec fn` calls with more than 16 arguments. The loop checker sizes
its list of candidate accumulators from the locals in the function.
Whether it can prove each bound still depends on the loop body.

## Following one call

The [driver](../../src/driver/main/driver_main.c) expands imports and
hands the source to [parse_program](../../src/frontend/parser/program.c).
Declaration collection precedes body materialization. Check inferred
types and specializations before debugging [expression lowering](../../src/mir/mir_build/lower_expr.c).

[Module verification](../../src/mir/mir_verify/borrow_and_module.c)
checks storage and operations. [Contract verification](../../src/verify/contract_check/module_verify.c)
records separate evidence for a trap-free instruction and for a call
whose preconditions hold. [Entry wrappers](../../src/backend/mir_to_llvm/entry_wrappers.c)
handle calls that don't have that proof. [MIR dumps](mir.md) and
[optimization reports](../performance/measurement.md) help distinguish
the stages.
