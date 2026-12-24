# Compiler source map

The driver expands imports, parses the resulting source, builds MIR and
runs the checks and output stages requested by the command. Formatting
and symbol queries return from the frontend. Standalone artifact checks
return before loading Whisky source.
[Driver](../../src/driver/main.c)

| Area | Where to read |
| --- | --- |
| Source loading, paths and manifests | [`src/driver`](../../src/driver) |
| Tokens and source grammar | [Lexer](../../src/frontend/lexer.c), [parser](../../src/frontend/parser) |
| Interface conformance and method specialization | [`interfaces.c`](../../src/frontend/parser/interfaces.c), [`specialization.c`](../../src/frontend/parser/specialization.c) |
| MIR lowering and verification | [`src/mir`](../../src/mir) |
| LLVM code generation, C ABI and debug info | [`mir_to_llvm.c`](../../src/backend/mir_to_llvm.c), [`mir_c_abi.c`](../../src/backend/mir_c_abi.c), [`mir_debug.c`](../../src/backend/mir_debug.c) |
| Direct scalar native emitter | [`wky_vcc.c`](../../src/backend/wky_vcc.c) |
| Solver, specification and object checks | [`src/verify`](../../src/verify) |
| Runtime libraries | [`src/runtime`](../../src/runtime) |
| Shared interfaces and support | [`include/still`](../../include/still), [`src/support`](../../src/support) |

## From source to MIR

The lexer supplies tokens and source locations. `parser/program.c`
walks declarations and `parser/bodies.c` defers bodies until
signatures are available. For grammar work, start with `functions.c`
for declarations, `types.c` for type syntax, `postfix.c` for
calls and indexing, or `statements.c` for dispatch. `inference.c`
deduces expression types.

The frontend verifies conformance and specializes generic impls and
functions. `mir_build.c` registers their concrete method signatures
and lowers their bodies to typed basic blocks and projected storage
paths. `mir_verify.c` checks structural and effect rules and calls
the ownership and origin analyses. The interpreter, printer and
canonical hash are separate files in the MIR directory.

## From checked MIR to an output

`contract_check.c` builds solver obligations from the modeled bodies.
`lean_export.c` exports specification obligations for Lean.
`mir_drop.c` resolves scope cleanup before native lowering.
`mir_to_llvm.c` lowers and optimizes the regular native build.
`wky_vcc.c` emits a narrower scalar subset directly and can write
a Lean translation certificate. CMake embeds the I/O runtime from
`src/runtime/wky_runtime.c` for the default LLVM build.
[Verification commands](verification.md)

## Change a compiler stage

CMake and Make read [`src/sources.list`](../../src/sources.list).
Add compiler translation units there. Keep private interfaces with their
stage and shared ones in `include/still/`. Changes to lifecycle or
representations may need coordinated updates to verification, cleanup
and runtime code. [Test harness](../../tests/README.md)
