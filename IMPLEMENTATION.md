# Implementation status

Still lowers Whisky source through MIR by default. The frontend resolves
types, static interface conformances and concrete generic instances
before MIR lowering. The MIR verifier checks ownership, initialization,
view origins and function safety rules before native emission.

| Operation | Entry point | Scope |
| --- | --- | --- |
| Regular build or check | `still file.wky`, `--check`, `-c` | Verified MIR, applicable source contracts and LLVM lowering. |
| Inspect or verify MIR | `--emit-mir`, `--check-mir` | Print the intermediate representation or check its ownership, origins and structural rules. |
| Prove source contracts | `--verify-contracts`, `--strict-cert` | Solver obligations over modeled functions, with CPC proof checking in strict mode. |
| Direct native emission | `--vcc-obj` | ARM64 or x86-64 objects for supported scalar code, with optional Lean translation certificates. |

## Storage and calls

Moves, mutable borrows, returned and retained views, and cleanup paths
are explicit in MIR. Drop elaboration inserts scope cleanup before
LLVM code generation. Generic bounds and associated types resolve to
concrete calls, including conditional impls. Use `vec(T)` for growable
owning storage and slices or reference views for borrowing. C interop
supports selected layouts, signatures and callbacks. Ordinary Whisky
layouts are compiler internals.
[Language guide](docs/README.md) · [Native interop](docs/design/c-cpp-interop.md)

## Verification

A solver proof, a MIR check, a machine-code scan and a Lean checker
answer different questions. Source verification can produce proof
facts used during lowering or export Lean obligations for a separate
proof. Existing Lean and object artifacts have standalone checks.
[Verification workflow](docs/compiler-and-toolchain/verification.md) ·
[Review guide](docs/compiler-and-toolchain/reviewing-safety.md)

Tool availability affects which external checks can run. The tool
manifest records the pins. [Verification tool manifest](scripts/verify_tools.lock)

## Coverage

Use the struct checklist and executable fixtures to check particular
language behavior. The retirement manifest records legacy features such
as descriptor views, boxed interfaces and cooperative channels. Future
contracts describe proposed acceptance scenarios.
[Struct checklist](tests/struct-readiness.json) ·
[Test harness](tests/README.md) ·
[Retired contracts](tests/retired-contracts.json) ·
[Future language contracts](tests/future-contracts.json)
