# Implementation status

A native build resolves source types and generic instances, checks MIR
for ownership and origin rules, and inserts cleanup before LLVM
emission. Source proofs add stronger claims for modeled operations. A
program can pass the native build while using functions outside the
contract checker's proof fragment.

| Area | Current scope |
| --- | --- |
| [Language](docs/README.md#the-language) | Move-only values, borrow modes, retained and returned views, static interfaces, tagged values, typed errors, and fixed or target-width SIMD |
| [Source verification](docs/compiler-and-toolchain/verification.md) | Modeled calls and operations, contracts, effects, termination and rollback checks, with optional independent certificates |
| [Vir](docs/compiler-and-toolchain/d1-vir-experiment.md) | Separate SSA verification path for supported fragments, with a narrower formal model in Lean |
| [Platform boundaries](docs/design/c-cpp-interop.md) | Selected C ABI layouts and signatures, native callbacks and archive linking |
| [LibTorch](docs/language-guide/tensors.md) | Optional native tensor and model runtime with source-level checks for supported shapes |
| [Release evidence](docs/compiler-and-toolchain/reviewing-safety.md) | Contract comparison, verifier and effect inventories, object inspection, and artifact-bound release manifests |

The exact support for particular constructs depends on the operation you
request. A normal native build can compile code outside the contract
verifier's model. Passing a MIR check does not establish a postcondition.
Use the [test harness](tests/README.md) to find fixtures for an individual
feature, or the [retirement manifest](tests/retired-contracts.json) when
porting code from an older checkout.
