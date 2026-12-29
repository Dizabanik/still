# What did Still check?

[Whisky manual](../README.md) / [Writing safe programs](../README.md#writing-safe-programs)

Try `still --check-mir increment.wky` and then
`still --verify-contracts --check increment.wky` with the guard removed
from [the increment example](intro.md). A call can have the right types,
use its arguments correctly and still violate a precondition.

## Choose a proof mode

The checker turns modeled operations and paths into proof obligations.
It asks whether an execution can reach a point where an obligation is
false. A satisfiable query gives a counterexample to investigate.
An unsatisfiable query discharges the modeled obligation. Unsupported
operations, unknown answers and timeouts leave a proof unresolved.

| Mode | When to use it |
| --- | --- |
| `still --check file.wky` | Run MIR checks, applicable source contracts and regular lowering without linking. |
| `--verify-contracts` | Explicitly check annotated bodies, including with standalone MIR IR or object emission. |
| `--verify-all --verify-inventory` | Ask for proof across non-extern bodies, applying totality except where explicitly partial. Inspect verified, trusted and unverified entries, including generic-instance coverage. |
| `--strict-cert --verify-contracts` | Require the selected policy and independent CPC checking when a solver proof is needed. |
| `--vir-check` | Exercise the separate [SSA proof path](../compiler/vir.md) on supported functions. |
| `--draft` | Keep runtime checks and skip automatic body verification during development. MIR safety checks still run. |

The default solver is Z3. In strict mode, cvc5 produces CPC evidence for
nontrivial unsatisfiable queries, and Ethos checks that proof against the
problem and the pinned `Cpc.eo` signature. When required evidence is
missing, the build fails. Set `WKY_ETHOS_CPC_SIG` when the signature is
outside the normal lookup paths. Strict policy also checks unsafe calls,
foreign code, draft status, expiry and allocation-failure policy. Use
`--today YYYY-MM-DD` for a reproducible experiment-expiry check.
[Tool pins](../../scripts/verify_tools.lock)

### Inspect proof evidence

```sh
still --verify-contracts --check --vc-cache-stats increment.wky
still --verify-contracts --check --no-vc-cache increment.wky
WKY_DUMP_VC_SMT=increment.smt2 still --verify-contracts --check increment.wky
```

The default cache holds per-function entries in `.wky-cache/shards/`.
Use `--vc-cache-dir=<path>` to isolate them. Strict certificate checks
disable cache reuse and writes. The SMT dump also skips reuse and keeps
the latest emitted query at the selected path. Use a small fixture to
inspect a specific obligation.

### Follow facts into code generation

MIR records proved trap and call-precondition facts at individual sites.
Lowering may remove the corresponding check in a private proved body.
Exported, address-taken and unproved callers use an entry path that checks
runtime-evaluable preconditions and applicable invariants. Non-evaluable
entry predicates can keep runtime checks in place. Compare LLVM output
from `--verify-contracts --emit-mir-ir` with `--draft --emit-mir-ir`
when reviewing trap elision. Read [the coverage notes](../compiler-and-toolchain/coverage-matrix.md)
before relying on a particular opcode or assumption.

[Interpreting the inventory](review.md#read-the-inventory) · [Release policy](release.md) · [Proof files](certificates.md)
