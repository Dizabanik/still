# What did Still check?

[Whisky manual](../README.md) / [Writing safe programs](../README.md#writing-safe-programs)

Start with `wky check increment.wky` on the
[guarded increment](intro.md#check-a-function-contract). Remove the
guard and run `wky verify increment.wky`. The argument still has
the right type. The proof fails because the caller can now pass a
value outside the callee's domain.

## Choose a proof mode

The checker turns modeled operations and paths into proof obligations.
It asks whether an execution can reach a point where an obligation is
false. A satisfiable query gives a counterexample to investigate.
An unsatisfiable query discharges the modeled obligation. Unsupported
operations, unknown answers and timeouts leave a proof unresolved.

| Command | What it asks Still to do |
| --- | --- |
| `wky check file.wky` | Check without linking. The default `--verify-all` requests trap freedom and termination across non-extern bodies. `@partial` relaxes termination. |
| `wky verify file.wky` | Run the same checks and show the inventory, [inferred contracts](inference.md) and cache statistics when enabled. |
| `wky check --contracts file.wky` | Use `--verify-contracts`. Check annotated functions and applicable caller obligations. An ordinary unannotated body may still trap. |
| `wky check --strict file.wky` | Combine `--verify-all` with `--strict-cert` and independently check the required solver evidence. |
| `wky check --vir file.wky` | Request the separate [SSA proof path](../compiler/vir.md) on supported functions. |
| `wky run --draft file.wky` | Keep runtime checks and MIR safety checks. Skip automatic body verification and the object check during development. |
| `wky release` | Build under the [release policy](release.md), with strict evidence and additional checks. |

`wky build`, `run` and `test` also request verification by default.
Use `wky check --dry-run file.wky` to see the selected options.
For individual compiler stages see the [Still tutorial](../tools/commands.md).
Plain `still --check` has a narrower proof scope than `wky check`.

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
wky verify increment.wky
wky verify --no-cache increment.wky
WKY_DUMP_VC_SMT=increment.smt2 wky check increment.wky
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
entry predicates can keep runtime checks in place. To compare two verified builds, save
the [order example](inference.md) as `fill.wky` and try

```sh
wky run fill.wky
wky run --reinstate-checks fill.wky
```

Both should print `true 2`. `--reinstate-checks` keeps verification
enabled and asks lowering to emit checks it could have omitted using
proof facts. This is useful for differential testing. LLVM may still
simplify the resulting code. [Compare the IR](../performance/measurement.md)
to see the effect on a particular build. Read [the coverage notes](../compiler-and-toolchain/coverage-matrix.md)
before relying on a particular opcode or assumption.

[Interpreting the inventory](review.md#read-the-inventory) · [Release policy](release.md) · [Proof files](certificates.md)
