# Contracts and verification

An `i32` return type tells a caller what it can do with the result. It
does not tell the caller which integer comes back, or whether the
function will reach its return. A contract can express facts like these
and let Still check them in the body and at calls.

## Check a function contract

Consider incrementing a signed 32-bit integer. Every input but the largest
is in the domain of checked addition by one. The signature can make that
restriction available to both the body and the caller.

```wky
@boundary
pub fn i32 inc(i32 x)
    requires x < 2147483647
    ensures result == x + 1
{
    return x + 1;
}

@no_abort
pub fn i32 increment_or_keep(i32 x) {
    if (x == 2147483647) { return x; }
    return inc(x);
}
```

Inside `inc` the checker may assume `x < 2147483647`. That is enough
to prove the addition safe. On return it must prove the postcondition,
where `result` names the returned value. In `increment_or_keep`, the branch
establishes the smaller domain before reaching the call.

What happens without the branch? The body of `inc` still satisfies its
own contract, but the caller has promised `@no_abort` for every `i32`.
With `--verify-contracts --check`, the diagnostic at `return inc(x);`
includes this counterexample.

```text
replayed counterexample: increment_or_keep(2147483647) overflows
```

Moving the restriction to the caller's signature would give it a smaller
domain as well. If the caller should
accept every input, it needs to handle the edge as the branch above does.

`@boundary` selects stronger policies for a public function, including
trap freedom, termination by default, declared effects, fallible
allocation and rollback on fault. If invalid external input is an
ordinary outcome, represent it as a [typed error](../language-guide/typed-errors.md).

## State what changes on success or failure

For an in-place increment the result of interest is the value in the
caller's slot. The postcondition below relates the value on exit to the
entry value named by `old(count)`. A bare `ensures` clause uses the
mutable name for its exit value. In the older attribute form,
`@ensures(...)` uses `post(count)` for that value unless
`@contract_v2` enables the newer interpretation.

```wky
@no_abort
pub fn void advance(mut i32 count)
    requires count < 2147483647
    ensures count == old(count) + 1
{
    count += 1;
}
```

`still --migrate-contracts old.wky` prints the attribute form with
`@contract_v2` and the updated expressions.

Use `@ensures_ok` and `@ensures_err` for obligations that apply only to
one outcome. A success fact from a fallible call is available only on a
path where the success is established. Use `@strong_fault_rollback` if
the caller depends on modeled mutable state being restored on error.
An `errdefer` can undo a tentative write.

```wky
struct Counter { u32 value; }

@strong_fault_rollback
pub fn i32 update(mut Counter counter, bool commit) {
    u32 saved = counter.value;
    errdefer { counter.value = saved; }
    counter.value = 42;
    if (!commit) { return err(1); }
    return 0;
}
```

When `commit` is false, this function returns a nonzero integer fault.
The `errdefer` restores the old field on that exit. Without the restore,
the checker can reach an error return with a different value in the
caller's record.

## Express facts the body needs

- Use `@inv(...)` for a supported struct invariant that its operations
  preserve across construction, calls and exits. A refinement
  `type Price = u64 where it > 0;` carries a predicate on a scalar.
- On a modeled loop, use `@invariant(...)` to describe what holds before
  and after each iteration. For a termination obligation, supply a
  `@decreases(...)` measure when inference cannot establish progress.
  `--explain-facts` reports inference and its provenance.
- Use `forall(i in 0..N) condition` for a bounded range. For a read-only
  integer or boolean slice parameter, `forall(i in 0..a.len) a[i] == 0`
  states that every element is zero. To read `a[j]` with a signed index,
  establish `0 <= j && j < a.len` before the access.
- Use a `spec fn` for a reusable logical predicate. A `proof fn` can
  state a lemma with its own preconditions and postconditions. A
  `ghost lemma(args);` call establishes the lemma's facts for proof
  without emitting a runtime call. A `@proof_only` module keeps reusable
  proof declarations out of native output.

For a supported counted `while`, Still can propose bounds on the index
and a decreasing measure from the loop guard and update. It can also
propose `0 <= lo && lo <= hi && hi <= limit` and `hi - lo` for a
binary-search interval. The contract checker can retry an array fill or
copy with a quantified invariant over the prefix already written. For
a supported binary search on a slice, it can also propose that the
elements before `lo` and from `hi` onward already fall on the correct
sides of the key. State that the input is sorted in a precondition and
specify the partition you want at the returned index.

For example, the checker can use the pairwise precondition
`forall(i in 0..items.len) forall(j in i..items.len) items[i] <= items[j]`
to relate an element at the midpoint to an element anywhere in the
discarded half of the slice.

`--explain-facts` shows the proposed expressions. Verification checks
them at entry and on every back edge. An early `break` reaches the exit
with its own path condition, so an inferred bound alone cannot establish
that the loop reached its limit. VIR checks scalar candidates using its
own obligations and certificate path.

See the [predicate and lemma examples](../../scripts/test_phase2_foundations.py),
[range obligations](../../scripts/test_quantifiers_and_diag.py) and
[refinement and loop examples](../../scripts/test_phase3_dx.py).

## Set an effect budget

A small helper for a hot path may need to promise that it never touches
the heap. Taking the destination from the caller makes that possible here.
The `@noalloc` check also follows callees and cleanup, so adding a call to
an allocating helper can break the promise even if the body contains no
allocation expression.

```wky
@noalloc
fn void clear_pair(mut [2]i32 dest) {
    dest[0] = 0;
    dest[1] = 0;
}
```

Use `pure fn` to restrict visible effects, `@effects(...)` to declare
effects such as synchronization, and `@nocapture` to constrain the escape
of pointer arguments. Review foreign declarations and their implementations
together when relying on an external effect promise.
[Review effects and foreign code](reviewing-safety.md#review-effects-and-foreign-code)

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
| `--vir-check` | Exercise the separate [SSA proof path](d1-vir-experiment.md) on supported functions. |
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
when reviewing trap elision. Read [the coverage notes](coverage-matrix.md)
before relying on a particular opcode or assumption.

## Compare public specifications

Suppose the original increment API is in `increment-base.wky`. The new
version, `increment.wky`, restricts `inc` to `x < 2147483646` and changes
its caller's guard to `x >= 2147483646`. The body proof still succeeds.
The anchor check answers a different question: can a caller use the new
specification in every situation covered by the old one?

```sh
still --verify-contracts --check increment.wky
still --anchor-base increment-base.wky increment.wky
```

The anchor check exposes the dropped input `2147483646`. If that is the
intended change, describe it in an `increment.wdelta` file and pass it
with the anchor.

```text
function: inc;
drop_inputs: |x| x == 2147483646;
```

```sh
still --anchor-base increment-base.wky --delta-file increment.wdelta increment.wky
```

`--anchor-release` compares against a release as well. The delta
checker checks that the specified change agrees with the actual change in
both directions. Use `--spec-bind spec.wky` on implementation source
when the specification lives in a separate package.
[Spec and implementation manifests](projects-and-modules.md#project-manifests)

Genesis can check whether a supported specification admits a unique
result, accounts for its excluded inputs, and rejects degenerate
implementations. For the original increment contract, the complete
excluded domain is the single overflow input. Here is that projection in
the `.wgen` sidecar format.

```text
function: inc;
excluded_inputs: |x| x == 2147483647;
```

```sh
still --check-genesis --genesis-file increment.wgen increment-base.wky
```

Review the excluded inputs and result obligations against what the API is
supposed to do. A passing shape check still leaves the implementation
proof to do. [Genesis fixtures](../../scripts/test_phase2.py) · [Delta fixtures](../../scripts/test_anti_gaming.py)

## Build for release

Use `--release` when a project needs the combined strict certificate,
verify-all, object inspection, cache and policy settings. Supply
`--release-policy policy.toml` for project-specific limits such as stack,
effects and approved externs. Use `--emit-release-manifest release.json`
to record evidence tied to the emitted artifact's digest. Start with the
[release fixtures](../../scripts/test_phase5_release.py) for a policy and
examples that the gate rejects.

Release builds trust the compiler-generated printing and LibTorch
runtime calls. The manifest lists those dependencies, and effect limits
still apply to calls that reach them. Verification covers the Whisky
code under these runtime assumptions. LibTorch can still report runtime
errors for operations whose input constraints depend on runtime values.
Compiler-generated raw-pointer bridges, such as the loops for
`@kernel`, are still subject to strict release checks.

For a separate object review, use `--asm-gate` while emitting an object or
`--asm-gate-obj file.o` on an existing object. A compatible disassembler
is required. `--max-stack-bytes N` overrides the default 65536-byte budget.
`--check-ct` requests an instruction scan and `--check-dit` requests the
supported architecture-specific DIT or fence checks. These are checks on
specified instruction patterns and policies.

## Check existing artifacts

| Input | Command |
| --- | --- |
| Native object | `still --asm-gate-obj program.o` |
| Alethe proof | `still --check-alethe proof --alethe-problem problem.smt2 --require-carcara` |
| CPC proof | `still --check-cpc proof.cpc --cpc-problem problem.smt2 --cpc-sig Cpc.eo --require-ethos` |
| Elaborated Lean module | Put the module on `LEAN_PATH`, then use `lean --run scripts/wky_lean_env_audit.lean Module`. |

For a source-level comparison on supported integer functions, use
`--interp-func name --interp-args 1,2` to evaluate the MIR directly.

## Export and check Lean obligations

Run `still --emit-lean-challenge Challenge.lean spec.wky` to generate
digest-locked predicates for supported boundaries and functions marked
`@proof_shard(lean)`. Use `--only-lean-shards` to select just marked
functions. The proof author supplies a Lean candidate with the matching
`-- ChallengeSHA256: <digest>` comment at the top, before imports.

```sh
still --qed-leaf --qed-tier L1 \
  --qed-challenge Challenge.lean --qed-candidate Solution.lean \
  --qed-challenge-module Challenge --qed-candidate-module Solution \
  --require-external-checkers
```

L0 checks source, digest and supplied pin or axiom data. L1 adds Lean
elaboration and an environment audit, plus comparison with con-leche and
con-ron when configured. L2 also includes con-agua and
`lake check --paranoid` when available. `--require-external-checkers`
makes required tools and modules mandatory. Check the reported results
to see which checks ran. Use `--qed-search-path` for existing modules,
`--qed-pins` for a workspace pin manifest and `--qed-axioms` for the
axiom report. [Proof artifact fixtures](../../scripts/test_phase3.py)
