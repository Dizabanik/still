# Contracts and verification

Still checks ownership, view origins and structural rules as part of the
default MIR build. A source contract adds a property about a function's
behavior that a type alone cannot express. Use one when callers rely on an
input range, an exact result, a write to an output or the absence of a trap.

## Check a function contract

Save this as `increment.wky`.

```wky
@boundary
@requires(x < 2147483647)
@ensures(ret == x + 1)
pub fn inc(i32 x) -> i32 {
    return x + 1;
}

@no_abort
pub fn increment_or_keep(i32 x) -> i32 {
    if (x == 2147483647) { return x; }
    return inc(x);
}
```

```sh
still --verify-contracts --check increment.wky
```

`inc` assumes its `@requires` condition on entry. The upper bound
excludes the value for which signed addition would overflow. The
`@ensures` condition states the result, named `ret`. `@boundary` gives
the function an assurance policy that includes no traps, totality by
default, declared effects, fallible allocation and rollback on fault.
The policy is enforced across multiple checks. `@no_abort` on the caller
asks the checker to verify the modeled operations in that function as
well. Its branch establishes `inc`'s precondition at the call.

Delete the caller's `if` line and rerun with `--diag-json`. The rejected
call reports `#x7fffffff`, or `2147483647`. Restore the guard to accept that
input while keeping the callee's domain. In a caller outside the verified
call graph, check inputs explicitly before calling a function whose
contract assumes a restricted domain. Use a typed error when invalid
input is an expected outcome.

## State what changes on success or failure

Use `@ensures` to describe the normal result and the modeled output
state. Use `old(name)` for the entry value and `post(name)` for the exit
value of a `mut` or `out` parameter. For example, callers of this function
can depend on the exact update to `count`.

```wky
@no_abort
@requires(count < 2147483647)
@ensures(post(count) == old(count) + 1)
pub fn void advance(mut i32 count) {
    count += 1;
}
```

`@strong_fault_rollback` checks that modeled mutable state is restored on
fault exits. Use `errdefer` to restore state saved before the update.
This example uses the nonzero `i32` fault-return form.

```wky
struct Counter { u32 value; }

@strong_fault_rollback
pub fn update(mut Counter counter, bool commit) -> i32 {
    u32 saved = counter.value;
    errdefer { counter.value = saved; }
    counter.value = 42;
    if (!commit) { return Err(1); }
    return 0;
}
```

Save the example as `update.wky` and run
`still --verify-contracts --check update.wky`. Remove the `errdefer` to
see which field the fault path leaves changed. For everyday fallible
APIs, use `result<T, E>` and match both outcomes.
[Typed errors](../language-guide/typed-errors.md)

| Need | Declaration or technique |
| --- | --- |
| Accept only inputs with a meaningful domain restriction | Use `@requires(...)` and establish the condition at each checked call. Guard or validate external inputs. |
| Promise a value or a state change on success | Use `@ensures(...)` with `ret` or `post(...)` for modeled outputs. |
| Rule out a checked overflow, out-of-bounds access or invalid conversion | Use `@no_abort` and make the relevant bounds evident from the preconditions or code. |
| Limit visible effects, allocation or retention | Use `pure fn`, `@effects(...)`, `@noalloc` or `@nocapture` as appropriate. Follow the guarantees through callees and cleanup. |
| Return or retain a borrow | Use `from(...)` or `holds(...)`. MIR checks the origin and lifetime as part of its regular verification. |

[Ownership in MIR](mir.md#choose-parameter-access) · [Review checklist](reviewing-safety.md)

## Set an effect budget

Use `@noalloc` when an API must run without heap allocation. It checks
the body and the allocation effects of callees, including cleanup. Use
caller-supplied storage when an operation needs temporary space.

```wky
@noalloc
fn void clear_pair(mut [2]i32 dest) {
    dest[0] = 0;
    dest[1] = 0;
}

fn i32 main() {
    [2]i32 values = {20, 22};
    clear_pair(mut values);
    return values[0] + values[1];
}
```

Save the example as `clear.wky` and run `still --check clear.wky`. To
see the effect diagnostic, insert `owner<i32> scratch = own(1);` inside
`clear_pair`. A call to an allocating helper can fail the check too.

Use `pure fn` to restrict visible effects, or `@effects(...)` on a
boundary that needs declared effects such as synchronization. Use
`@nocapture` when a function promises to preserve the caller's control
over the lifetime of pointer arguments. Review returns, stores and
calls that could let those pointers escape. Foreign callees need
evidence for the same promise.
[Review effects and foreign code](reviewing-safety.md#review-effects-and-foreign-code)

## Follow the proof

The checker follows modeled paths through MIR and builds verification
conditions for the return, checked operations and calls it encounters.
It asks whether a path is reachable while one of its obligations is
false. A satisfiable query gives an input to investigate. An
unsatisfiable query discharges the modeled obligation. The contract
checker reports unsupported cases, such as a loop that would require
an inductive invariant.

The usual solver is Z3. In strict mode, Still asks cvc5 to produce a
CPC proof for a nontrivial unsatisfiable query, then asks Ethos to check
the proof against the submitted problem using the pinned `Cpc.eo` signature.
A missing tool, an invalid signature or a failed proof check causes
rejection when that proof is required. Strict mode also checks
restrictions on `unsafe`, unverified foreign calls, `@draft` and
`@abort_on_oom` through the call graph. `--today YYYY-MM-DD` fixes the
date used for `@experiment` expiry checks.
[Tool versions and signature path](../../scripts/verify_tools.lock)

Put Z3 on `PATH` for the ordinary solver workflow. For the strict example
below, put the pinned `cvc5` and `ethos` binaries on `PATH` and supply
`WKY_ETHOS_CPC_SIG` if Still cannot locate the pinned `Cpc.eo` tree.
These source checks can run without Lean.

```sh
still --verify-contracts --strict-cert --no-vc-cache increment.wky
```

Normal builds and `--check` automatically run contract checks when the
source has relevant annotations. `--verify-contracts` includes functions
with `@requires`, `@ensures` or `@no_abort`, plus boundaries and
rollback-marked functions. In a strict analysis-only invocation,
`--strict-cert` by itself checks boundary and rollback-marked contracts.
Combine both flags to include other annotated functions. An explicit
MIR artifact command such as `--emit-mir-ir` needs `--verify-contracts`
if you also want to prove those contracts.

The checker can mark particular operations as proved trap-free
(`MIR_INSN_PROVED_TRAP_FREE`) and call sites as having proved callee
preconditions (`MIR_INSN_PROVED_REQUIRES`). LLVM lowering can use those
facts to omit the associated runtime checks inside the private
`__wky_proven_<name>` body. Exported, address-taken, and unproved callers
enter the public `<name>` wrapper, which checks runtime-evaluable
`@requires(...)` and non-`out` struct `@inv(...)` constraints (trapping
deterministically with `SIGABRT` on violation) before tail-calling
`__wky_proven_<name>`. Functions whose preconditions or parameter
invariants are not runtime-evaluable keep all runtime traps intact if
exported or address-taken. `--draft` keeps all runtime checks during
development and skips automatic body contract checking. The MIR safety
verifier still runs. Strict mode rejects `--draft`.

## Assumption source audit

Every assumption emitted into the contract verifier's SMT-LIB2 `QF_UFBV`
queries comes from one of the sources below:

| Assumption source | Where enforced | Notes |
| --- | --- | --- |
| Entry `@requires(...)` | Checked at every verified caller and at the runtime `<name>` entry wrapper | External C callers and indirect callbacks cannot bypass runtime-evaluable preconditions; non-runtime-evaluable preconditions disable trap elision on exported/address-taken functions. |
| Callee `@ensures(...)` (including `post(...)`) | Verified when checking the callee body; suppressed if recursion termination fails | Never assumed across an unproved recursive edge, preventing circular self-proofs. |
| Struct `@inv(...)` | Checked at `MIR_OP_FINISH_STRUCT`, `MIR_OP_GLOBAL_STORE`, `MIR_OP_CALL`, loop entry/back-edge, and return/fault exits | Non-opaque `@c_layout`/`@c_union` structs with `@inv` are rejected; opaque `@c_layout` handles keep `@inv` as an abstract boundary contract. |
| Branch conditions and loop bounds | Path-condition definitions derived from `MIR_TERM_COND_BR` and canonical counted `for` loops | Inductive loops require explicit `@invariant(...)` (and `@decreases(...)` under `@total`); unannotated loops fail closed inside verified functions. |
| Unsigned remainder bound (`bvurem`) | Emitted as `(assert (=> (distinct b 0) (bvult (bvurem a b) b)))` | Standard Euclidean remainder tautology (`BitVec.umod_lt` in Lean stdlib), avoiding 32/64-bit divider bit-blasting timeouts (e.g. `gcd`). |
| `MIR_OP_ASSUME` | Internal MIR marker only | Not exposed as a user source construct. |
| `extern`, `unsafe`, `@asm_verified`, `@draft` | Rejected under `@no_abort` / `@total` / `--strict-cert` unless audited | See the [MIR opcode coverage matrix](coverage-matrix.md) for all 56 opcodes. |

### Inspect or repeat a solver check

```sh
still --verify-contracts --vc-cache-stats increment.wky
still --verify-contracts --no-vc-cache increment.wky
WKY_DUMP_VC_SMT=increment.smt2 still --verify-contracts increment.wky
```

The default cache is `.wky-cache/shards/`. Choose a directory with
`--vc-cache-dir <dir>`. Stats show hits, misses, checked functions and
proved instructions. When dumping SMT, Still skips cache reuse and
writes the most recent emitted query to the specified file. Use a
small source fixture for the obligation you want to inspect. A file
with multiple contracted functions can produce multiple queries to
that same path.

## Check a change to a public specification

Genesis examines the specification's shape. For the increment example,
put the excluded input in `increment.wgen`.

```text
function: inc;
excluded_inputs: |x| x == 2147483647;
```

```sh
still --check-genesis --genesis-file increment.wgen increment.wky
```

Check the spec card's excluded inputs, uniqueness and stub-refutation
witnesses against the API's purpose. A valid specification still needs a
body proof or another implementation check. Changes to a public contract
also need a comparison with the previous contract.

Copy `increment.wky` to `increment-base.wky`. In `increment.wky`, tighten
`inc`'s precondition to `x < 2147483646` and update the caller's guard
to `x >= 2147483646`. The body check can pass with the new guard, while
the anchor check reports `2147483646` as a dropped input.

```sh
still --verify-contracts --check increment.wky
still --anchor-base increment-base.wky increment.wky
```

If the domain change is intentional, record it in `increment.wdelta`.

```text
function: inc;
drop_inputs: |x| x == 2147483646;
```

```sh
still --anchor-base increment-base.wky --delta-file increment.wdelta increment.wky
```

Review the delta against what existing callers need. A passing check
confirms the declared change matches the change in the contract.

| Task | Driver options |
| --- | --- |
| Validate a manifest and report its digest | `--validate-package <wky.toml>` |
| Compare an updated boundary against earlier revisions | `--anchor-base <base.wky>` and/or `--anchor-release <release.wky>` |
| Declare an intentional change in accepted inputs or results | `--delta-file <file.wdelta>` with an anchor check. The checker verifies the declared difference in both directions. |
| Check implementation boundaries against a specification | `--spec-bind <spec.wky>` on the implementation source |
| Generate artifacts from a boundary | `--emit-lean-challenge <file>` for Lean obligations, `--only-lean-shards` to select `@proof_shard(lean)` functions, or `--emit-c-shells <file>` for C entry-point wrappers |

Use [manifests](projects-and-modules.md#project-manifests) to separate
specification and implementation entry files. For sidecar syntax and
sample failure cases, see [contract delta fixtures](../../scripts/test_anti_gaming.py)
and [genesis fixtures](../../scripts/test_phase2.py).

## Generate Lean files from source

| What you need | Source command | What it produces |
| --- | --- | --- |
| A specification to prove | `still --emit-lean-challenge Challenge.lean spec.wky` | Digest-locked Lean predicates for supported preconditions, postconditions and specification obligations. By default it selects boundaries and functions marked `@proof_shard(lean)`. Add `--only-lean-shards` to select just the marked functions. |
| A certificate for emitted machine code | `still --vcc-obj unit.o --vcc-emit-lean Cert.lean unit.wky` | A native object and a Lean translation certificate for supported functions. `--vcc-emit-lean` requests the certificate alongside the object. |

To prove a challenge, provide a separate Lean implementation and proof,
then run the release check below on the two files. For an emitted
translation certificate, check both the Lean proof and its binding to
the emitted object. [ISA models](../../lean/WkyVcc) · [Artifact checks](#check-existing-artifacts)

## Inspect native output

- `--asm-gate` with `-c --emit-obj <object>` inspects the emitted
  object. Use `-O3` for the post-optimization workflow. The gate also
  works with `--vcc-obj`. `--max-stack-bytes N` overrides the default
  65536-byte stack budget. `--check-ct` requests an instruction scan across
  checked symbols. `--check-dit` also requests the architecture's DIT or
  fence checks. The gate relies on a compatible disassembler.
- `--interp-func <name> --interp-args <csv>` evaluates an integer call with
  the MIR interpreter. It is useful for comparing supported integer code
  against native output.
- `--vcc-obj <object>` emits supported scalar MIR directly, without using
  the LLVM backend for that object. `--vcc-arch` selects `arm64` or
  `x86_64`. `--vcc-format` selects `elf` or ARM64-only `macho`.
  `--vcc-only-certified` limits emission to marked functions.

## Check existing artifacts

These commands consume existing proof files, Lean modules or native objects directly.

| Command | What it checks |
| --- | --- |
| `still --qed-leaf ...` | An existing Lean challenge and candidate, with checks determined by the selected tier and available tools. |
| `still --vcc-verify-obj unit.o --vcc-verify-cert Cert.lean` | The object text digest and per-symbol bytes against the certificate file. This command reads the Lean file as data. |
| `lean -DwarningAsError=true Cert.lean` | The certificate's Lean declarations and proofs. Put the compiled ISA model modules on `LEAN_PATH`, following the [VCC fixture setup](../../scripts/test_phase5_vcc.py). |
| `still --asm-gate-obj <object>` | Machine-code constraints using an existing object, without source annotations. |
| `still --check-alethe <proof>` | An Alethe proof. Use `--alethe-problem <smt2>` and `--require-carcara` for a mandatory external Carcara check. |
| `still --check-cpc <proof>` | A CPC proof. Use `--cpc-problem <smt2>`, `--cpc-sig <file>` and `--require-ethos` for the external Ethos check. |

For a VCC certificate, run both the object binding check and Lean. The
binding check connects the certificate to the object you have. Lean
checks the proof over the certificate's modeled instructions.
To audit an already compiled `Cert.olean` module, put its directory and
the compiled model modules on `LEAN_PATH`, then run
`lean --run scripts/wky_lean_env_audit.lean Cert` from the checkout.

## Run a Lean release check

Run `--qed-leaf` after you have a generated `Challenge.lean` and a
candidate such as `Solution.lean`. Put the matching
`-- ChallengeSHA256: <digest>` comment at the top of the candidate, before
its imports. From the repository root, an L1 comparison looks like this.

```sh
still --qed-leaf --qed-tier L1 \
  --qed-challenge Challenge.lean --qed-candidate Solution.lean \
  --qed-challenge-module Challenge --qed-candidate-module Solution \
  --require-external-checkers
```

| Tier | Checks on the supplied artifacts |
| --- | --- |
| `L0` | Checks the challenge digest, candidate source restrictions and supplied pins or axiom reports. |
| `L1` (default) | Adds Lean elaboration and an environment audit for a `.lean` candidate, plus comparison with con-leche and con-ron when configured. With Lean available, supplied `.lean` files are compiled fresh in a temporary directory. |
| `L2` | Adds con-agua and `lake check --paranoid` when available. |

For an existing elaborated module, supply its name and directory with
`--qed-candidate-module` and `--qed-search-path`. When the candidate is
a `.lean` file, L1 and L2 take the fresh-compilation path. Use
`--require-external-checkers` to fail when a required tool or module is
missing. Check the reported statuses to see which tools ran.
[Lean release check fixtures](../../scripts/test_phase3.py)

| Option | Input |
| --- | --- |
| `--qed-challenge <file>`, `--qed-candidate <file>` | Locked challenge and candidate proof |
| `--qed-challenge-module <name>`, `--qed-candidate-module <name>` | Elaborated modules for comparison and environment audit |
| `--qed-search-path <dirs>` | Colon-separated Lean module search path |
| `--qed-env-audit <file>` | Lean environment audit script |
| `--qed-pins <file>`, `--qed-cpc-sig <file>` | Workspace pin manifest and CPC signature |
| `--qed-axioms <file>` | Axiom report used for the allowlist check |
