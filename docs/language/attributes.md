# Attribute index

[Whisky manual](../README.md) / [The language](../README.md#the-language)

Write attributes before the declaration. `@noalloc @no_abort` and
`@noalloc, no_abort` ask for the same two checks. A parameter
annotation belongs on the parameter. On a [lambda](lambdas.md#a-contract-on-a-lambda)
write `@effects(...)`, `@noalloc`, `@no_abort` or `@total` after the
signature and before any `requires` or `ensures` clauses. For help choosing, start with
[Which safety rule do I need?](../verification/rules.md).

## Contracts

| Spelling | Meaning |
| --- | --- |
| `@boundary` | Protect a public interface. Includes checked safety, default totality and stricter fault, allocation and effect rules. |
| `@requires(p)`, `@ensures(q)` | Assumption at entry and obligation on return. Prefer the [clauses after the signature](../verification/intro.md). |
| `@contract_v2` | Use exit meanings of mutable names in attribute postconditions. [Migration](../verification/state.md) |
| `ensures_ok p`, `ensures_err q` (also `@ensures_ok(p)`, `@ensures_err(q)`) | [Restrict a claim to one outcome](../verification/state.md). |
| `@strong_fault_rollback` | Restore modeled caller state on fault. |
| `@inv(p)` | State a record invariant. |
| `@invariant(p)`, `@decreases(n)` | Loop fact and decreasing measure. Recursive functions can supply a tuple of measures. |
| `@no_abort` | Prove absence of modeled aborts, including checked arithmetic and bounds failures. |
| `@total`, `@partial` | Require termination or allow divergence under the selected proof policy. |
| `@verify_generic` | Ask for a symbolic proof of a [supported template](../generics/values.md). |
| `@proof_only` | Mark a module containing proof declarations. |
| `@lemma`, `@lemma_version("1.0.0")` | Identify a lemma and its version. `proof fn` supplies lemma status. |
| `@induction(a)` | Prove a [lemma by induction](../verification/induction.md) on an enum or nonnegative integer parameter of a `proof fn`. |
| `@induction(strong n)`, `@induction(a, b, ...)` | Use [strong or lexicographic induction](../verification/induction.md#when-one-predecessor-isnt-enough) on integers. |
| `@fuel(n)` | Bound unfolding in specifications. |
| `@proof_shard(lean)` | Include the function in a [Lean challenge](../verification/certificates.md). |
| `@deterministic`, `@nondeterministic` | Declare the intended result behavior for specification checks. |
| `@unique_mod(OkEq)` | Ask Genesis to compare outcomes modulo success equivalence. An observation expression can select what to compare. |

## Error conversion

[`@from`](propagation.md) on a single-field enum variant lets `try(expr)`
wrap an error of the field's type in that variant. A destination enum
can have only one such variant per source type.

## Effects, resources and review

| Spelling | Meaning |
| --- | --- |
| `@effects(sync, alloc)` | [Upper bound](effects.md) for a function, extern, interface method, [lambda bound](../generics/functions.md#limiting-the-supplied-function), [box](../generics/boxes.md) or [callback type](../generics/functions.md#a-callback-chosen-at-runtime). |
| `@effects(none)`, `@effects(pure)` | Empty effect budget, including no heap allocation. Ordinary `pure fn` permits private allocation. |
| `@noalloc`, `@fallible_alloc` | Forbid allocation or require handled allocation failure. |
| `@abort_on_oom` | Declare a fatal allocation policy. Strict certification rejects it. |
| `@nocapture`, `@borrow` | Limit pointer escape or mark a call-scoped borrowed parameter. |
| `@space(c1, c2, c0)` | Heap budget coefficients for logical input size, concurrency and constant bytes. The static check covers modeled allocation paths, including transitive constant allocations. |
| `@logical_size(f)` | Supply a logical size function for a space bound. |
| `@max_stack(n)`, `@max_depth(n)` | Stack byte and call-depth budgets. Inspect the emitted object as well. |
| `@unsafe` | Caller must uphold the raw access conditions. See [unsafe functions](../interop/unsafe.md). |
| `@secret` | Isolate a sensitive function for supported checks including instruction inspection. This alone cannot establish side-channel freedom. |
| `@draft`, `@experiment(expires = "YYYY-MM-DD")` | Development status and expiry checked under strict policy. |
| `@certified_binary`, `@asm_verified` | Legacy binary-assurance metadata. VCC has been retired. Neither establishes a proof of native code. [Trust boundary](../compiler/status.md) |

## Concurrency

[Concurrency checks](../concurrency/checks.md) describes the accepted
patterns. `@lock_level(n)` orders lock acquisitions. `@linearizable(State)`
identifies a model. `@progress(...)` declares a progress class,
`@sharded(k)` abbreviates the sharded form and `@shard_struct(S)` names
the storage. `@no_blocking` and `@no_syscall` constrain different effects.
`@bounded_steps(n)` requests a step bound.

## Representation and code generation

* [Methods](records.md) use `@construct` and `@destroy`. For native
  layout and calls use [`@c_layout`, `@c_union`, `@packed`, `@align(n)`
  and `@c_abi`](../interop/c.md). `@soa` marks a structure-of-arrays layout.
* [Function attributes](functions.md#attributes) include `@inline`,
  `@cold`, `@fp_contract`, `@fp_reassoc` and `@fp_finite`.
* [SIMD](../performance/simd.md) uses `@target("neon")` and other
  feature strings. [Tensor lifting](../ml/reference.md) uses `@kernel`.
* [Testing](../tools/testing.md) recognizes `@test` and `@ignore`.
