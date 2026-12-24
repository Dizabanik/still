# Review safety and proof evidence

Start with the call boundary. For each input, identify who owns the
storage, how long the callee may borrow it and what the caller must
establish before the call. Write down what success returns and what a
caller can observe after a fault. Review those promises before reading
solver output.

## Trace ownership across a call

1. Read each parameter's access mode. Follow a `take` into the new
   owner and through success, error and early return. Find where the
   payload is released or handed off. Check replacement and destructor
   paths, especially for values stored in containers.
2. Follow every view to the storage it borrows. For a returned view,
   inspect `from(...)`. For a view placed into a mutable output, inspect
   `holds(output <- source)` and the caller's last use of that output.
   Check writes, moves and container growth while the borrow is live.
3. For an `out` slot, check all normal returns and confirm callers use
   the value only on success. For `mut` arguments, look for overlap
   through fields, indices or forwarded calls. For a mutable reborrow,
   check the scope in which the original access is suspended.
4. For a bounded generic call, inspect the concrete conformance that gets
   selected. Check the associated type, method signature, access modes
   and effects. If two specializations are applicable, their bounds
   must give Still an unambiguous choice.

Run `still --check source.wky` for the default build checks. If a
diagnostic crosses a call or a generic specialization, inspect
`still --check-mir --emit-mir source.wky` to identify the concrete callee,
borrowed projection and relevant scope exits. Add a compile-rejection fixture
that isolates the illegal access and asserts its diagnostic. Add a
separate passing fixture that exercises the supported lifetime or
cleanup sequence. [Struct audit](struct-readiness.md) · [Test harness](../../tests/README.md)

## Read a contract diff before reading the proof

Ask what a real caller can do with the contract. A stricter
`@requires` can remove inputs callers already use. A looser
`@ensures` can take away a guarantee they rely on. For a numeric
contract, review signedness, bit widths, overflow edges and the
smallest and largest admitted inputs. For mutation, check which
fields are observable afterward and which entry values must survive
on a fault. In `@ensures`, review `old(...)` and `post(...)` for
the modeled mutable state the caller cares about.

For the increment example, `inc` excludes `2147483647`. Review
the call at that edge. The guarded caller can accept it and return
it unchanged. If the guard disappears, the counterexample names the
input that reaches `inc` outside its domain. If a proposed fix
instead excludes that value from the caller's own API, treat the fix
as a public contract change. [Worked contract example](verification.md#check-a-function-contract)

Use `--check-genesis` to check modeled specification properties such as
the input domain, result uniqueness and rejection of degenerate stubs.
Review its spec card against the intended API. Compare changed boundaries
against the committed base or release with the anchor flags. Read any
`.wdelta` sidecar as part of the diff. It states the intended domain or
result change, which the checker compares in both directions. Body
verification answers a separate question, whether the implementation
satisfies the current contract.
[Specification checks and anchors](verification.md#check-a-change-to-a-public-specification)

## Review effects and foreign code

Follow calls and destructors when reviewing `pure`, `@effects(...)`,
`@noalloc` or `@nocapture`. A helper or a drop can introduce an
effect that is absent from the outer function's body. For an
`@strong_fault_rollback` change, trace every fault exit and compare the
modeled mutable state with its entry state. Read the actual restore in
`errdefer` and check which fields it covers.

At an `unsafe` or C boundary, check the native signature, layout,
pointer extent, alignment, retention and deallocator. Make the
safe wrapper establish those conditions before the call. For a
callback context, find the point at which the native code stops
using it before approving its cleanup. Callers outside the checked
Whisky call graph need their own precondition enforcement.
[Native boundaries](../design/c-cpp-interop.md)

## Review concurrency and timing claims

For a send, trace the ownership transfer and look for views or
non-sendable shared values inside the payload. For annotated locks
and progress properties, run `--check-concurrency` and check that
the code fits the verifier's supported patterns. Read the lock
ordering across calls and exits.
[Concurrency checks](../design/concurrency-and-threads.md)

For `@secret` code, review the artifact on the target architecture
with the intended optimization flags. Record the machine-code scan
and which symbols it checked. The result covers the checks performed
on that object.
[Machine-code checks](verification.md#inspect-native-output)

## Match the evidence to the claim

| Claim in a review | Evidence to ask for |
| --- | --- |
| Ownership, borrow lifetime or initialization is valid | Default check or `--check-mir`, with an acceptance and rejection fixture for the affected path. |
| A function meets its preconditions, postconditions or no-trap claim | `--verify-contracts` for the annotated function and checked callers. For a strict release check, record the CPC checker and signature used. |
| A public guarantee has stayed compatible | The old and new specs, anchor check results and any declared delta. |
| Emitted native code meets instruction or stack constraints | The object and the machine-code gate run on that object with the intended optimization and target. |
| A Lean solution satisfies a locked challenge | The exact challenge and solution, QED_LEAF tier and per-tool statuses. |
| A Lean VCC certificate applies to the shipped object | Both the object-to-certificate binding check and Lean checking the certificate with the matching ISA models. |

For a verification change, record the command, compiler revision,
tool versions and artifact paths in the review. Include build flags
that affect checks, such as a bounds-check policy or `--draft`. Read
the failing predicate and counterexample before changing a contract. If a solver
or external checker was skipped or a construct was outside the proof
fragment, report the actual coverage.
[Source and artifact commands](verification.md)
