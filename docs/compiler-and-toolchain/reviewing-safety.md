# Review safety and proof evidence

When reviewing a function that keeps a view of its input, start with the
caller that will read the view later. The lifetime question is whether
the input still exists at that read. A proof about what the function
returns will not answer that question by itself. Review the access modes,
the behavior contract, and the evidence produced for each.

## Trace ownership across a call

Follow `take` parameters through replacement, cleanup and transfer,
including on early exits. Check that callers read an `out` parameter
only after successful initialization. For `mut` parameters, follow fields,
indices and forwarded calls to find possible overlap.

For a returned view, follow `from(...)` to its backing storage. For a
retained view, read `holds(output <- source)` and look for growth,
replacement or a move before the output's last use. If the call comes
from a bounded generic, inspect the concrete method and its receiver,
associated types and effects.

Run `still --check-mir --emit-mir source.wky` to find the concrete calls
and storage projections. In a compiler change, pair a passing example
with a nearby case that must be rejected.
[Struct audit](struct-readiness.md) · [Test harness](../../tests/README.md)

## Read a contract diff before reading the proof

A stronger precondition can remove inputs existing callers use. A weaker
postcondition can remove a value or state guarantee. Check the edges of
numeric domains and both outcomes of a fallible call. For mutable state,
check how the clauses distinguish entry and exit values.

In [the increment example](verification.md#check-a-function-contract), the
guarded caller accepts `2147483647` and returns it as-is. Removing the
guard makes it possible to enter `inc` outside its domain. Excluding that
input from the caller's own API is a separate change to the public contract.

Use genesis for supported specification shape checks and anchors for
compatibility with the base or release spec. Read a `.wdelta` in the
same review as the change it describes. A body proof then checks whether
the implementation meets the resulting specification.
[Specification checks](verification.md#compare-public-specifications)

## Review effects and foreign code

Follow helpers and destructors when reading an effect budget. A
nonallocating function body can still drop an object whose cleanup
allocates. For rollback, inspect every fault exit and compare the
restored fields to the modeled entry state.

At a C boundary, check the signature, layout, alignment, pointer extent,
retention and deallocator. A callback context must stay alive until the
native code has stopped using it. For callers outside the verified
Whisky call graph, check how the wrapper enforces its preconditions.
[C and C++ interop](../design/c-cpp-interop.md)

## Match the evidence to the claim

| Claim | Evidence |
| --- | --- |
| Move, loan or initialization is valid | `--check-mir` and a targeted acceptance or rejection case |
| Body meets a contract | `--verify-contracts`, affected caller checks and, for strict proofs, the certificate checker and pin |
| Existing callers keep their guarantees | Old and new contract, anchor output and declared delta |
| Lock order or progress is valid | `--check-concurrency` and the modeled acquisition and release paths |
| Emitted machine code meets stack or instruction policy | The actual object and its gate output for the shipping optimization and target |
| Lean proof meets a locked challenge | Exact challenge and candidate, selected tier and per-tool results |

Record the compiler revision, flags and tool versions while reviewing.
If a construct was outside the proof fragment or a tool was unavailable,
report the actual scope of the check.
[Verification commands](verification.md) · [Concurrency checks](../design/concurrency-and-threads.md)
