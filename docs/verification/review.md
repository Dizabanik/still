# Review safety and proof evidence

[Whisky manual](../README.md) / [Writing safe programs](../README.md#writing-safe-programs)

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
[Struct audit](../compiler/structs.md) · [Test harness](../../tests/README.md)

## Read a contract diff before reading the proof

A stronger precondition can remove inputs existing callers use. A weaker
postcondition can remove a value or state guarantee. Check the edges of
numeric domains and both outcomes of a fallible call. For mutable state,
check how the clauses distinguish entry and exit values.

In [the increment example](intro.md#check-a-function-contract), the
guarded caller accepts `2147483647` and returns it as-is. Removing the
guard makes it possible to enter `inc` outside its domain. Excluding that
input from the caller's own API is a separate change to the public contract.

Use genesis for supported specification shape checks and anchors for
compatibility with the base or release spec. Read a `.wdelta` in the
same review as the change it describes. A body proof then checks whether
the implementation meets the resulting specification.
[Specification checks](compatibility.md#compare-public-specifications)

## Review effects and foreign code

Follow helpers and destructors when reading an effect budget. A
nonallocating function body can still drop an object whose cleanup
allocates. Check [function arguments](../generics/functions.md) and
[extern declarations](../language/effects.md#when-still-cannot-see-the-body)
when following an effect trace. For rollback, inspect every fault exit
and compare the restored fields to the modeled entry state.

At a C boundary, check the signature, layout, alignment, pointer extent,
retention and deallocator. A callback context must stay alive until the
native code has stopped using it. For callers outside the verified
Whisky call graph, check how the wrapper enforces its preconditions.
[C and C++ interop](../interop/c.md)

## Read the inventory

Use the [guarded version of increment](intro.md#check-a-function-contract).

```sh
wky verify --contracts --diag-json increment.wky
```

Find the `verify_inventory` record. We selected `--contracts` to
see which promises the source itself requests. Both functions have `status` equal to `verified`. Look at `reason` and
the individual entries in `evidence` to see why they differ.

| Function | `no_abort` | `total` | `contracts` |
| --- | --- | --- | --- |
| `inc` | verified | verified | verified |
| `increment_or_keep` | verified | not_requested | not_applicable |

The caller has `reason` set to `verified_subset`. We asked for trap
freedom there. We didn't request termination or give it a postcondition.
The inventory also records `fallible_alloc`, `depth`, `concurrency`,
`vir_cpc` and `asm_gate`. Check the property you need. A `trusted_extern`
entry is an assumption about a foreign implementation.

For a generic function, check which concrete instances were examined
and look for `incomplete_generic_coverage`. Verifying one combination
of types and constants doesn't cover arbitrary future callers.

A successful command can still report a property as `unresolved`.
The [reserved vector example](../library/collections.md#do-we-still-need-the-check-before-a-pop)
shows why the distinction matters when you need a guarantee about
allocation failure.

## What did the callees prove?

Run `wky verify increment.wky` again without `--contracts`. This time
Still also checks termination for `increment_or_keep`. Look for
`root=` in the text output, or `root_status` in the JSON inventory
and release manifest.

| Status | How to read it |
| --- | --- |
| `proved` | The function has trap-freedom evidence and the traversal of its direct callees found no outstanding failures, gaps or assumptions. |
| `proved_under_assumptions` | The conclusion relies on a trusted dependency or assumption, such as a contracted external function. |
| `incomplete` | Evidence is missing or unresolved, or a conditional helper still needs guards. |
| `refuted` | A checked property failed in this function or a reachable direct callee. Inspect the diagnostic. |

A pure arithmetic helper might have `root=proved` while its caller
prints the answer and relies on a trusted runtime function. Still
follows direct calls through cycles, visiting an already seen body
only once. The result summarizes that traversal. Check the individual
properties too, especially termination, indirect calls and generic
coverage. See [inferred contracts](inference.md) for a caller-by-caller
explanation.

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
[Verification commands](../tools/commands.md#contracts-and-compatibility) · [Concurrency checks](../concurrency/checks.md)
