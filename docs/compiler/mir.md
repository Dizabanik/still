# Reading MIR

[Whisky manual](../README.md) / [Inside Still](../README.md#inside-still)

When a move is rejected inside a generic method, which method did we
actually call? By the time Still builds its middle representation (MIR),
the call has concrete argument types. Here is the dump command
for the [first example](../../examples/hello.wky).

```sh
still --check-mir --emit-mir examples/hello.wky
```

Look for the local holding the array, the operation creating the view
and the two indexed reads. In a larger example, follow the path from
a root local through its field and index projections. Two accesses
through different expressions can refer to overlapping storage.

## Following a borrow

The [ownership pass](../../src/mir/mir_ownership.c) tracks whole and
partial moves. At a join it has to account for every incoming path.
The [origin analysis](../../src/mir/mir_origins) also computes liveness.
A binding can borrow storage directly or contain elements that do.
That's why returning the vector from a lexer doesn't make the input
file safe to discard. A `holds` clause propagates the dependency to
the caller, including through a reborrow.

For the user-facing rules see [parameter modes](../ownership/reference.md)
and [returned and retained views](../ownership/views.md).

## Following an error or function argument

In a [propagating call](../language/propagation.md), look for the
branch on the result tag, then follow the active payload. A conversion
through `@from` constructs the outer variant on the error path. For
an owned payload, lowering can emit `__wky_forget` to prevent the old
container from dropping the payload a second time. This is an internal
cleanup operation. Use `move` and `take` in source.

A [`Fn` parameter](../generics/functions.md) disappears from the
runtime signature of the specialization. Look for a call to the
concrete function in its body. A `callback` parameter survives as a
function pointer and carries an optional effect bound.

## Following a lambda

Try `--check-mir --emit-mir` on the [price test](../language/lambdas.md).
Look for a generated struct such as `$$lambda_1` and its call target
`$$lambda_1__call`. The fields hold the captures. A [generic lambda
bound](../generics/functions.md#passing-a-lambda) keeps this target
known while passing along the captured state.

Now try the [vector of price rules](../generics/boxes.md).
`box_lambda_new` constructs a value with a call pointer, a drop
pointer and an environment pointer. A nonempty environment contributes
to the allocation and space checks. `box_lambda_call` invokes the
function indirectly. This is where the checker loses the concrete
target, even if LLVM later recovers it. The [coverage table](../compiler-and-toolchain/coverage-matrix.md)
describes which state the verifier must forget.

The [MIR checker version](../../include/still/mir.h) is 41. It
participates in module hashes and proof cache keys. The
[lambda tests](../../scripts/test_lambdas.py) cover capture lifetimes,
cleanup, effects and contracts. The suite takes the compiler path as its argument, as in
`python3 scripts/test_lambdas.py build-cmake/still`. The
[errors and effects tests](../../scripts/test_errors_and_effects.py)
also exercise named function arguments and conversions.

## What the dump leaves out

The printed MIR precedes solver results and [drop elaboration](../../src/mir/mir_drop.c).
At scope exits the latter inserts cleanup for storage the function
still owns. To see which guards survived proof and optimization, inspect
the LLVM output as well.

| Command | Stage |
| --- | --- |
| `still --emit-mir source.wky` | Print canonical MIR before solver checks and drop elaboration. |
| `still --check-mir source.wky` | Check MIR without LLVM emission. |
| `still --check source.wky` | Run regular checks, applicable contracts and lowering without linking. |
| `still --emit-mir-ir program.ll source.wky` | Emit LLVM IR from verified MIR. |
| `still --emit-mir-obj program.o source.wky` | Emit a native object without linking. |

Use `--verify-contracts` with the explicit artifact commands when
examining how a source proof affects code generation.
[Contract facts in lowering](../verification/modes.md#follow-facts-into-code-generation)
