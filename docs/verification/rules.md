# Which safety rule do I need?

[Whisky manual](../README.md) / [Writing safe programs](../README.md#writing-safe-programs)

Start with what a caller would be surprised to see. Would it be a bug
if the operation failed? If it changed something before failing? If a
worker waited for a lock? Those are separate questions.

| If you need this… | Write this | Try breaking it |
| --- | --- | --- |
| Read a buffer without giving it away | `[]u8` or `ref<T>` | [Move the owner before the final read](../ownership/intro.md) |
| Write to two disjoint pieces | `mut` and [`split_at`](../sequences/reference.md#writable-ranges) | Pass the same slot twice |
| Return or retain a borrow | [`from` or `holds`](../ownership/views.md) | Substitute a local array for the input |
| Report bad input to the caller | [`option` or `result`](../language/errors.md) | Try a missing field and a malformed one |
| Convert a helper's error into the public error type | [`@from` or `else (e)`](../language/propagation.md) | Add two conversions for the same source type |
| Restrict effects throughout a call | [`@effects(...)`](../language/effects.md) | Read a mutable global in a helper |
| Let a function update a running total | [`[mut total]`](../language/lambdas.md#whose-counter-changes) | Read the total between two calls |
| Give up a resource in a call | [`once`](../language/lambdas.md#giving-a-captured-value-away) | Call the function twice |
| Limit a supplied function | [`F: @effects(none) lambda<bool(i32)>`](../generics/functions.md#limiting-the-supplied-function) | Pass a lambda that prints |
| Rule out a checked trap | [`@no_abort`](../learn/decoder.md#could-we-have-missed-a-bounds-check) | Remove an index guard |
| Check what a private helper needs | [`wky verify`](inference.md) | Call it again after changing a mutable argument |
| Check against an executable reference function | [`math fn`](../language/math.md) in `ensures` | Return a different value on just one branch |
| Lend a writable field | [`mut ref<T>` and `from`](../ownership/mutable-views.md) | Write through the owner before the reference's last use |
| Specify both outcomes | [`ensures_ok` and `ensures_err`](state.md) | Change the error code on an early return |
| Check a property of the implementation in Lean | [Extract a functional model](lean-model.md) | Return a different field of the same type |
| Specify an answer | [`requires` and `ensures`](intro.md) | Return a plausible constant |
| Preserve a record's valid states | [`@inv`](state.md) | Break a field relationship at exit |
| Restore state after a fault | [`@strong_fault_rollback`](state.md) | Omit the undo step on one branch |
| Guarantee progress to a return | [`@total` and a decreasing measure](loops.md) | Recurse without changing the measure |
| Keep the allocator out of a call path | [`@noalloc`](../performance/quotes.md) | Call an allocating helper in cleanup |
| Handle allocation failure | `@fallible_alloc` and [fallible operations](../library/allocators.md) | Introduce an infallible reserve |
| Keep pointers from escaping | [`@nocapture`](../interop/c.md#callbacks) | Save the pointer in a global |
| Avoid waiting with a lock held | [`--check-concurrency`](../concurrency/checks.md#blocking-under-a-lock) | Move a blocking helper inside the critical section |
| Keep a worker from waiting | [`@no_blocking`](../concurrency/checks.md) | Call a helper that waits on an atomic |
| Preserve existing callers' guarantees | [`--anchor-base`](compatibility.md) | Strengthen a public precondition |

## A promise about the whole call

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

Use [`@effects(...)`](../language/effects.md) if you know the complete
set of effects a call may have. `@effects(none)` forbids even a private
heap allocation. An ordinary `pure fn` permits one. Neither establishes
that arithmetic always fits. A loop without allocation can still wait
indefinitely.

For functions supplied by a caller, Still can follow a [specialized
call](../generics/functions.md). For [boxes](../generics/boxes.md#which-part-allocates)
and [callbacks](../interop/c.md#callbacks), put the effect bound on the type. Review [foreign declarations](review.md#review-effects-and-foreign-code)
alongside their native implementations. `@nocapture` constrains pointer
escape separately.

## When the input comes from outside

A precondition is useful between functions you control. A short packet
on a socket is an ordinary event. Check its length in the
[decoder](../learn/decoder.md) and pass a validated view to the helper.
At a native boundary review the [entry guard](modes.md#follow-facts-into-code-generation)
and [foreign assumptions](../interop/unsafe.md) too.

For public APIs ask for a [verification inventory](review.md#read-the-inventory). A successful
build alone doesn't tell you which properties were checked for which bodies.
