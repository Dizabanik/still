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
| Rule out a checked trap | [`@no_abort`](../learn/decoder.md#could-we-have-missed-a-bounds-check) | Remove an index guard |
| Specify an answer | [`requires` and `ensures`](intro.md) | Return a plausible constant |
| Preserve a record's valid states | [`@inv`](state.md) | Break a field relationship at exit |
| Restore state after a fault | [`@strong_fault_rollback`](state.md) | Omit the undo step on one branch |
| Guarantee progress to a return | [`@total` and a decreasing measure](loops.md) | Recurse without changing the measure |
| Keep the allocator out of a call path | [`@noalloc`](../performance/quotes.md) | Call an allocating helper in cleanup |
| Handle allocation failure | `@fallible_alloc` and [fallible operations](../library/allocators.md) | Introduce an infallible reserve |
| Keep pointers from escaping | [`@nocapture`](../interop/c.md#callbacks) | Save the pointer in a global |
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

Use `pure fn` to restrict visible effects, `@effects(...)` to declare
effects such as synchronization, and `@nocapture` to constrain the escape
of pointer arguments. Review foreign declarations and their implementations
together when relying on an external effect promise.
[Review effects and foreign code](review.md#review-effects-and-foreign-code)

`@effects(pure)` specifies an empty effect budget. The effect vocabulary
includes `alloc`, `stdout`, `stderr`, `fs`, `net`, `clock`, `metrics`,
`ffi`, `sync` and `syscall`. Narrow the set where you know what should be
allowed. `@noalloc` alone says nothing about integer overflow. An
allocation-free loop can still wait indefinitely.

## When the input comes from outside

A precondition is useful between functions you control. A short packet
on a socket is an ordinary event. Check its length in the
[decoder](../learn/decoder.md) and pass a validated view to the helper.
At a native boundary review the [entry guard](modes.md#follow-facts-into-code-generation)
and [foreign assumptions](../interop/unsafe.md) too.

For public APIs ask for a [verification inventory](review.md#read-the-inventory). A successful
build alone doesn't tell you which properties were checked for which bodies.
