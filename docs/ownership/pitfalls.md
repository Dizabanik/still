# Why can't I use this value?

[Whisky manual](../README.md) / [Writing safe programs](../README.md#writing-safe-programs)

Use `wky check --contracts example.wky` to see the ownership
diagnostics here. With the default checks, Still can stop earlier
because `own` may trap if allocation fails.

## “But that branch might never run”

<!-- reject: owner may have been moved -->
```wky
fn i32 example(bool give_away) {
    owner<i32> a = own(1);
    if (give_away) { auto b = move(a); }
    return a[0];
}
```

The diagnostic says `owner may have been moved or freed on another path`.
That's exactly the problem. The read has to work on **both** paths.
If the branch has finished its work, return from it. If you need the
same number either way, copy the number before the move.

```wky
fn i32 example(bool give_away) {
    owner<i32> a = own(1);
    i32 answer = a[0];
    if (give_away) { auto b = move(a); }
    return answer;
}
```

## “I haven't even used the view yet”

That's when a borrow matters most. If the last use of a view comes after
`vec_push`, growth could leave it pointing at the old allocation. Reserving
more capacity doesn't give you permission to mutate a borrowed vector.
Keep an index, finish the edit and borrow again. If you need the old
contents, take a copy first. An index can change meaning after an insertion.

The same applies to a [cursor](../sequences/iterators.md). Calling
`next()` later counts as another use of the backing collection.
A [lambda that captures `[mut total]`](../language/lambdas.md#whose-counter-changes)
likewise keeps its exclusive borrow until the last use of the lambda.

## “I only copied it for cleanup”

<!-- reject: cannot implicitly copy non-copyable binding -->
```wky
pub fn i32 main() {
    owner<i64> a = own(1);
    defer(a) { println("{a[0]}"); }
    return 0;
}
```

A `defer(...)` capture list copies its values immediately. There's only one owner.
Capture a copyable number, or use `defer { println("{a[0]}"); }` and
keep the buffer available until the deferred read. If all you wanted
was to free it, remove the defer altogether.

## “The pointer only passes through this function”

A helper may pass a pointer to a second helper that keeps it in a
global. Still follows supported calls when checking escapes. If you're
writing a C callback, decide who owns its context and how you'll learn
that the last callback has finished. [Callback lifetimes](../interop/c.md#callbacks)

[Access rules](reference.md) · [Views in containers](views.md)
