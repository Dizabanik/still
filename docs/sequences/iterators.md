# Going backwards through a sequence

[Whisky manual](../README.md) / [The language](../README.md#the-language)

After calling `next()`, which value will `prev()` give you? If you
picture the cursor sitting on an element, it's easy to be off by one.

Use `wky run --contracts cursor.wky` here. The default check reaches
`collect_vec` in `std.iter`, which can trap on allocation failure,
even though we only move the cursor.

<!-- run: 10\n10 -->
```wky
import std.iter;

pub fn i32 main() {
    [3]i32 a = {10, 20, 30};
    auto it = a[..].iter();
    match it.next() {
        some(n) => { println("{n}"); },
        none => { return 1; },
    }
    match it.prev() {
        some(n) => { println("{n}"); },
        none => { return 1; },
    }
    return 0;
}
```

We get 10 twice. The second call takes us right back across the
element we just read.

## Cursor semantics

A cursor sits **between** elements. For three elements there are four
possible values of `pos()`.

```text
elements:    [10]    [20]    [30]
positions: 0      1       2       3
```

- `next()` returns the element at `pos()` and advances `pos -> pos + 1`, or `none()` at `len()`.
- `prev()` moves `pos -> pos - 1` and returns the element at the new position, or `none()` at `0`.
- `jump(offset)` moves `pos` by a signed `i64` offset only if `0 <= pos + offset <= len` (overflow-free, rejecting `INT64_MIN`). Out-of-bounds calls return `false` and leave `pos()` unchanged.
- `seek(index)` sets `pos` directly if `0 <= index <= len`.
- `peek()` and `peek_prev()` inspect the next/previous element without advancing.
- `reset()` moves to `0`. `to_end()` moves to `len()`.

## Putting adapters together

```wky
import std.iter;

fn i64 sum_slice([]i64 xs) {
    i64 total = 0;
    for (x in xs.iter().skip(2).take(10).step_by(2).rev()) {
        total = total +% x;
    }
    return total;
}
```

Read left to right. We drop two, keep at most ten, take alternate
elements and visit those in reverse. For `0..12` that gives `10, 8,
6, 4, 2`. Reversing *before* stepping would give a different answer.
The sum wraps deliberately. Use ordinary addition if overflow is a bug.

For a custom predicate on an array, slice or vector, use
[`keep` in a pipeline](pipelines.md) or call a
[lambda](../language/lambdas.md) inside the loop. To reuse the same loop with several predicates,
[pass the function as an argument](../generics/functions.md#passing-a-lambda).

A custom cursor can participate with a method
`next(self*)` returning `option<T>`. [Interfaces and adapters](iterator-reference.md)
lists the extra operations for backward and random access.

## When can I change the collection?

Once you're done with the cursor and anything you've borrowed through
it. A cursor that still has work to do can block a push even if each
item you read is a copy. Use `.iter_ref()` for a borrowed element,
including a move-only one. To change elements in place use
`for (mut item in mut values)` on the underlying sequence.
