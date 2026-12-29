# What survives an edit?

[Whisky manual](../README.md) / [The language](../README.md#the-language)

Suppose you've promised to leave a vector untouched if an insertion
fails. Does that mean the value you passed to `try_insert` is still
yours? If you moved it, **no**. The unchanged vector and the moved
argument have separate lifetimes.

| Edit | What happens on success | Fallible spelling |
| --- | --- | --- |
| Remove a range | Drop the removed elements and close the gap | `try_drain` |
| Replace a range | Drop replaced elements and transfer the new ones | `try_splice` |
| Add one element | Shift the suffix to make room | `try_insert` |
| Append a sequence | Transfer elements to the end | `try_extend` |

Call the ordinary methods as `v.drain(selected)`, `v.splice(selected, src)`,
`v.insert(i, item)` or `v.extend(src)`. A splice needs a contiguous
range. For a drain you can also select every second element.
The fallible calls return `some(new_len)` or `none` on a failed
range, overflow or allocation check. They make room before dropping
replaced elements. On failure they drop any inputs you've handed over.
An outstanding [view](../ownership/views.md) can prevent the edit
before the program ever runs.

## What can be copied?

Read-only origins travel with copied elements. Mutable borrows can't
be duplicated this way. For move-only elements, supply an owning
`vec<T>` or `[N]T` to extend, splice or transfer a range.
A borrowed slice can't give away its elements. `fill` needs a copyable
value. A failed `try_copy_from` with a moved input drops that input too.

## What can I prove?

* `try_drain` needs no heap allocation. It accepts a nonzero stride
  and removes the selected indices in place. The other three fallible
  operations may allocate.
* For `@no_abort`, prove the range for ordinary `drain`. For ordinary
  insert, extend or splice also prove `new_len <= vec_capacity(v)`.
  A successful `vec_try_reserve` is one way to establish that.
* Dropping a record can call code. Verify `@destroy` with `@no_abort`
  and, in a total caller, `@total`. An impure destructor can invalidate
  facts about globals.

See [length and capacity](../library/collections.md#length-capacity-and-views)
and [what Still models](../compiler-and-toolchain/coverage-matrix.md).
