# Access modes and cleanup

[Whisky manual](../README.md) / [Writing safe programs](../README.md#writing-safe-programs)

[Start with a borrowed line](intro.md) if you're new to this.
For the rules on results and stored views see [origins](views.md).

## Choose parameter access

When reading a function declaration ask two questions. What may the
function do during this call? What can its caller still use afterwards?

| Declaration | What happens at a call |
| --- | --- |
| `[]u8 bytes`, `ref<Item> item` | Borrow for reading. Read-only borrows may alias. |
| `mut i32 count`, `mut []u8 bytes` | Borrow for writing. The caller passes `mut` and conflicting accesses must be disjoint. |
| `take owner<u8> bytes` | Transfer ownership. The caller passes `take bytes` or an explicit move. |
| `out i32 count` | Provide a slot the function initializes on normal return. A fault may leave it uninitialized. |

`with (mut value as borrowed) { ... }` reborrows the value for a block.
The original access is suspended while the reborrow is active. For two
array elements, `with (mut array.pair(i, j) as pair) { ... }` can borrow
the pair. A proof that the operation cannot trap must account for both
bounds and the possibility that `i == j`.

A copyable argument passed by value can be copied. An ordinary parameter
of move-only type borrows it for the call. A named argument transferred
to a `take` parameter must be handed over explicitly. `move(x)` also
works in a binding, a field initializer or a return expression.

## A slot for the result

```wky
fn void unpack(u16 value, out u8 high, out u8 low) {
    high = (u8)(value >> 8);
    low = (u8)(value & 255);
}
```

The caller supplies space. The callee must write both slots on every
normal return, including early ones. A fault exit can leave them
uninitialized. Two names for the same slot don't make two independent
outputs. Use a [tuple](../language/tuples.md) if the values always travel together.

## Storage

| Type | Storage |
| --- | --- |
| `[N]T` | `N` inline elements. The length is part of the type. |
| `owner<T>` | An owned heap allocation with a fixed extent. |
| `vec<T>` | An owned growable buffer. |
| `heap<T>` | Managed heap storage for copyable elements. |
| `[]T`, `ref<T>` | A borrowed range or single value. |
| `unique struct` or a record with a destructor | Move-only ownership and cleanup for a record. |

If allocation failure is part of the caller's control flow, use `try_own`
or `try_heap` and test the returned slot with `allocated(...)` before
accessing it. A [typed result](../language/errors.md) lets the caller handle the
failure.

A `ref<T>` lets you borrow a single value with `read_ref(x)`.
`read_view(x)` borrows a range. For a read-only parameter you can pass
a compatible array directly. `mut` loans are exclusive. A function can also
[return the loan](mutable-views.md) to its caller. To divide a
writable range at a runtime index, use [split_at](../sequences/reference.md#writable-ranges).

## What gets dropped?

A successful move leaves the source unavailable. Assignment to that slot
makes it live again. If it was still live, replacement cleans up the old
value first. A move out of a field can leave a partly moved record.
You need to put the field back before using the record as a whole.

At scope exit Still drops the values you still own. A record's
`@destroy` runs before field cleanup. An enum drops the active payload.
`release(x)` asks for cleanup at that point. A borrowed parameter doesn't
transfer cleanup to the callee. A `defer` runs on scope exit and an
`errdefer` runs on a fault path. Don't rely on either after a process
abort. See [cleanup and errors](../language/errors.md).

For `self`, `self*` and `@borrow`, see [methods](../language/records.md).
For raw pointers, see [unsafe code](../interop/unsafe.md).
