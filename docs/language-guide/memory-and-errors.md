# Ownership and views

Suppose a packet parser wants to return the payload of a packet. Copying
the payload would make the result independent of the packet, but the
caller usually still has the packet in memory. A slice gives the caller
the same bytes without the copy.

```wky
fn []u8 payload([]u8 packet, u64 header_len) from(packet) {
    return packet[header_len..];
}
```

The result is a view. It depends on storage supplied by `packet`, which
the signature records with `from(packet)`. If there is a single eligible
input, Still can often infer the origin. If there are several, the
annotation tells the caller which one must stay alive. A view of an array
allocated inside `payload` could not be returned: that array would disappear
at the end of the call.

## When does a borrow end?

Consider a caller that owns a buffer. `own(2)` allocates two zero-initialized
elements. The enclosing scope would normally clean it up. Calling
`consume(take values)` hands that responsibility to `consume`.

```wky
fn i32 consume(take owner<i32> values) {
    return values[0] + values[1];
}

pub fn i32 main() {
    owner<i32> values = own(2);
    values[0] = 20;
    values[1] = 22;
    []i32 view = read_view(values);
    println("{view[0]}");
    println("{consume(take values)}");
    return 0;
}
```

The two lines print `20` and `42`. The last use of `view` occurs before
the transfer. Moving the first print below the call makes the borrow
live at the move. Still reports the conflict at `consume(take values)`.

```text
cannot mutate/move/drop `values` while live binding `view` holds read-only origin from it
```

The same dependency prevents `release(values)` or replacement of
`values` before the last read. A move after the last read can proceed.

An ordinary parameter can borrow a move-only value for the call. A
`take` parameter receives the owner. Within a function, `move(values)`
transfers it to another binding, a field, or a return value. Replacing an
initialized owner drops the old value.

## Views stored by a call

A tokenizer may append records containing slices of the input. The output
vector owns the records, and each record borrows its text. A `view struct`
expresses that arrangement. The function declares
`holds(output <- input)` so the checker can follow the dependency after
the call. The input must live through the last use of a retained token,
even if the original tokenizer call is long finished.
[Retained view example and access modes](../compiler-and-toolchain/mir.md#declare-where-a-view-comes-from)

## Storage choices

| Type | Storage |
| --- | --- |
| `[N]T` | `N` inline elements. The length is part of the type. |
| `owner<T>` | An owned heap allocation with a fixed extent. |
| `vec<T>` | An owned growable buffer. |
| `Heap<T>` | Managed heap storage for copyable elements. |
| `[]T`, `ref<T>` | A borrowed range or single value. |
| `unique struct` or a record with a destructor | Move-only ownership and cleanup for a record. |

If allocation failure is part of the caller's control flow, use `try_own`
or `try_heap` and test the returned slot with `allocated(...)` before
accessing it. A [typed result](typed-errors.md) lets the caller handle the
failure.

## Raw pointers

A native API may hand you a `T*`. The pointer by itself has no checked
extent or owner. When dereferencing it in `unsafe`, you are responsible
for its lifetime, alignment and bounds.

```wky
unsafe fn i32 read_raw(i32* address) {
    return address[0];
}

pub fn i32 main() {
    i32 value = 42;
    unsafe { println("{read_raw(&value)}"); }
    return 0;
}
```

Here the address comes from a live local and the call only reads the first
element. A native function that keeps the pointer after returning needs
storage that lives longer. A foreign allocation also needs its matching
deallocator. [C interop](../design/c-cpp-interop.md)
