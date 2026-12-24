# Memory and ownership

Choose storage according to who will clean it up and how long other code
needs access to it.

| Form | Use |
| --- | --- |
| `[N]T` | Fixed-length inline storage. |
| `owner<T>` | Own a heap allocation of elements. |
| `Vec<T>` | Own a growable buffer. Use `vec_new`, `vec_push` and `vec_pop`. |
| `Heap<T>` | Own heap storage for copyable elements. |
| `[]T`, `ref<T>` | Borrow a range or a single value from live storage. |
| `unique struct` or a struct with a destructor | Move a record and its cleanup responsibility together. |

## Borrow before transferring ownership

`own(count)` allocates zero-initialized storage. An owner is cleaned up
at scope exit. Call `release(value)` for early cleanup or pass
`take value` to a function that will own it. An explicit `move(value)`
transfers a value into another binding or an owning field. An ordinary
parameter can borrow move-only storage for the call.

```wky
fn i32 consume(take owner<i32> values) {
    return values[0] + values[1];
}

pub fn main() -> i32 {
    owner<i32> values = own(2);
    values[0] = 20;
    values[1] = 22;
    []i32 borrowed = read_view(values);
    println("{borrowed[0]}");
    println("{consume(take values)}");
    return 0;
}
```

The program prints `20` then `42`. The last use of `borrowed`
precedes the transfer. Try reading it again after `consume` called
with `take values`. The checker rejects uses that outlive the backing
storage. It also checks moves and writes across calls and through fields.

Use `mut` for a writable borrow and `out` for an output the callee
initializes. Use `from(...)` to declare origins for returned views and
`holds(...)` for a destination that retains a view after the call.
[Access modes and origin declarations](../compiler-and-toolchain/mir.md#choose-parameter-access)

## Handle cleanup and allocation failure

Replacement drops the old owned value. A move transfers the cleanup
responsibility to its destination. For a record with its own teardown,
define a destructor. [Struct lifecycle](structs-methods-and-impls.md#lifecycle)

When allocation failure is part of the API, use `try_own` or
`try_heap` and test the returned slot with `allocated(...)` before
using it. Return a typed error when allocation fails.
[Typed errors](typed-errors.md)

## Raw pointers

A `T*` is an address. Before dereferencing it in `unsafe`, establish
that it is live, aligned and in bounds. Apply the same review to pointers
from a native library. Keep ownership and the matching deallocator in
the wrapper that is responsible for cleanup.

```wky
unsafe fn i32 read_raw(i32* address) {
    return address[0];
}

fn i32 main() {
    i32 value = 42;
    unsafe {
        println("{read_raw(&value)}");
    }
    return 0;
}
```

Use the smallest unsafe scope that can establish the pointer's
preconditions. Check what any foreign call can retain after returning.
[Review native boundaries](../compiler-and-toolchain/reviewing-safety.md#review-effects-and-foreign-code)
