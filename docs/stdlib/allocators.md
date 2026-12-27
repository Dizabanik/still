# Allocators and arenas

A parser might allocate small pieces of state while reading a request
and discard them all when it finishes. An arena can reclaim that storage
in one reset. A provider makes the source of the storage an explicit
choice, so the same allocation API can use a fixed buffer or a test
adapter that fails on a chosen request.

## Providers and allocation handles

[`lib/alloc/allocator.wky`](../../lib/alloc/allocator.wky) defines heap,
fixed-buffer and pool providers, plus statistics and adapters. A
`counting_fail_adapter` lets a test trigger failure at a particular
allocation call or bound the bytes available to clients. Check
`alloc_err` and preserve ownership of any prior allocation on a failed
request. The provider and allocation generation identify handles for
operations such as release.

[Allocator and failure-injection examples](../../scripts/test_phase7_stdlib.py)

## Reuse a fixed buffer

The fixed arena in [`lib/alloc/arena.wky`](../../lib/alloc/arena.wky)
works over caller-supplied bytes. In this example it uses an inline array.
The array must remain live for all subsequent uses of the arena.

```wky
import "lib/alloc/arena.wky";

pub fn i32 main() {
    [128]u8 storage = {0};
    arena_buf arena = arena_buf_from_slice(1, mut storage);
    alloc_handle block = match arena_buf_alloc_aligned(mut arena, 24, 1, 8) {
        ok(handle) => handle,
        err(_) => { return 1; },
    };
    println("{block.len}");
    match arena_buf_end_client(mut arena, mut block) {
        ok(_) => {},
        err(_) => { return 1; },
    }
    match arena_buf_reset(mut arena) {
        ok(_) => { return 0; },
        err(_) => { return 1; },
    }
}
```

The request takes a count, an element size and an alignment. It asks for
24 one-byte elements on an eight-byte boundary. The print shows the
resulting length, `24`.
A fixed-buffer handle describes the allocated range by its offset and
length. Ending a client invalidates its handle. Reset requires no live
clients and advances the generation before reuse.

Use `arena_grow` when a job can acquire additional heap blocks.
`arena_new_heap` accepts a byte limit and initial block size. Use the
matching growable arena client and destruction functions. To hand disjoint
regions to workers, split an idle fixed arena and reclaim the children
after the task scope joins. [Arena and task fixtures](../../scripts/test_phase7_stdlib.py)
