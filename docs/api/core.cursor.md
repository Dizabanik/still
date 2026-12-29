# `core.cursor`

[Library index](README.md) · [Guide](../library/allocators.md) · [Source](../../lib/core/cursor.wky)

`import core.cursor;`

## Types

- [`pub enum cursor_err { invalid_alignment, size_overflow, exhausted }`](../../lib/core/cursor.wky#L5)
- [`pub struct cursor_span { pub u64 offset; pub u64 len; pub u64 pad; }`](../../lib/core/cursor.wky#L11)
- [`pub struct fixed_cursor { pub u64 base_addr; pub u64 capacity; pub u64 cursor; pub u64 live_bytes; pub u64 peak_consumed; pub u64 alloc_count; }`](../../lib/core/cursor.wky#L17)

## Functions

- [`@noalloc pub fn fixed_cursor cursor_init(u64 base_addr, u64 capacity) ensures return.base_addr == base_addr && return.capacity == capacity && return.cursor == 0`](../../lib/core/cursor.wky#L26)
- [`@noalloc pub fn result<cursor_span, cursor_err> cursor_alloc_aligned(mut fixed_cursor c, u64 count, u64 elem_size, u64 align)`](../../lib/core/cursor.wky#L42)
- [`@noalloc pub fn void cursor_reset(mut fixed_cursor c) ensures c.cursor == 0 && c.live_bytes == 0 && c.capacity == old(c.capacity)`](../../lib/core/cursor.wky#L79)
- [`@noalloc pub fn u64 cursor_used(fixed_cursor c)`](../../lib/core/cursor.wky#L87)
- [`@noalloc pub fn u64 cursor_remaining(fixed_cursor c)`](../../lib/core/cursor.wky#L92)
