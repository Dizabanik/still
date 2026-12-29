# `alloc.arena`

[Library index](README.md) · [Guide](../library/allocators.md) · [Source](../../lib/alloc/arena.wky)

`import alloc.arena;`

## Types

- [`pub unique struct arena_buf { pub u64 provider_id; pub u64 generation; pub u64 live_clients; pub fixed_cursor cur; pub alloc_stats stats; }`](../../lib/alloc/arena.wky#L13)
- [`pub unique struct arena_buf_pair { pub arena_buf left; pub arena_buf right; }`](../../lib/alloc/arena.wky#L140)
- [`pub unique struct arena_grow { pub u64 provider_id; pub u64 generation; pub u64 limit_bytes; pub u64 next_block_size; pub u64 live_clients; pub u64 block_count; pub u64 cur_block; pub [64]u64 block_ptrs; pub [64]u64 block_caps; pub [64]u64 block_curs; pub alloc_stats stats; }`](../../lib/alloc/arena.wky#L190)

## Functions

- [`@noalloc pub fn arena_buf arena_from_buffer(u64 provider_id, u64 base_addr, u64 capacity)`](../../lib/alloc/arena.wky#L21)
- [`@noalloc pub fn arena_buf arena_buf_from_slice(u64 provider_id, mut []u8 storage)`](../../lib/alloc/arena.wky#L36)
- [`@noalloc pub fn result<arena_buf, alloc_err> arena_new_child_from_buf(mut arena_buf parent, u64 child_provider_id, u64 limit_bytes, u64 align) from(parent)`](../../lib/alloc/arena.wky#L48)
- [`@noalloc pub fn result<i32, alloc_err> arena_reclaim_child_buf(mut arena_buf parent, take arena_buf child, u64 child_offset, u64 child_align)`](../../lib/alloc/arena.wky#L62)
- [`@noalloc pub fn result<alloc_handle, alloc_err> arena_buf_alloc_aligned(mut arena_buf ab, u64 count, u64 elem_size, u64 align) from(ab)`](../../lib/alloc/arena.wky#L81)
- [`@noalloc pub fn result<i32, alloc_err> arena_buf_end_client(mut arena_buf ab, mut alloc_handle h)`](../../lib/alloc/arena.wky#L114)
- [`@noalloc pub fn result<i32, alloc_err> arena_buf_reset(mut arena_buf ab)`](../../lib/alloc/arena.wky#L126)
- [`@noalloc pub fn result<arena_buf_pair, alloc_err> arena_buf_split(mut arena_buf parent, u64 split_at)`](../../lib/alloc/arena.wky#L145)
- [`@noalloc pub fn result<i32, alloc_err> arena_buf_reclaim_split(mut arena_buf parent, take arena_buf left, take arena_buf right)`](../../lib/alloc/arena.wky#L166)
- [`pub fn arena_grow arena_new_heap(u64 provider_id, u64 limit_bytes, u64 initial_block_bytes)`](../../lib/alloc/arena.wky#L204)
- [`pub fn result<alloc_handle, alloc_err> arena_grow_alloc(mut arena_grow a, u64 count, u64 elem_size, u64 align) from(a)`](../../lib/alloc/arena.wky#L251)
- [`pub fn result<i32, alloc_err> arena_grow_end_client(mut arena_grow a, mut alloc_handle h)`](../../lib/alloc/arena.wky#L341)
- [`pub fn result<i32, alloc_err> arena_grow_reset(mut arena_grow a)`](../../lib/alloc/arena.wky#L353)
- [`pub fn result<i32, alloc_err> arena_grow_reset_free_all(mut arena_grow a)`](../../lib/alloc/arena.wky#L366)
- [`pub fn result<i32, alloc_err> arena_grow_destroy(take arena_grow a)`](../../lib/alloc/arena.wky#L387)
- [`pub fn result<alloc_handle, alloc_err> arena_grow_alloc_in(mut arena_grow a, u64 count, u64 elem_size, u64 align, mut counting_fail_adapter parent) from(a)`](../../lib/alloc/arena.wky#L401)
- [`pub fn result<i32, alloc_err> arena_grow_reset_free_all_in(mut arena_grow a, mut counting_fail_adapter parent)`](../../lib/alloc/arena.wky#L513)
- [`pub fn result<i32, alloc_err> arena_grow_destroy_in(take arena_grow a, mut counting_fail_adapter parent)`](../../lib/alloc/arena.wky#L537)
