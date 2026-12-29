# `alloc.allocator`

[Library index](README.md) · [Guide](../library/allocators.md) · [Source](../../lib/alloc/allocator.wky)

`import alloc.allocator;`

## Types

- [`pub enum alloc_err { invalid_layout, size_overflow, limit_exceeded, out_of_memory, invalid_free, double_free, still_in_use, mismatched_provider }`](../../lib/alloc/allocator.wky#L9)
- [`pub struct alloc_stats { pub u64 live_bytes; pub u64 consumed_bytes; pub u64 reserved_bytes; pub u64 peak_live_bytes; pub u64 peak_reserved_bytes; pub u64 alloc_calls; pub u64 free_calls; pub u64 fail_calls; }`](../../lib/alloc/allocator.wky#L20)
- [`pub struct alloc_handle { pub u64 provider_id; pub u64 generation; pub u64 ptr_addr; pub u64 offset; pub u64 len; pub u64 align; pub bool valid; }`](../../lib/alloc/allocator.wky#L45)
- [`pub struct counting_fail_adapter { pub u64 provider_id; pub u64 fail_at_call; pub u64 byte_budget; pub alloc_stats stats; }`](../../lib/alloc/allocator.wky#L78)
- [`pub unique struct heap_provider { pub u64 provider_id; pub alloc_stats stats; }`](../../lib/alloc/allocator.wky#L148)
- [`pub unique struct fixed_buf_provider { pub u64 provider_id; pub u64 generation; pub u64 active_clients; pub fixed_cursor cur; pub alloc_stats stats; }`](../../lib/alloc/allocator.wky#L228)
- [`pub struct pool_handle { pub u64 provider_id; pub u64 slot; pub u64 generation; pub u64 offset; pub bool valid; }`](../../lib/alloc/allocator.wky#L311)
- [`pub unique struct pool_provider { pub u64 provider_id; pub u64 slot_count; pub u64 slot_size; pub [64]u8 occupied; pub [64]u64 slot_gen; pub alloc_stats stats; }`](../../lib/alloc/allocator.wky#L319)
- [`pub unique struct debug_adapter { pub u64 provider_id; pub [128]u8 active; pub [128]u64 rec_addr; pub [128]u64 rec_len; pub [128]u64 rec_align; pub [128]u64 rec_site; pub u64 leak_count; pub u64 invalid_frees; }`](../../lib/alloc/allocator.wky#L407)

## Functions

- [`pub fn alloc_stats alloc_stats_zero()`](../../lib/alloc/allocator.wky#L31)
- [`pub fn alloc_handle alloc_handle_empty()`](../../lib/alloc/allocator.wky#L55)
- [`@noalloc pub fn result<u64, alloc_err> alloc_checked_size(u64 count, u64 elem_size, u64 align)`](../../lib/alloc/allocator.wky#L62)
- [`pub fn counting_fail_adapter adapter_init(u64 provider_id, u64 fail_at_call, u64 byte_budget)`](../../lib/alloc/allocator.wky#L85)
- [`pub fn result<i32, alloc_err> adapter_begin_alloc(mut counting_fail_adapter a, u64 size, u64 align)`](../../lib/alloc/allocator.wky#L96)
- [`pub fn void adapter_commit_alloc(mut counting_fail_adapter a, u64 payload, u64 consumed, u64 extra_reserved)`](../../lib/alloc/allocator.wky#L121)
- [`pub fn void adapter_record_fail(mut counting_fail_adapter a)`](../../lib/alloc/allocator.wky#L133)
- [`pub fn void adapter_record_free(mut counting_fail_adapter a, u64 payload, u64 released_reserved)`](../../lib/alloc/allocator.wky#L137)
- [`pub fn heap_provider heap_provider_init(u64 provider_id)`](../../lib/alloc/allocator.wky#L153)
- [`pub fn result<alloc_handle, alloc_err> heap_alloc_bytes(mut heap_provider hp, u64 count, u64 elem_size, u64 align)`](../../lib/alloc/allocator.wky#L159)
- [`pub fn result<i32, alloc_err> heap_free_handle(mut heap_provider hp, mut alloc_handle h)`](../../lib/alloc/allocator.wky#L202)
- [`@noalloc pub fn fixed_buf_provider fixed_provider_init(u64 provider_id, u64 base_addr, u64 capacity)`](../../lib/alloc/allocator.wky#L236)
- [`@noalloc pub fn result<alloc_handle, alloc_err> fixed_alloc_bytes(mut fixed_buf_provider fp, u64 count, u64 elem_size, u64 align)`](../../lib/alloc/allocator.wky#L250)
- [`@noalloc pub fn result<i32, alloc_err> fixed_release_client(mut fixed_buf_provider fp, mut alloc_handle h)`](../../lib/alloc/allocator.wky#L283)
- [`@noalloc pub fn result<i32, alloc_err> fixed_reset(mut fixed_buf_provider fp)`](../../lib/alloc/allocator.wky#L296)
- [`@noalloc pub fn result<pool_provider, alloc_err> pool_init(u64 provider_id, u64 slot_count, u64 slot_size)`](../../lib/alloc/allocator.wky#L328)
- [`@noalloc pub fn result<pool_handle, alloc_err> pool_alloc_slot(mut pool_provider pool)`](../../lib/alloc/allocator.wky#L355)
- [`@noalloc pub fn result<i32, alloc_err> pool_free_slot(mut pool_provider pool, mut pool_handle h)`](../../lib/alloc/allocator.wky#L379)
- [`@noalloc pub fn debug_adapter debug_adapter_init(u64 provider_id)`](../../lib/alloc/allocator.wky#L418)
- [`@noalloc pub fn result<i32, alloc_err> debug_record_alloc(mut debug_adapter d, u64 addr, u64 len, u64 align, u64 site_id)`](../../lib/alloc/allocator.wky#L429)
- [`@noalloc pub fn result<i32, alloc_err> debug_record_free(mut debug_adapter d, u64 addr, u64 len, u64 align)`](../../lib/alloc/allocator.wky#L446)
- [`@noalloc pub fn u64 debug_check_leaks(mut debug_adapter d)`](../../lib/alloc/allocator.wky#L468)
