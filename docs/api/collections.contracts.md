# `collections.contracts`

[Library index](README.md) · [Guide](../library/collections.md) · [Source](../../lib/collections/contracts.wky)

`import collections.contracts;`

## Types

- [`pub enum map_err { not_found, invalid_arg, size_overflow, limit_exceeded, out_of_memory, mismatched_provider, duplicate, reentered, buffer_too_small }`](../../lib/collections/contracts.wky#L21)
- [`pub unique struct alloc_ctx { pub u64 handle; pub u64 provider_id; }`](../../lib/collections/contracts.wky#L33)

## Functions

- [`pub fn result<alloc_ctx, map_err> col_ctx_new(u64 provider_id, u64 fail_at_call, u64 byte_budget)`](../../lib/collections/contracts.wky#L38)
- [`pub fn result<alloc_ctx, map_err> col_ctx_from_buffer(u64 provider_id, mut []u8 storage)`](../../lib/collections/contracts.wky#L46)
- [`pub fn result<alloc_ctx, map_err> col_ctx_from_grow_arena(u64 provider_id, u64 limit_bytes, u64 initial_block_bytes)`](../../lib/collections/contracts.wky#L56)
- [`pub fn result<i32, map_err> col_ctx_arena_reset(mut alloc_ctx ctx, bool free_all)`](../../lib/collections/contracts.wky#L66)
- [`pub fn u64 col_ctx_live_allocs(alloc_ctx ctx)`](../../lib/collections/contracts.wky#L74)
- [`pub fn u64 col_ctx_generation(alloc_ctx ctx)`](../../lib/collections/contracts.wky#L78)
- [`pub fn void col_ctx_set_fault(mut alloc_ctx ctx, u64 fail_at_call, u64 byte_budget)`](../../lib/collections/contracts.wky#L82)
- [`pub fn u64 col_ctx_live_bytes(alloc_ctx ctx)`](../../lib/collections/contracts.wky#L86)
- [`pub fn u64 col_ctx_reserved_bytes(alloc_ctx ctx)`](../../lib/collections/contracts.wky#L90)
- [`pub fn u64 col_ctx_peak_live_bytes(alloc_ctx ctx)`](../../lib/collections/contracts.wky#L94)
- [`pub fn u64 col_ctx_alloc_calls(alloc_ctx ctx)`](../../lib/collections/contracts.wky#L98)
- [`pub fn u64 col_ctx_free_calls(alloc_ctx ctx)`](../../lib/collections/contracts.wky#L102)
- [`pub fn u64 col_ctx_fail_calls(alloc_ctx ctx)`](../../lib/collections/contracts.wky#L106)
- [`pub fn void col_ctx_destroy(take alloc_ctx ctx)`](../../lib/collections/contracts.wky#L110)
- [`@noalloc pub fn map_err map_err_from_code(i32 code)`](../../lib/collections/contracts.wky#L114)
- [`@noalloc pub fn result<u64, map_err> collections_pow2_cap(u64 need)`](../../lib/collections/contracts.wky#L128)
- [`@noalloc pub fn result<u64, map_err> collections_table_cap_for(u64 entries)`](../../lib/collections/contracts.wky#L141)
