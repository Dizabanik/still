# `collections.map`

[Library index](README.md) · [Guide](../library/collections.md) · [Source](../../lib/collections/map.wky)

`import collections.map;`

## Types

- [`pub struct map_u64_entry { pub u64 key; pub u64 val; }`](../../lib/collections/map.wky#L54)
- [`pub unique struct map_u64 { pub u64 handle; pub u64 provider_id; }`](../../lib/collections/map.wky#L64)
- [`pub struct map_u64_iter`](../../lib/collections/map.wky#L69)
- [`pub unique struct bytes_map { pub u64 handle; pub u64 provider_id; }`](../../lib/collections/map.wky#L236)
- [`pub unique struct f64_map { pub u64 handle; pub u64 provider_id; }`](../../lib/collections/map.wky#L359)
- [`pub unique struct owned_map_u64 { pub u64 handle; pub u64 provider_id; }`](../../lib/collections/map.wky#L415)
- [`pub struct replace_result { pub bool had_old; pub u64 old_handle; }`](../../lib/collections/map.wky#L420)

## Functions

- [`pub fn u64 map_u64_estimate_bytes(u64 entries)`](../../lib/collections/map.wky#L59)
- [`pub fn result<map_u64, map_err> map_u64_new(mut alloc_ctx ctx, u64 initial_entries, u64 seed) from(ctx)`](../../lib/collections/map.wky#L123)
- [`pub fn u64 map_u64_count(map_u64 m)`](../../lib/collections/map.wky#L132)
- [`pub fn u64 map_u64_capacity(map_u64 m)`](../../lib/collections/map.wky#L136)
- [`pub fn u64 map_u64_allocated_bytes(map_u64 m)`](../../lib/collections/map.wky#L140)
- [`pub fn result<i32, map_err> map_u64_reserve(mut map_u64 m, mut alloc_ctx ctx, u64 entries)`](../../lib/collections/map.wky#L144)
- [`pub fn result<bool, map_err> map_u64_put(mut map_u64 m, mut alloc_ctx ctx, u64 key, u64 val)`](../../lib/collections/map.wky#L153)
- [`pub fn u64* map_u64_entry_mut(mut map_u64 m, u64 key, u64 default_val)`](../../lib/collections/map.wky#L163)
- [`pub fn result<u64, map_err> map_u64_get(map_u64 m, u64 key)`](../../lib/collections/map.wky#L167)
- [`pub fn bool map_u64_contains(map_u64 m, u64 key)`](../../lib/collections/map.wky#L176)
- [`pub fn result<i32, map_err> map_u64_delete(mut map_u64 m, mut alloc_ctx ctx, u64 key)`](../../lib/collections/map.wky#L180)
- [`pub fn result<i32, map_err> map_u64_clear(mut map_u64 m, mut alloc_ctx ctx)`](../../lib/collections/map.wky#L189)
- [`pub fn result<i32, map_err> map_u64_compact(mut map_u64 m, mut alloc_ctx ctx)`](../../lib/collections/map.wky#L198)
- [`pub fn result<i32, map_err> map_u64_shrink_to_fit(mut map_u64 m, mut alloc_ctx ctx)`](../../lib/collections/map.wky#L207)
- [`pub fn result<map_u64_entry, map_err> map_u64_iter_next(map_u64 m, mut u64 cursor)`](../../lib/collections/map.wky#L216)
- [`pub fn result<i32, map_err> map_u64_destroy(take map_u64 m, mut alloc_ctx ctx)`](../../lib/collections/map.wky#L226)
- [`pub fn result<bytes_map, map_err> bytes_map_new(mut alloc_ctx ctx, u64 initial_entries, u64 seed) from(ctx)`](../../lib/collections/map.wky#L241)
- [`pub fn result<bytes_map, map_err> bytes_map_new_siphash(mut alloc_ctx ctx, u64 initial_entries, u64 seed, u64 k0, u64 k1) from(ctx)`](../../lib/collections/map.wky#L250)
- [`pub fn result<bool, map_err> bytes_map_put(mut bytes_map m, mut alloc_ctx ctx, []u8 key, u64 val)`](../../lib/collections/map.wky#L261)
- [`pub fn u64* bytes_map_entry_mut(mut bytes_map m, []u8 key, u64 default_val)`](../../lib/collections/map.wky#L272)
- [`pub fn result<u64, map_err> bytes_map_get(bytes_map m, []u8 key)`](../../lib/collections/map.wky#L282)
- [`pub fn bool bytes_map_contains(bytes_map m, []u8 key)`](../../lib/collections/map.wky#L292)
- [`pub fn result<i32, map_err> bytes_map_delete(mut bytes_map m, mut alloc_ctx ctx, []u8 key)`](../../lib/collections/map.wky#L299)
- [`pub fn result<i32, map_err> bytes_map_reserve(mut bytes_map m, mut alloc_ctx ctx, u64 entries)`](../../lib/collections/map.wky#L309)
- [`pub fn result<i32, map_err> bytes_map_compact(mut bytes_map m, mut alloc_ctx ctx)`](../../lib/collections/map.wky#L318)
- [`pub fn result<i32, map_err> bytes_map_shrink_to_fit(mut bytes_map m, mut alloc_ctx ctx)`](../../lib/collections/map.wky#L327)
- [`pub fn result<i32, map_err> bytes_map_clear(mut bytes_map m, mut alloc_ctx ctx)`](../../lib/collections/map.wky#L336)
- [`pub fn u64 bytes_map_count(bytes_map m)`](../../lib/collections/map.wky#L345)
- [`pub fn result<i32, map_err> bytes_map_destroy(take bytes_map m, mut alloc_ctx ctx)`](../../lib/collections/map.wky#L349)
- [`pub fn result<f64_map, map_err> f64_map_new(mut alloc_ctx ctx, u64 initial_entries, u64 seed)`](../../lib/collections/map.wky#L364)
- [`pub fn result<bool, map_err> f64_map_put(mut f64_map m, mut alloc_ctx ctx, f64 key, u64 val)`](../../lib/collections/map.wky#L373)
- [`pub fn result<u64, map_err> f64_map_get(f64_map m, f64 key)`](../../lib/collections/map.wky#L383)
- [`pub fn result<i32, map_err> f64_map_delete(mut f64_map m, mut alloc_ctx ctx, f64 key)`](../../lib/collections/map.wky#L392)
- [`pub fn u64 f64_map_count(f64_map m)`](../../lib/collections/map.wky#L401)
- [`pub fn result<i32, map_err> f64_map_destroy(take f64_map m, mut alloc_ctx ctx)`](../../lib/collections/map.wky#L405)
- [`pub fn result<owned_map_u64, map_err> owned_map_new(mut alloc_ctx ctx, u64 initial_entries, u64 seed)`](../../lib/collections/map.wky#L425)
- [`pub fn result<replace_result, map_err> owned_map_put_replace(mut owned_map_u64 m, mut alloc_ctx ctx, u64 key, u64 owned_handle)`](../../lib/collections/map.wky#L434)
- [`pub fn result<u64, map_err> owned_map_take_remove(mut owned_map_u64 m, mut alloc_ctx ctx, u64 key)`](../../lib/collections/map.wky#L447)
- [`pub fn bool owned_map_contains(owned_map_u64 m, u64 key)`](../../lib/collections/map.wky#L457)
- [`pub fn u64 owned_map_count(owned_map_u64 m)`](../../lib/collections/map.wky#L461)
- [`pub fn result<i32, map_err> owned_map_destroy(take owned_map_u64 m, mut alloc_ctx ctx)`](../../lib/collections/map.wky#L465)

## `impl map_u64`

- [`@inline pub fn map_u64_iter iter(self) from(self)`](../../lib/collections/map.wky#L76)

## `impl map_u64_iter : iter`

- [`@inline pub fn option<map_u64_entry> next(self*)`](../../lib/collections/map.wky#L85)

## `impl map_u64_iter`

- [`@inline pub fn option<map_u64_entry> peek(self)`](../../lib/collections/map.wky#L100)
- [`@inline pub fn void reset(self*)`](../../lib/collections/map.wky#L106)
- [`@inline pub fn i64 count(self)`](../../lib/collections/map.wky#L109)
