# `collections.ordered_map`

[Library index](README.md) · [Guide](../library/collections.md) · [Source](../../lib/collections/ordered_map.wky)

`import collections.ordered_map;`

## Types

- [`pub struct ordered_entry_u64 { pub u64 key; pub u64 val; }`](../../lib/collections/ordered_map.wky#L21)
- [`pub struct ordered_map_cursor { pub i32 started; pub u64 last_key; }`](../../lib/collections/ordered_map.wky#L26)
- [`pub unique struct ordered_map_u64 { pub u64 handle; pub u64 provider_id; }`](../../lib/collections/ordered_map.wky#L35)
- [`pub struct ordered_map_u64_iter`](../../lib/collections/ordered_map.wky#L40)

## Functions

- [`pub fn ordered_map_cursor ordered_map_cursor_begin()`](../../lib/collections/ordered_map.wky#L31)
- [`pub fn result<ordered_map_u64, map_err> ordered_map_new(mut alloc_ctx ctx) from(ctx)`](../../lib/collections/ordered_map.wky#L145)
- [`pub fn u64 ordered_map_count(ordered_map_u64 m)`](../../lib/collections/ordered_map.wky#L154)
- [`pub fn result<bool, map_err> ordered_map_put(mut ordered_map_u64 m, mut alloc_ctx ctx, u64 key, u64 val)`](../../lib/collections/ordered_map.wky#L158)
- [`pub fn u64* ordered_map_entry_mut(mut ordered_map_u64 m, u64 key, u64 default_val)`](../../lib/collections/ordered_map.wky#L168)
- [`pub fn result<u64, map_err> ordered_map_get(ordered_map_u64 m, u64 key)`](../../lib/collections/ordered_map.wky#L172)
- [`pub fn bool ordered_map_contains(ordered_map_u64 m, u64 key)`](../../lib/collections/ordered_map.wky#L181)
- [`pub fn result<i32, map_err> ordered_map_delete(mut ordered_map_u64 m, mut alloc_ctx ctx, u64 key)`](../../lib/collections/ordered_map.wky#L185)
- [`pub fn result<ordered_entry_u64, map_err> ordered_map_lower_bound(ordered_map_u64 m, u64 min_key)`](../../lib/collections/ordered_map.wky#L194)
- [`pub fn result<ordered_entry_u64, map_err> ordered_map_iter_next(ordered_map_u64 m, mut ordered_map_cursor cur)`](../../lib/collections/ordered_map.wky#L204)
- [`pub fn result<i32, map_err> ordered_map_clear(mut ordered_map_u64 m, mut alloc_ctx ctx)`](../../lib/collections/ordered_map.wky#L220)
- [`pub fn result<i32, map_err> ordered_map_destroy(take ordered_map_u64 m, mut alloc_ctx ctx)`](../../lib/collections/ordered_map.wky#L229)

## `impl ordered_map_u64`

- [`@inline pub fn ordered_map_u64_iter iter(self) from(self)`](../../lib/collections/ordered_map.wky#L49)

## `impl ordered_map_u64_iter : bidi_iter`

- [`@inline pub fn option<ordered_entry_u64> next(self*)`](../../lib/collections/ordered_map.wky#L64)
- [`@inline pub fn option<ordered_entry_u64> prev(self*)`](../../lib/collections/ordered_map.wky#L81)

## `impl ordered_map_u64_iter`

- [`@inline pub fn option<ordered_entry_u64> peek(self)`](../../lib/collections/ordered_map.wky#L100)
- [`@inline pub fn option<ordered_entry_u64> peek_prev(self)`](../../lib/collections/ordered_map.wky#L106)
- [`@inline pub fn void reset(self*)`](../../lib/collections/ordered_map.wky#L112)
- [`@inline pub fn void to_end(self*)`](../../lib/collections/ordered_map.wky#L119)
- [`@inline pub fn i64 count(self)`](../../lib/collections/ordered_map.wky#L126)
- [`@inline pub fn rev_bidi_iter<ordered_map_u64_iter> rev(self) from(self)`](../../lib/collections/ordered_map.wky#L139)
