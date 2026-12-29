# `collections.set`

[Library index](README.md) · [Guide](../library/collections.md) · [Source](../../lib/collections/set.wky)

`import collections.set;`

## Types

- [`pub unique struct set_u64 { pub u64 handle; pub u64 provider_id; }`](../../lib/collections/set.wky#L26)
- [`pub struct set_u64_iter`](../../lib/collections/set.wky#L31)
- [`pub unique struct bytes_set { pub u64 handle; pub u64 provider_id; }`](../../lib/collections/set.wky#L157)

## `impl set_u64`

- [`@inline pub fn set_u64_iter iter(self) from(self)`](../../lib/collections/set.wky#L38)

## `impl set_u64_iter : iter`

- [`@inline pub fn option<u64> next(self*)`](../../lib/collections/set.wky#L47)

## `impl set_u64_iter`

- [`@inline pub fn option<u64> peek(self)`](../../lib/collections/set.wky#L61)
- [`@inline pub fn void reset(self*)`](../../lib/collections/set.wky#L67)
- [`@inline pub fn i64 count(self)`](../../lib/collections/set.wky#L70)

## Functions

- [`pub fn result<set_u64, map_err> set_u64_new(mut alloc_ctx ctx, u64 initial_entries, u64 seed) from(ctx)`](../../lib/collections/set.wky#L84)
- [`pub fn result<bool, map_err> set_u64_insert(mut set_u64 st, mut alloc_ctx ctx, u64 key)`](../../lib/collections/set.wky#L93)
- [`pub fn bool set_u64_contains(set_u64 st, u64 key)`](../../lib/collections/set.wky#L103)
- [`pub fn result<i32, map_err> set_u64_delete(mut set_u64 st, mut alloc_ctx ctx, u64 key)`](../../lib/collections/set.wky#L107)
- [`pub fn result<i32, map_err> set_u64_reserve(mut set_u64 st, mut alloc_ctx ctx, u64 entries)`](../../lib/collections/set.wky#L116)
- [`pub fn result<i32, map_err> set_u64_clear(mut set_u64 st, mut alloc_ctx ctx)`](../../lib/collections/set.wky#L125)
- [`pub fn result<u64, map_err> set_u64_iter_next(set_u64 st, mut u64 cursor)`](../../lib/collections/set.wky#L134)
- [`pub fn u64 set_u64_count(set_u64 st)`](../../lib/collections/set.wky#L143)
- [`pub fn result<i32, map_err> set_u64_destroy(take set_u64 st, mut alloc_ctx ctx)`](../../lib/collections/set.wky#L147)
- [`pub fn result<bytes_set, map_err> bytes_set_new(mut alloc_ctx ctx, u64 initial_entries, u64 seed) from(ctx)`](../../lib/collections/set.wky#L162)
- [`pub fn result<bool, map_err> bytes_set_insert(mut bytes_set st, mut alloc_ctx ctx, []u8 key)`](../../lib/collections/set.wky#L171)
- [`pub fn bool bytes_set_contains(bytes_set st, []u8 key)`](../../lib/collections/set.wky#L182)
- [`pub fn result<i32, map_err> bytes_set_delete(mut bytes_set st, mut alloc_ctx ctx, []u8 key)`](../../lib/collections/set.wky#L189)
- [`pub fn result<i32, map_err> bytes_set_reserve(mut bytes_set st, mut alloc_ctx ctx, u64 entries)`](../../lib/collections/set.wky#L199)
- [`pub fn result<i32, map_err> bytes_set_clear(mut bytes_set st, mut alloc_ctx ctx)`](../../lib/collections/set.wky#L208)
- [`pub fn u64 bytes_set_count(bytes_set st)`](../../lib/collections/set.wky#L217)
- [`pub fn result<i32, map_err> bytes_set_destroy(take bytes_set st, mut alloc_ctx ctx)`](../../lib/collections/set.wky#L221)
