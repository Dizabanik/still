# `collections.ordered_set`

[Library index](README.md) · [Guide](../library/collections.md) · [Source](../../lib/collections/ordered_set.wky)

`import collections.ordered_set;`

## Types

- [`pub struct ordered_set_cursor { pub i32 started; pub u64 last_key; }`](../../lib/collections/ordered_set.wky#L18)
- [`pub unique struct ordered_set_u64 { pub u64 handle; pub u64 provider_id; }`](../../lib/collections/ordered_set.wky#L27)
- [`pub struct ordered_set_u64_iter`](../../lib/collections/ordered_set.wky#L32)

## Functions

- [`pub fn ordered_set_cursor ordered_set_cursor_begin()`](../../lib/collections/ordered_set.wky#L23)
- [`pub fn result<ordered_set_u64, map_err> ordered_set_new(mut alloc_ctx ctx) from(ctx)`](../../lib/collections/ordered_set.wky#L135)
- [`pub fn u64 ordered_set_count(ordered_set_u64 st)`](../../lib/collections/ordered_set.wky#L144)
- [`pub fn result<bool, map_err> ordered_set_insert(mut ordered_set_u64 st, mut alloc_ctx ctx, u64 key)`](../../lib/collections/ordered_set.wky#L148)
- [`pub fn bool ordered_set_contains(ordered_set_u64 st, u64 key)`](../../lib/collections/ordered_set.wky#L158)
- [`pub fn result<i32, map_err> ordered_set_delete(mut ordered_set_u64 st, mut alloc_ctx ctx, u64 key)`](../../lib/collections/ordered_set.wky#L162)
- [`pub fn result<u64, map_err> ordered_set_iter_next(ordered_set_u64 st, mut ordered_set_cursor cur)`](../../lib/collections/ordered_set.wky#L171)
- [`pub fn result<i32, map_err> ordered_set_clear(mut ordered_set_u64 st, mut alloc_ctx ctx)`](../../lib/collections/ordered_set.wky#L186)
- [`pub fn result<i32, map_err> ordered_set_destroy(take ordered_set_u64 st, mut alloc_ctx ctx)`](../../lib/collections/ordered_set.wky#L195)

## `impl ordered_set_u64`

- [`@inline pub fn ordered_set_u64_iter iter(self) from(self)`](../../lib/collections/ordered_set.wky#L41)

## `impl ordered_set_u64_iter : bidi_iter`

- [`@inline pub fn option<u64> next(self*)`](../../lib/collections/ordered_set.wky#L56)
- [`@inline pub fn option<u64> prev(self*)`](../../lib/collections/ordered_set.wky#L72)

## `impl ordered_set_u64_iter`

- [`@inline pub fn option<u64> peek(self)`](../../lib/collections/ordered_set.wky#L90)
- [`@inline pub fn option<u64> peek_prev(self)`](../../lib/collections/ordered_set.wky#L96)
- [`@inline pub fn void reset(self*)`](../../lib/collections/ordered_set.wky#L102)
- [`@inline pub fn void to_end(self*)`](../../lib/collections/ordered_set.wky#L109)
- [`@inline pub fn i64 count(self)`](../../lib/collections/ordered_set.wky#L116)
- [`@inline pub fn rev_bidi_iter<ordered_set_u64_iter> rev(self) from(self)`](../../lib/collections/ordered_set.wky#L129)
