# `std.ordered_set`

[Library index](README.md) · [Guide](../library/collections.md) · [Source](../../lib/std/ordered_set.wky)

`import std.ordered_set;`

## Types

- [`pub unique struct ordered_set<T>`](../../lib/std/ordered_set.wky#L5)
- [`pub struct ordered_set_word_iter<T>`](../../lib/std/ordered_set.wky#L78)
- [`pub struct ordered_set_i64_iter<T>`](../../lib/std/ordered_set.wky#L164)

## `impl<T> ordered_set<T>`

- [`pub fn ordered_set<T> new()`](../../lib/std/ordered_set.wky#L11)
- [`pub fn i64 len(self)`](../../lib/std/ordered_set.wky#L13)
- [`pub fn bool empty(self)`](../../lib/std/ordered_set.wky#L14)
- [`pub fn result<bool, collection_err> insert(self*, T key)`](../../lib/std/ordered_set.wky#L16)
- [`pub fn bool contains(self, T key)`](../../lib/std/ordered_set.wky#L33)
- [`pub fn bool remove(self*, T key)`](../../lib/std/ordered_set.wky#L37)
- [`pub fn result<bool, collection_err> next(self, mut collection_cursor cursor, mut []u8 scratch)`](../../lib/std/ordered_set.wky#L43)
- [`pub fn void clear(self*)`](../../lib/std/ordered_set.wky#L48)
- [`pub fn ordered_set_word_iter<T> iter(self) from(self)`](../../lib/std/ordered_set.wky#L53)
- [`pub fn ordered_set_word_iter<T> keys_word(self) from(self)`](../../lib/std/ordered_set.wky#L61)
- [`pub fn ordered_set_i64_iter<T> keys_i64(self) from(self)`](../../lib/std/ordered_set.wky#L69)

## `impl<T> ordered_set_word_iter<T> : bidi_iter`

- [`@inline pub fn option<u64> next(self*)`](../../lib/std/ordered_set.wky#L87)
- [`@inline pub fn option<u64> prev(self*)`](../../lib/std/ordered_set.wky#L102)

## `impl<T> ordered_set_word_iter<T>`

- [`@inline pub fn option<u64> peek(self)`](../../lib/std/ordered_set.wky#L119)
- [`@inline pub fn option<u64> peek_prev(self)`](../../lib/std/ordered_set.wky#L125)
- [`@inline pub fn void reset(self*)`](../../lib/std/ordered_set.wky#L131)
- [`@inline pub fn void to_end(self*)`](../../lib/std/ordered_set.wky#L138)
- [`@inline pub fn i64 count(self)`](../../lib/std/ordered_set.wky#L145)
- [`@inline pub fn rev_bidi_iter<ordered_set_word_iter<T>> rev(self) from(self)`](../../lib/std/ordered_set.wky#L158)

## `impl<T> ordered_set_i64_iter<T> : bidi_iter`

- [`@inline pub fn option<i64> next(self*)`](../../lib/std/ordered_set.wky#L173)
- [`@inline pub fn option<i64> prev(self*)`](../../lib/std/ordered_set.wky#L188)

## `impl<T> ordered_set_i64_iter<T>`

- [`@inline pub fn option<i64> peek(self)`](../../lib/std/ordered_set.wky#L205)
- [`@inline pub fn option<i64> peek_prev(self)`](../../lib/std/ordered_set.wky#L211)
- [`@inline pub fn void reset(self*)`](../../lib/std/ordered_set.wky#L217)
- [`@inline pub fn void to_end(self*)`](../../lib/std/ordered_set.wky#L224)
- [`@inline pub fn i64 count(self)`](../../lib/std/ordered_set.wky#L231)
- [`@inline pub fn rev_bidi_iter<ordered_set_i64_iter<T>> rev(self) from(self)`](../../lib/std/ordered_set.wky#L244)
