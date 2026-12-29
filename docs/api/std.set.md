# `std.set`

[Library index](README.md) · [Guide](../library/collections.md) · [Source](../../lib/std/set.wky)

`import std.set;`

## Types

- [`pub unique struct set<T>`](../../lib/std/set.wky#L5)
- [`pub struct set_word_iter<T>`](../../lib/std/set.wky#L88)
- [`pub struct set_i64_iter<T>`](../../lib/std/set.wky#L141)

## `impl<T> set<T>`

- [`pub fn set<T> new()`](../../lib/std/set.wky#L12)
- [`pub fn i64 len(self)`](../../lib/std/set.wky#L14)
- [`pub fn bool empty(self)`](../../lib/std/set.wky#L15)
- [`pub fn result<bool, collection_err> reserve(self*, i64 entries)`](../../lib/std/set.wky#L17)
- [`pub fn result<bool, collection_err> insert(self*, T key)`](../../lib/std/set.wky#L25)
- [`pub fn bool contains(self, T key)`](../../lib/std/set.wky#L42)
- [`pub fn bool remove(self*, T key)`](../../lib/std/set.wky#L46)
- [`pub fn result<bool, collection_err> next(self, mut collection_cursor cursor, mut []u8 scratch)`](../../lib/std/set.wky#L52)
- [`pub fn void clear(self*)`](../../lib/std/set.wky#L57)
- [`pub fn set_word_iter<T> iter(self) from(self)`](../../lib/std/set.wky#L63)
- [`pub fn set_word_iter<T> keys_word(self) from(self)`](../../lib/std/set.wky#L71)
- [`pub fn set_i64_iter<T> keys_i64(self) from(self)`](../../lib/std/set.wky#L79)

## `impl<T> set_word_iter<T> : iter`

- [`@inline pub fn option<u64> next(self*)`](../../lib/std/set.wky#L97)

## `impl<T> set_word_iter<T>`

- [`@inline pub fn option<u64> peek(self)`](../../lib/std/set.wky#L114)
- [`@inline pub fn void reset(self*)`](../../lib/std/set.wky#L120)
- [`@inline pub fn i64 count(self)`](../../lib/std/set.wky#L127)

## `impl<T> set_i64_iter<T> : iter`

- [`@inline pub fn option<i64> next(self*)`](../../lib/std/set.wky#L150)

## `impl<T> set_i64_iter<T>`

- [`@inline pub fn option<i64> peek(self)`](../../lib/std/set.wky#L167)
- [`@inline pub fn void reset(self*)`](../../lib/std/set.wky#L173)
- [`@inline pub fn i64 count(self)`](../../lib/std/set.wky#L180)
