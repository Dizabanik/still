# `std.ordered_map`

[Library index](README.md) · [Guide](../library/collections.md) · [Source](../../lib/std/ordered_map.wky)

`import std.ordered_map;`

## Types

- [`pub unique struct ordered_map<K, V>`](../../lib/std/ordered_map.wky#L7)
- [`pub struct ordered_map_word_iter<K, V>`](../../lib/std/ordered_map.wky#L103)
- [`pub struct ordered_map_i64_iter<K, V>`](../../lib/std/ordered_map.wky#L218)
- [`pub unique struct ordered_map_val_iter<K, V>`](../../lib/std/ordered_map.wky#L333)

## `impl<K, V> ordered_map<K, V>`

- [`pub fn ordered_map<K, V> new()`](../../lib/std/ordered_map.wky#L13)
- [`pub fn i64 len(self)`](../../lib/std/ordered_map.wky#L17)
- [`pub fn bool empty(self)`](../../lib/std/ordered_map.wky#L18)
- [`pub fn result<bool, collection_err> insert(self*, K key, take V value) holds(self <- value)`](../../lib/std/ordered_map.wky#L20)
- [`pub fn option<ref<V>> get(self, K key) from(self)`](../../lib/std/ordered_map.wky#L33)
- [`pub fn option<ref<V>> lower_bound(self, K minimum) from(self)`](../../lib/std/ordered_map.wky#L37)
- [`pub fn bool contains(self, K key)`](../../lib/std/ordered_map.wky#L41)
- [`pub fn option<V> take_value(self*, K key) from(self)`](../../lib/std/ordered_map.wky#L45)
- [`pub fn bool remove(self*, K key)`](../../lib/std/ordered_map.wky#L49)
- [`pub fn result<option<ref<V>>, collection_err> next(self, mut collection_cursor cursor, mut []u8 scratch) from(self)`](../../lib/std/ordered_map.wky#L53)
- [`pub fn void clear(self*)`](../../lib/std/ordered_map.wky#L58)
- [`pub fn ordered_map_word_iter<K, V> iter(self) from(self)`](../../lib/std/ordered_map.wky#L63)
- [`pub fn ordered_map_word_iter<K, V> entries_word(self) from(self)`](../../lib/std/ordered_map.wky#L72)
- [`pub fn ordered_map_i64_iter<K, V> entries_i64(self) from(self)`](../../lib/std/ordered_map.wky#L81)
- [`pub fn ordered_map_val_iter<K, V> values(self) from(self)`](../../lib/std/ordered_map.wky#L90)

## `impl<K, V> ordered_map_word_iter<K, V> : bidi_iter`

- [`@inline pub fn option<(u64, ref<V>)> next(self*) from(self)`](../../lib/std/ordered_map.wky#L113)
- [`@inline pub fn option<(u64, ref<V>)> prev(self*) from(self)`](../../lib/std/ordered_map.wky#L131)

## `impl<K, V> ordered_map_word_iter<K, V>`

- [`@inline pub fn option<(u64, ref<V>)> peek(self) from(self)`](../../lib/std/ordered_map.wky#L151)
- [`@inline pub fn option<(u64, ref<V>)> peek_prev(self) from(self)`](../../lib/std/ordered_map.wky#L168)
- [`@inline pub fn void reset(self*)`](../../lib/std/ordered_map.wky#L185)
- [`@inline pub fn void to_end(self*)`](../../lib/std/ordered_map.wky#L192)
- [`@inline pub fn i64 count(self)`](../../lib/std/ordered_map.wky#L199)
- [`@inline pub fn rev_bidi_iter<ordered_map_word_iter<K, V>> rev(self) from(self)`](../../lib/std/ordered_map.wky#L212)

## `impl<K, V> ordered_map_i64_iter<K, V> : bidi_iter`

- [`@inline pub fn option<(i64, ref<V>)> next(self*) from(self)`](../../lib/std/ordered_map.wky#L228)
- [`@inline pub fn option<(i64, ref<V>)> prev(self*) from(self)`](../../lib/std/ordered_map.wky#L246)

## `impl<K, V> ordered_map_i64_iter<K, V>`

- [`@inline pub fn option<(i64, ref<V>)> peek(self) from(self)`](../../lib/std/ordered_map.wky#L266)
- [`@inline pub fn option<(i64, ref<V>)> peek_prev(self) from(self)`](../../lib/std/ordered_map.wky#L283)
- [`@inline pub fn void reset(self*)`](../../lib/std/ordered_map.wky#L300)
- [`@inline pub fn void to_end(self*)`](../../lib/std/ordered_map.wky#L307)
- [`@inline pub fn i64 count(self)`](../../lib/std/ordered_map.wky#L314)
- [`@inline pub fn rev_bidi_iter<ordered_map_i64_iter<K, V>> rev(self) from(self)`](../../lib/std/ordered_map.wky#L327)

## `impl<K, V> ordered_map_val_iter<K, V> : bidi_iter`

- [`@inline pub fn option<ref<V>> next(self*) from(self)`](../../lib/std/ordered_map.wky#L345)
- [`@inline pub fn option<ref<V>> prev(self*) from(self)`](../../lib/std/ordered_map.wky#L366)

## `impl<K, V> ordered_map_val_iter<K, V>`

- [`@inline pub fn option<ref<V>> peek(self) from(self)`](../../lib/std/ordered_map.wky#L389)
- [`@inline pub fn option<ref<V>> peek_prev(self) from(self)`](../../lib/std/ordered_map.wky#L422)
- [`@inline pub fn void reset(self*)`](../../lib/std/ordered_map.wky#L455)
- [`@inline pub fn void to_end(self*)`](../../lib/std/ordered_map.wky#L462)
- [`@inline pub fn i64 count(self)`](../../lib/std/ordered_map.wky#L469)
