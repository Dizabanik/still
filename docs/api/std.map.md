# `std.map`

[Library index](README.md) · [Guide](../library/collections.md) · [Source](../../lib/std/map.wky)

`import std.map;`

## Types

- [`pub unique struct map<K, V>`](../../lib/std/map.wky#L7)
- [`pub struct map_val_iter<K, V>`](../../lib/std/map.wky#L177)
- [`pub struct map_word_iter<K, V>`](../../lib/std/map.wky#L267)
- [`pub struct map_i64_iter<K, V>`](../../lib/std/map.wky#L365)

## `impl<K, V> map<K, V>`

- [`pub fn map<K, V> new()`](../../lib/std/map.wky#L14)
- [`pub fn i64 len(self)`](../../lib/std/map.wky#L18)
- [`pub fn bool empty(self)`](../../lib/std/map.wky#L19)
- [`pub fn result<bool, collection_err> reserve(self*, i64 entries)`](../../lib/std/map.wky#L21)
- [`pub fn result<bool, collection_err> insert(self*, K key, take V value) holds(self <- value)`](../../lib/std/map.wky#L32)
- [`pub fn option<ref<V>> get(self, K key) from(self)`](../../lib/std/map.wky#L58)
- [`pub fn bool contains(self, K key)`](../../lib/std/map.wky#L69)
- [`pub fn option<V> take_value(self*, K key) from(self)`](../../lib/std/map.wky#L79)
- [`pub fn bool remove(self*, K key)`](../../lib/std/map.wky#L93)
- [`pub fn result<option<ref<V>>, collection_err> next(self, mut collection_cursor cursor, mut []u8 scratch) from(self)`](../../lib/std/map.wky#L108)
- [`pub fn void clear(self*)`](../../lib/std/map.wky#L124)
- [`pub fn map_val_iter<K, V> values(self) from(self)`](../../lib/std/map.wky#L130)
- [`pub fn map_val_iter<K, V> iter(self) from(self)`](../../lib/std/map.wky#L141)
- [`pub fn map_word_iter<K, V> entries_word(self) from(self)`](../../lib/std/map.wky#L152)
- [`pub fn map_i64_iter<K, V> entries_i64(self) from(self)`](../../lib/std/map.wky#L162)
- [`pub unsafe fn option<ref<V>> word_ptr_ref(self, u64* p) from(self)`](../../lib/std/map.wky#L172)

## `impl<K, V> map_val_iter<K, V> : iter`

- [`@inline pub fn option<ref<V>> next(self*) from(self)`](../../lib/std/map.wky#L189)

## `impl<K, V> map_val_iter<K, V>`

- [`@inline pub fn option<ref<V>> peek(self) from(self)`](../../lib/std/map.wky#L220)
- [`@inline pub fn void reset(self*)`](../../lib/std/map.wky#L245)
- [`@inline pub fn i64 count(self)`](../../lib/std/map.wky#L253)

## `impl<K, V> map_word_iter<K, V> : iter`

- [`@inline pub fn option<(u64, ref<V>)> next(self*) from(self)`](../../lib/std/map.wky#L278)

## `impl<K, V> map_word_iter<K, V>`

- [`@inline pub fn option<(u64, ref<V>)> peek(self) from(self)`](../../lib/std/map.wky#L313)
- [`@inline pub fn void reset(self*)`](../../lib/std/map.wky#L344)
- [`@inline pub fn i64 count(self)`](../../lib/std/map.wky#L351)

## `impl<K, V> map_i64_iter<K, V> : iter`

- [`@inline pub fn option<(i64, ref<V>)> next(self*) from(self)`](../../lib/std/map.wky#L376)

## `impl<K, V> map_i64_iter<K, V>`

- [`@inline pub fn option<(i64, ref<V>)> peek(self) from(self)`](../../lib/std/map.wky#L411)
- [`@inline pub fn void reset(self*)`](../../lib/std/map.wky#L442)
- [`@inline pub fn i64 count(self)`](../../lib/std/map.wky#L449)
