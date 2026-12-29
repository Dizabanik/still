# `std.collection_index`

[Library index](README.md) · [Guide](../library/collections.md) · [Source](../../lib/std/collection_index.wky)

`import std.collection_index;`

## Types

- [`pub enum collection_err { invalid_key, size_overflow, out_of_memory, buffer_too_small }`](../../lib/std/collection_index.wky#L27)
- [`pub struct collection_cursor`](../../lib/std/collection_index.wky#L41)
- [`pub unique struct std_index`](../../lib/std/collection_index.wky#L85)
- [`pub struct std_map_slot<V>`](../../lib/std/collection_index.wky#L197)
- [`pub unique struct std_map_values<V>`](../../lib/std/collection_index.wky#L202)

## Functions

- [`pub fn collection_err std_index_error(i32 status)`](../../lib/std/collection_index.wky#L34)
- [`pub fn<V> option<V> std_map_take(mut std_map_values<V> values, mut std_index index, collection_key key) from(values)`](../../lib/std/collection_index.wky#L270)
- [`pub fn<V> option<ref<V>> std_map_slot_ref([]std_map_slot<V> slots, i64 slot) from(slots)`](../../lib/std/collection_index.wky#L279)
- [`pub fn<V> bool std_map_slot_present([]std_map_slot<V> slots, i64 slot)`](../../lib/std/collection_index.wky#L284)
- [`pub unsafe fn i32 std_hash_word_handle_next_ptr(u64 handle, mut collection_cursor cursor, u64** out_val_ptr)`](../../lib/std/collection_index.wky#L292)
- [`pub fn result<i64, collection_err> std_index_handle_next(u64 handle, mut collection_cursor cursor, mut []u8 scratch)`](../../lib/std/collection_index.wky#L297)
- [`pub fn result<i64, collection_err> std_index_handle_prev(u64 handle, mut collection_cursor cursor, mut []u8 scratch)`](../../lib/std/collection_index.wky#L310)
- [`pub fn i64 std_index_step_bytes_next(u64 handle, mut collection_cursor cur, mut vec<u8> scratch)`](../../lib/std/collection_index.wky#L323)
- [`pub fn i64 std_index_step_bytes_prev(u64 handle, mut collection_cursor cur, mut vec<u8> scratch)`](../../lib/std/collection_index.wky#L340)

## `impl collection_cursor`

- [`pub fn collection_cursor new()`](../../lib/std/collection_index.wky#L51)
- [`pub fn void reset(self*)`](../../lib/std/collection_index.wky#L55)
- [`pub fn void to_end(self*)`](../../lib/std/collection_index.wky#L64)
- [`pub fn u64 word_key(self)`](../../lib/std/collection_index.wky#L73)
- [`pub fn i64 signed_key(self)`](../../lib/std/collection_index.wky#L74)
- [`pub fn bool is_byte_key(self)`](../../lib/std/collection_index.wky#L80)
- [`pub fn i64 byte_len(self)`](../../lib/std/collection_index.wky#L81)
- [`pub fn i64 required_bytes(self)`](../../lib/std/collection_index.wky#L82)

## `impl std_index`

- [`pub fn std_index empty()`](../../lib/std/collection_index.wky#L88)
- [`pub unsafe fn std_index adopt(void* handle)`](../../lib/std/collection_index.wky#L90)
- [`pub fn bool live(self)`](../../lib/std/collection_index.wky#L92)
- [`pub fn u64 raw_handle(self)`](../../lib/std/collection_index.wky#L93)
- [`pub fn i32 kind(self)`](../../lib/std/collection_index.wky#L94)
- [`pub fn i64 find(self, collection_key key)`](../../lib/std/collection_index.wky#L100)
- [`pub fn i32 put(self*, collection_key key, u64 slot)`](../../lib/std/collection_index.wky#L109)
- [`pub fn i32 upsert(self*, collection_key key, u64 new_slot, mut u64 out_slot, mut i32 out_inserted)`](../../lib/std/collection_index.wky#L116)
- [`pub fn bool remove(self*, collection_key key)`](../../lib/std/collection_index.wky#L124)
- [`pub fn i64 pop(self*, collection_key key)`](../../lib/std/collection_index.wky#L131)
- [`pub unsafe fn u64* hash_word_get_ptr(self, u64 key)`](../../lib/std/collection_index.wky#L140)
- [`pub unsafe fn i32 hash_word_put(self*, u64 key, u64 val, i32* out_replaced)`](../../lib/std/collection_index.wky#L144)
- [`pub unsafe fn i32 hash_word_pop(self*, u64 key, u64* out_val)`](../../lib/std/collection_index.wky#L148)
- [`pub unsafe fn i32 hash_word_next_ptr(self, mut collection_cursor cursor, u64** out_val_ptr)`](../../lib/std/collection_index.wky#L152)
- [`pub fn i32 reserve(self*, u64 count)`](../../lib/std/collection_index.wky#L157)
- [`pub fn i64 lower_bound(self, collection_key key)`](../../lib/std/collection_index.wky#L161)
- [`pub fn result<i64, collection_err> next(self, mut collection_cursor cursor, mut []u8 scratch)`](../../lib/std/collection_index.wky#L170)
- [`pub fn result<i64, collection_err> prev(self, mut collection_cursor cursor, mut []u8 scratch)`](../../lib/std/collection_index.wky#L183)

## `impl<V> std_map_values<V>`

- [`pub fn std_map_values<V> new()`](../../lib/std/collection_index.wky#L209)
- [`pub fn i64 len(self)`](../../lib/std/collection_index.wky#L214)
- [`pub fn void inc_count(self*)`](../../lib/std/collection_index.wky#L215)
- [`pub fn void dec_count(self*)`](../../lib/std/collection_index.wky#L216)
- [`pub fn bool reserve(self*, i64 entries)`](../../lib/std/collection_index.wky#L217)
- [`pub fn option<ref<V>> at(self, i64 slot) from(self)`](../../lib/std/collection_index.wky#L219)
- [`pub fn []std_map_slot<V> slots_view(self) from(self)`](../../lib/std/collection_index.wky#L224)
- [`pub fn result<bool, collection_err> insert(self*, mut std_index index, collection_key key, take V value) holds(self <- value)`](../../lib/std/collection_index.wky#L228)
- [`pub fn bool remove(self*, mut std_index index, collection_key key)`](../../lib/std/collection_index.wky#L259)
