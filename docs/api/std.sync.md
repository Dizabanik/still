# `std.sync`

[Library index](README.md) · [Guide](../concurrency/intro.md) · [Source](../../lib/std/sync.wky)

`import std.sync;`

## Types

- [`pub enum sync_err { out_of_memory, invalid_arg, closed, full, empty, cancelled, timed_out, poisoned_or_inversion }`](../../lib/std/sync.wky#L26)
- [`pub struct deadline`](../../lib/std/sync.wky#L37)
- [`pub unique struct channel<T>`](../../lib/std/sync.wky#L49)
- [`pub unique struct send_error<T> { pub sync_err reason; pub T value; }`](../../lib/std/sync.wky#L53)
- [`pub struct channel_message<T> { pub u64 index; pub T value; }`](../../lib/std/sync.wky#L58)
- [`pub unique struct shard_table { pub void* raw; pub u64 shard_count; }`](../../lib/std/sync.wky#L63)

## `impl deadline`

- [`pub fn deadline after(u64 nanos)`](../../lib/std/sync.wky#L42)
- [`pub fn deadline never()`](../../lib/std/sync.wky#L46)

## `impl<T> channel<T>`

- [`pub fn result<channel<T>, sync_err> new(u64 capacity)`](../../lib/std/sync.wky#L78)
- [`pub fn channel<T> share(self)`](../../lib/std/sync.wky#L87)
- [`pub fn void close(self)`](../../lib/std/sync.wky#L95)
- [`pub fn result<bool, send_error<T>> send(self, take T value)`](../../lib/std/sync.wky#L108)
- [`pub fn result<bool, send_error<T>> try_send(self, take T value)`](../../lib/std/sync.wky#L112)
- [`pub fn result<bool, send_error<T>> send_until(self, take T value, deadline until)`](../../lib/std/sync.wky#L116)
- [`pub fn result<T, sync_err> recv(self)`](../../lib/std/sync.wky#L129)
- [`pub fn result<T, sync_err> try_recv(self)`](../../lib/std/sync.wky#L130)
- [`pub fn result<T, sync_err> recv_until(self, deadline until)`](../../lib/std/sync.wky#L131)
- [`pub fn result<channel_message<T>, sync_err> select([]channel<T> choices, deadline until)`](../../lib/std/sync.wky#L133)

## Functions

- [`pub fn<T> result<channel_message<T>, sync_err> select([]channel<T> choices, deadline until)`](../../lib/std/sync.wky#L157)
- [`pub fn result<shard_table, sync_err> shard_table_create(u64 shard_count, u32 lock_level)`](../../lib/std/sync.wky#L161)
- [`pub fn result<u64, sync_err> shard_table_add(mut shard_table tbl, u64 shard_idx, u64 delta)`](../../lib/std/sync.wky#L170)
- [`pub fn result<i32, sync_err> shard_table_lock(mut shard_table tbl, u64 shard_idx)`](../../lib/std/sync.wky#L181)
- [`pub fn result<i32, sync_err> shard_table_unlock(mut shard_table tbl, u64 shard_idx)`](../../lib/std/sync.wky#L189)
- [`pub fn void shard_table_poison(mut shard_table tbl, u64 shard_idx)`](../../lib/std/sync.wky#L197)
- [`pub fn bool shard_table_is_poisoned(shard_table tbl, u64 shard_idx)`](../../lib/std/sync.wky#L202)
- [`pub fn u64 shard_table_total_sum(shard_table tbl)`](../../lib/std/sync.wky#L207)
- [`pub fn void shard_table_free(take shard_table tbl)`](../../lib/std/sync.wky#L211)
