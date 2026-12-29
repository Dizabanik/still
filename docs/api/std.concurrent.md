# `std.concurrent`

[Library index](README.md) · [Guide](../concurrency/checks.md) · [Source](../../lib/std/concurrent.wky)

`import std.concurrent;`

## Types

- [`pub struct atomic_bitset`](../../lib/std/concurrent.wky#L84)
- [`@align(64) pub unique struct seqlock<T>`](../../lib/std/concurrent.wky#L161)
- [`@align(64) pub unique struct spsc_ring<T>`](../../lib/std/concurrent.wky#L409)
- [`@align(64) pub unique struct mpsc_queue<T>`](../../lib/std/concurrent.wky#L527)
- [`@align(64) pub unique struct mpmc_queue<T>`](../../lib/std/concurrent.wky#L650)
- [`pub unique struct epoch_domain`](../../lib/std/concurrent.wky#L794)
- [`pub unique struct hazard_domain`](../../lib/std/concurrent.wky#L979)
- [`@align(64) pub unique struct atomic_stack<T>`](../../lib/std/concurrent.wky#L1140)
- [`@align(64) pub unique struct work_stealing_deque<T>`](../../lib/std/concurrent.wky#L1324)
- [`@align(64) pub unique struct concurrent_map_u64`](../../lib/std/concurrent.wky#L1490)

## `impl atomic_bitset`

- [`pub fn atomic_bitset new()`](../../lib/std/concurrent.wky#L89)
- [`pub fn bool set(self, u64 bit)`](../../lib/std/concurrent.wky#L100)
- [`pub fn bool clear(self, u64 bit)`](../../lib/std/concurrent.wky#L108)
- [`pub fn bool toggle(self, u64 bit)`](../../lib/std/concurrent.wky#L116)
- [`pub fn bool test(self, u64 bit)`](../../lib/std/concurrent.wky#L124)
- [`pub fn u64 count(self)`](../../lib/std/concurrent.wky#L131)
- [`pub fn void clear_all(self)`](../../lib/std/concurrent.wky#L139)
- [`pub fn option<u64> find_first_set(self)`](../../lib/std/concurrent.wky#L145)

## `impl<T> seqlock<T>`

- [`pub fn seqlock<T> new(T initial)`](../../lib/std/concurrent.wky#L173)
- [`pub fn void write(self, T value)`](../../lib/std/concurrent.wky#L207)
- [`pub fn T read(self)`](../../lib/std/concurrent.wky#L249)
- [`pub fn option<T> try_read(self)`](../../lib/std/concurrent.wky#L331)

## `impl<T> spsc_ring<T>`

- [`pub fn option<spsc_ring<T>> new(u64 requested_cap)`](../../lib/std/concurrent.wky#L419)
- [`pub fn u64 capacity(self)`](../../lib/std/concurrent.wky#L438)
- [`pub fn u64 len(self)`](../../lib/std/concurrent.wky#L440)
- [`pub fn bool is_empty(self)`](../../lib/std/concurrent.wky#L446)
- [`pub fn result<bool, T> try_push(self, take T value)`](../../lib/std/concurrent.wky#L448)
- [`pub fn option<T> try_pop(self)`](../../lib/std/concurrent.wky#L476)

## `impl<T> mpsc_queue<T>`

- [`pub fn option<mpsc_queue<T>> new(u64 requested_cap)`](../../lib/std/concurrent.wky#L537)
- [`pub fn u64 capacity(self)`](../../lib/std/concurrent.wky#L561)
- [`pub fn result<bool, T> try_push(self, take T value)`](../../lib/std/concurrent.wky#L563)
- [`pub fn option<T> try_pop(self)`](../../lib/std/concurrent.wky#L600)

## `impl<T> mpmc_queue<T>`

- [`pub fn option<mpmc_queue<T>> new(u64 requested_cap)`](../../lib/std/concurrent.wky#L660)
- [`pub fn u64 capacity(self)`](../../lib/std/concurrent.wky#L684)
- [`pub fn result<bool, T> try_push(self, take T value)`](../../lib/std/concurrent.wky#L686)
- [`pub fn option<T> try_pop(self)`](../../lib/std/concurrent.wky#L723)

## `impl epoch_domain`

- [`pub fn option<epoch_domain> new()`](../../lib/std/concurrent.wky#L801)
- [`pub fn u64 current_epoch(self)`](../../lib/std/concurrent.wky#L822)
- [`pub fn option<u64> register_thread(self)`](../../lib/std/concurrent.wky#L826)
- [`pub fn void unregister_thread(self, u64 tid)`](../../lib/std/concurrent.wky#L839)
- [`pub fn u64 enter(self, u64 tid)`](../../lib/std/concurrent.wky#L848)
- [`pub fn void exit(self, u64 tid)`](../../lib/std/concurrent.wky#L862)
- [`pub fn bool retire(self, u64 ptr_addr)`](../../lib/std/concurrent.wky#L871)
- [`pub fn bool try_advance(self)`](../../lib/std/concurrent.wky#L889)
- [`pub fn u64 reclaim(self)`](../../lib/std/concurrent.wky#L905)
- [`pub fn u64 pending_count(self)`](../../lib/std/concurrent.wky#L930)

## `impl hazard_domain`

- [`pub fn option<hazard_domain> new()`](../../lib/std/concurrent.wky#L985)
- [`pub fn option<u64> acquire_slot(self)`](../../lib/std/concurrent.wky#L1005)
- [`pub fn void release_slot(self, u64 slot)`](../../lib/std/concurrent.wky#L1018)
- [`pub fn void protect(self, u64 slot, u64 ptr_addr)`](../../lib/std/concurrent.wky#L1027)
- [`pub fn void clear(self, u64 slot)`](../../lib/std/concurrent.wky#L1035)
- [`pub fn bool is_protected(self, u64 ptr_addr)`](../../lib/std/concurrent.wky#L1043)
- [`pub fn bool retire(self, u64 ptr_addr)`](../../lib/std/concurrent.wky#L1056)
- [`pub fn u64 scan(self)`](../../lib/std/concurrent.wky#L1072)
- [`pub fn u64 pending_count(self)`](../../lib/std/concurrent.wky#L1095)

## `impl<T> atomic_stack<T>`

- [`pub fn option<atomic_stack<T>> new(u64 cap)`](../../lib/std/concurrent.wky#L1149)
- [`pub fn u64 capacity(self)`](../../lib/std/concurrent.wky#L1188)
- [`pub fn result<bool, T> try_push(self, take T value)`](../../lib/std/concurrent.wky#L1225)
- [`pub fn option<T> try_pop(self)`](../../lib/std/concurrent.wky#L1266)

## `impl<T> work_stealing_deque<T>`

- [`pub fn option<work_stealing_deque<T>> new(u64 requested_cap)`](../../lib/std/concurrent.wky#L1335)
- [`pub fn u64 capacity(self)`](../../lib/std/concurrent.wky#L1358)
- [`pub fn result<bool, T> push_bottom(self, take T value)`](../../lib/std/concurrent.wky#L1360)
- [`pub fn option<T> pop_bottom(self)`](../../lib/std/concurrent.wky#L1390)
- [`pub fn option<T> steal(self)`](../../lib/std/concurrent.wky#L1430)

## `impl concurrent_map_u64`

- [`pub fn option<concurrent_map_u64> new(u64 requested_cap)`](../../lib/std/concurrent.wky#L1499)
- [`pub fn u64 capacity(self)`](../../lib/std/concurrent.wky#L1517)
- [`pub fn u64 len(self)`](../../lib/std/concurrent.wky#L1518)
- [`pub fn bool insert(self, u64 key, u64 val)`](../../lib/std/concurrent.wky#L1520)
- [`pub fn option<u64> get(self, u64 key)`](../../lib/std/concurrent.wky#L1584)
- [`pub fn option<u64> remove(self, u64 key)`](../../lib/std/concurrent.wky#L1604)
