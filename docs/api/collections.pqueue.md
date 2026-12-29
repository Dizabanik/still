# `collections.pqueue`

[Library index](README.md) · [Guide](../library/collections.md) · [Source](../../lib/collections/pqueue.wky)

`import collections.pqueue;`

## Types

- [`pub struct pq_min_order<T>`](../../lib/collections/pqueue.wky#L11)
- [`pub unique struct pqueue<T> { pub alloc_vec<T> buf; }`](../../lib/collections/pqueue.wky#L17)
- [`pub struct pqueue_iter<T>`](../../lib/collections/pqueue.wky#L22)

## `impl<T> pq_min_order<T>`

- [`pub fn bool before(self, T left, T right)`](../../lib/collections/pqueue.wky#L14)

## `impl<T> pqueue<T>`

- [`pub fn pqueue<T> new(u64 provider_id)`](../../lib/collections/pqueue.wky#L30)
- [`pub fn pqueue<T> new_in(mut alloc_ctx ctx) from(ctx)`](../../lib/collections/pqueue.wky#L33)
- [`@inline pub fn pqueue_iter<T> iter(self) from(self)`](../../lib/collections/pqueue.wky#L36)

## `impl<T> pqueue_iter<T> : random_iter`

- [`@inline pub fn option<T> at(self, i64 index)`](../../lib/collections/pqueue.wky#L50)
- [`@inline pub fn option<T> next(self*)`](../../lib/collections/pqueue.wky#L59)
- [`@inline pub fn option<T> prev(self*)`](../../lib/collections/pqueue.wky#L70)
- [`@inline pub fn bool jump(self*, i64 offset)`](../../lib/collections/pqueue.wky#L82)
- [`@inline pub fn i64 remaining(self)`](../../lib/collections/pqueue.wky#L98)

## `impl<T> pqueue_iter<T>`

- [`@inline pub fn bool seek(self*, i64 index)`](../../lib/collections/pqueue.wky#L103)
- [`@inline pub fn option<T> peek(self)`](../../lib/collections/pqueue.wky#L110)
- [`@inline pub fn option<T> peek_prev(self)`](../../lib/collections/pqueue.wky#L113)
- [`@inline pub fn i64 pos(self)`](../../lib/collections/pqueue.wky#L119)
- [`@inline pub fn i64 len(self)`](../../lib/collections/pqueue.wky#L122)
- [`@inline pub fn bool is_empty(self)`](../../lib/collections/pqueue.wky#L125)
- [`@inline pub fn void reset(self*)`](../../lib/collections/pqueue.wky#L128)
- [`@inline pub fn void to_end(self*)`](../../lib/collections/pqueue.wky#L131)
- [`@inline pub fn i64 count(self)`](../../lib/collections/pqueue.wky#L134)

## Functions

- [`pub fn<T> u64 pqueue_len(pqueue<T> pq)`](../../lib/collections/pqueue.wky#L138)
- [`pub fn<T> result<i32, alloc_err> pqueue_reserve(mut pqueue<T> pq, u64 additional, mut counting_fail_adapter ad)`](../../lib/collections/pqueue.wky#L142)
- [`pub fn<T> result<T, alloc_err> pqueue_peek(pqueue<T> pq)`](../../lib/collections/pqueue.wky#L148)
- [`pub fn<T, C> result<i32, alloc_err> pqueue_push_by(mut pqueue<T> pq, T value, C order, mut counting_fail_adapter ad)`](../../lib/collections/pqueue.wky#L152)
- [`pub fn<T, C> result<T, alloc_err> pqueue_pop_by(mut pqueue<T> pq, C order)`](../../lib/collections/pqueue.wky#L176)
- [`pub fn<T> result<i32, alloc_err> pqueue_push(mut pqueue<T> pq, T value, mut counting_fail_adapter ad)`](../../lib/collections/pqueue.wky#L201)
- [`pub fn<T> result<T, alloc_err> pqueue_pop(mut pqueue<T> pq)`](../../lib/collections/pqueue.wky#L207)
- [`pub fn<T> void pqueue_destroy(take pqueue<T> pq, mut counting_fail_adapter ad)`](../../lib/collections/pqueue.wky#L211)
- [`pub fn<T> pqueue<T> pqueue_new_in(mut alloc_ctx ctx) from(ctx)`](../../lib/collections/pqueue.wky#L215)
- [`pub fn<T> result<i32, alloc_err> pqueue_push_in(mut pqueue<T> pq, T value, mut alloc_ctx ctx)`](../../lib/collections/pqueue.wky#L219)
- [`pub fn<T> void pqueue_destroy_in(take pqueue<T> pq, mut alloc_ctx ctx)`](../../lib/collections/pqueue.wky#L243)
