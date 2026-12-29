# `collections.deque`

[Library index](README.md) · [Guide](../library/collections.md) · [Source](../../lib/collections/deque.wky)

`import collections.deque;`

## Types

- [`pub unique struct deque<T> { pub u64 ptr_addr; pub u64 head; pub u64 len; pub u64 cap; pub u64 provider_id; }`](../../lib/collections/deque.wky#L14)
- [`pub struct deque_iter<T>`](../../lib/collections/deque.wky#L35)

## `impl<T> deque<T>`

- [`pub fn deque<T> new(u64 provider_id)`](../../lib/collections/deque.wky#L23)
- [`pub fn deque<T> new_in(mut alloc_ctx ctx) from(ctx)`](../../lib/collections/deque.wky#L26)
- [`@inline pub fn deque_iter<T> iter(self) from(self)`](../../lib/collections/deque.wky#L29)

## `impl<T> deque_iter<T> : random_iter`

- [`@inline pub fn option<T> at(self, i64 index)`](../../lib/collections/deque.wky#L43)
- [`@inline pub fn option<T> next(self*)`](../../lib/collections/deque.wky#L54)
- [`@inline pub fn option<T> prev(self*)`](../../lib/collections/deque.wky#L67)
- [`@inline pub fn bool jump(self*, i64 offset)`](../../lib/collections/deque.wky#L80)
- [`@inline pub fn i64 remaining(self)`](../../lib/collections/deque.wky#L96)

## `impl<T> deque_iter<T>`

- [`@inline pub fn bool seek(self*, i64 index)`](../../lib/collections/deque.wky#L104)
- [`@inline pub fn option<T> peek(self)`](../../lib/collections/deque.wky#L112)
- [`@inline pub fn option<T> peek_prev(self)`](../../lib/collections/deque.wky#L115)
- [`@inline pub fn i64 pos(self)`](../../lib/collections/deque.wky#L121)
- [`@inline pub fn i64 len(self)`](../../lib/collections/deque.wky#L124)
- [`@inline pub fn bool is_empty(self)`](../../lib/collections/deque.wky#L127)
- [`@inline pub fn void reset(self*)`](../../lib/collections/deque.wky#L130)
- [`@inline pub fn void to_end(self*)`](../../lib/collections/deque.wky#L133)
- [`@inline pub fn option<T> nth(self*, i64 k)`](../../lib/collections/deque.wky#L136)
- [`@inline pub fn bool advance_by(self*, i64 k)`](../../lib/collections/deque.wky#L150)
- [`@inline pub fn option<T> first(self)`](../../lib/collections/deque.wky#L156)
- [`@inline pub fn option<T> last(self)`](../../lib/collections/deque.wky#L159)
- [`@inline pub fn i64 count(self)`](../../lib/collections/deque.wky#L166)

## Functions

- [`pub fn<T> result<i32, alloc_err> deque_reserve(mut deque<T> dq, u64 additional, mut counting_fail_adapter ad)`](../../lib/collections/deque.wky#L170)
- [`pub fn<T> result<i32, alloc_err> deque_push_back(mut deque<T> dq, T value, mut counting_fail_adapter ad)`](../../lib/collections/deque.wky#L229)
- [`pub fn<T> result<i32, alloc_err> deque_push_front(mut deque<T> dq, T value, mut counting_fail_adapter ad)`](../../lib/collections/deque.wky#L245)
- [`pub fn<T> result<T, alloc_err> deque_pop_front(mut deque<T> dq)`](../../lib/collections/deque.wky#L262)
- [`pub fn<T> result<T, alloc_err> deque_pop_back(mut deque<T> dq)`](../../lib/collections/deque.wky#L273)
- [`pub fn<T> result<T, alloc_err> deque_get(deque<T> dq, u64 idx)`](../../lib/collections/deque.wky#L283)
- [`pub fn<T> result<T, alloc_err> deque_peek_front(deque<T> dq)`](../../lib/collections/deque.wky#L292)
- [`pub fn<T> result<T, alloc_err> deque_peek_back(deque<T> dq)`](../../lib/collections/deque.wky#L296)
- [`pub fn<T> void deque_clear(mut deque<T> dq)`](../../lib/collections/deque.wky#L301)
- [`pub fn<T> void deque_destroy(take deque<T> dq, mut counting_fail_adapter ad)`](../../lib/collections/deque.wky#L306)
- [`pub fn<T> deque<T> deque_new_in(mut alloc_ctx ctx) from(ctx)`](../../lib/collections/deque.wky#L315)
- [`pub fn<T> result<i32, alloc_err> deque_reserve_in(mut deque<T> dq, u64 additional, mut alloc_ctx ctx)`](../../lib/collections/deque.wky#L319)
- [`pub fn<T> result<i32, alloc_err> deque_push_back_in(mut deque<T> dq, T value, mut alloc_ctx ctx)`](../../lib/collections/deque.wky#L363)
- [`pub fn<T> result<i32, alloc_err> deque_push_front_in(mut deque<T> dq, T value, mut alloc_ctx ctx)`](../../lib/collections/deque.wky#L379)
- [`pub fn<T> void deque_destroy_in(take deque<T> dq, mut alloc_ctx ctx)`](../../lib/collections/deque.wky#L396)
