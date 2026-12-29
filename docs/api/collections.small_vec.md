# `collections.small_vec`

[Library index](README.md) · [Guide](../library/collections.md) · [Source](../../lib/collections/small_vec.wky)

`import collections.small_vec;`

## Types

- [`pub unique struct small_vec<T> { pub u64 handle; pub u64 provider_id; }`](../../lib/collections/small_vec.wky#L22)
- [`pub struct small_vec_iter<T>`](../../lib/collections/small_vec.wky#L27)

## `impl<T> small_vec<T>`

- [`@inline pub fn small_vec_iter<T> iter(self) from(self)`](../../lib/collections/small_vec.wky#L36)

## `impl<T> small_vec_iter<T> : random_iter`

- [`@inline pub fn option<T> at(self, i64 index)`](../../lib/collections/small_vec.wky#L56)
- [`@inline pub fn option<T> next(self*)`](../../lib/collections/small_vec.wky#L66)
- [`@inline pub fn option<T> prev(self*)`](../../lib/collections/small_vec.wky#L78)
- [`@inline pub fn bool jump(self*, i64 offset)`](../../lib/collections/small_vec.wky#L91)
- [`@inline pub fn i64 remaining(self)`](../../lib/collections/small_vec.wky#L107)

## `impl<T> small_vec_iter<T>`

- [`@inline pub fn bool seek(self*, i64 index)`](../../lib/collections/small_vec.wky#L112)
- [`@inline pub fn option<T> peek(self)`](../../lib/collections/small_vec.wky#L119)
- [`@inline pub fn option<T> peek_prev(self)`](../../lib/collections/small_vec.wky#L122)
- [`@inline pub fn i64 pos(self)`](../../lib/collections/small_vec.wky#L128)
- [`@inline pub fn i64 len(self)`](../../lib/collections/small_vec.wky#L131)
- [`@inline pub fn bool is_empty(self)`](../../lib/collections/small_vec.wky#L134)
- [`@inline pub fn void reset(self*)`](../../lib/collections/small_vec.wky#L137)
- [`@inline pub fn void to_end(self*)`](../../lib/collections/small_vec.wky#L140)
- [`@inline pub fn option<T> nth(self*, i64 k)`](../../lib/collections/small_vec.wky#L143)
- [`@inline pub fn bool advance_by(self*, i64 k)`](../../lib/collections/small_vec.wky#L156)
- [`@inline pub fn option<T> first(self)`](../../lib/collections/small_vec.wky#L162)
- [`@inline pub fn option<T> last(self)`](../../lib/collections/small_vec.wky#L165)
- [`@inline pub fn i64 count(self)`](../../lib/collections/small_vec.wky#L171)

## Functions

- [`pub fn<T> result<small_vec<T>, map_err> small_vec_new(mut alloc_ctx ctx, T sample) from(ctx)`](../../lib/collections/small_vec.wky#L175)
- [`pub fn<T> u64 small_vec_len(small_vec<T> sv)`](../../lib/collections/small_vec.wky#L185)
- [`pub fn<T> u64 small_vec_cap(small_vec<T> sv)`](../../lib/collections/small_vec.wky#L189)
- [`pub fn<T> bool small_vec_is_spilled(small_vec<T> sv)`](../../lib/collections/small_vec.wky#L193)
- [`pub fn<T> result<i32, map_err> small_vec_reserve(mut small_vec<T> sv, mut alloc_ctx ctx, u64 total_elems)`](../../lib/collections/small_vec.wky#L197)
- [`pub fn<T> result<i32, map_err> small_vec_push(mut small_vec<T> sv, mut alloc_ctx ctx, T value)`](../../lib/collections/small_vec.wky#L206)
- [`pub fn<T> result<T, map_err> small_vec_get(small_vec<T> sv, u64 idx, T zero_val)`](../../lib/collections/small_vec.wky#L216)
- [`pub fn<T> result<i32, map_err> small_vec_set(mut small_vec<T> sv, u64 idx, T value)`](../../lib/collections/small_vec.wky#L225)
- [`pub fn<T> result<T, map_err> small_vec_pop(mut small_vec<T> sv, T zero_val)`](../../lib/collections/small_vec.wky#L234)
- [`pub fn<T> void small_vec_clear(mut small_vec<T> sv)`](../../lib/collections/small_vec.wky#L243)
- [`pub fn<T> result<i32, map_err> small_vec_destroy(take small_vec<T> sv, mut alloc_ctx ctx)`](../../lib/collections/small_vec.wky#L247)
