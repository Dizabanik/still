# `collections.vec_in`

[Library index](README.md) · [Guide](../library/collections.md) · [Source](../../lib/collections/vec_in.wky)

`import collections.vec_in;`

## Functions

- [`pub fn<T> alloc_vec<T> alloc_vec_new_in(mut alloc_ctx ctx, T sample) from(ctx)`](../../lib/collections/vec_in.wky#L11)
- [`pub fn<T> result<i32, alloc_err> alloc_vec_reserve_in(mut alloc_vec<T> v, u64 additional, mut alloc_ctx ctx)`](../../lib/collections/vec_in.wky#L16)
- [`pub fn<T> result<i32, alloc_err> alloc_vec_push_in(mut alloc_vec<T> v, T value, mut alloc_ctx ctx)`](../../lib/collections/vec_in.wky#L57)
- [`pub fn<T> void alloc_vec_destroy_in(take alloc_vec<T> v, mut alloc_ctx ctx)`](../../lib/collections/vec_in.wky#L72)
