# `alloc.vec_buf`

[Library index](README.md) · [Guide](../library/allocators.md) · [Source](../../lib/alloc/vec_buf.wky)

`import alloc.vec_buf;`

## Types

- [`pub unique struct alloc_byte_vec { pub u64 ptr_addr; pub u64 len; pub u64 cap; pub u64 provider_id; }`](../../lib/alloc/vec_buf.wky#L9)
- [`pub unique struct alloc_vec<T> { pub u64 ptr_addr; pub u64 len; pub u64 cap; pub u64 provider_id; }`](../../lib/alloc/vec_buf.wky#L111)

## Functions

- [`pub fn alloc_byte_vec byte_vec_new(u64 provider_id)`](../../lib/alloc/vec_buf.wky#L16)
- [`pub fn result<i32, alloc_err> byte_vec_reserve_checked(mut alloc_byte_vec v, u64 additional, mut counting_fail_adapter ad)`](../../lib/alloc/vec_buf.wky#L20)
- [`pub fn result<i32, alloc_err> byte_vec_push_checked(mut alloc_byte_vec v, u8 value, mut counting_fail_adapter ad)`](../../lib/alloc/vec_buf.wky#L59)
- [`pub fn result<i32, alloc_err> byte_vec_append_checked(mut alloc_byte_vec v, []u8 src, mut counting_fail_adapter ad)`](../../lib/alloc/vec_buf.wky#L74)
- [`pub fn result<u8, alloc_err> byte_vec_get(alloc_byte_vec v, u64 idx)`](../../lib/alloc/vec_buf.wky#L92)
- [`pub fn void byte_vec_destroy(take alloc_byte_vec v, mut counting_fail_adapter ad)`](../../lib/alloc/vec_buf.wky#L100)
- [`pub fn<T> result<i32, alloc_err> alloc_vec_reserve(mut alloc_vec<T> v, u64 additional, mut counting_fail_adapter ad)`](../../lib/alloc/vec_buf.wky#L124)
- [`pub fn<T> result<i32, alloc_err> alloc_vec_push(mut alloc_vec<T> v, T value, mut counting_fail_adapter ad)`](../../lib/alloc/vec_buf.wky#L177)
- [`pub fn<T> result<i32, alloc_err> alloc_vec_append(mut alloc_vec<T> v, []T src, mut counting_fail_adapter ad)`](../../lib/alloc/vec_buf.wky#L192)
- [`pub fn<T> result<T, alloc_err> alloc_vec_get(alloc_vec<T> v, u64 idx)`](../../lib/alloc/vec_buf.wky#L210)
- [`pub fn<T> result<i32, alloc_err> alloc_vec_set(mut alloc_vec<T> v, u64 idx, T value)`](../../lib/alloc/vec_buf.wky#L218)
- [`pub fn<T> result<T, alloc_err> alloc_vec_pop(mut alloc_vec<T> v)`](../../lib/alloc/vec_buf.wky#L227)
- [`pub fn<T> void alloc_vec_destroy(take alloc_vec<T> v, mut counting_fail_adapter ad)`](../../lib/alloc/vec_buf.wky#L236)

## `impl<T> alloc_vec<T>`

- [`pub fn alloc_vec<T> new(u64 provider_id)`](../../lib/alloc/vec_buf.wky#L119)
