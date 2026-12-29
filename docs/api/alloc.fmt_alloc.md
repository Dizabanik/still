# `alloc.fmt_alloc`

[Library index](README.md) · [Guide](../library/allocators.md) · [Source](../../lib/alloc/fmt_alloc.wky)

`import alloc.fmt_alloc;`

## Types

- [`pub enum fmt_alloc_err { invalid_format, alloc_failed }`](../../lib/alloc/fmt_alloc.wky#L7)

## Functions

- [`pub fn result<alloc_byte_vec, fmt_alloc_err> fmt_format_in(u64 provider_id, mut counting_fail_adapter ad, []u8 pattern, u64 arg0, []u8 sarg)`](../../lib/alloc/fmt_alloc.wky#L13)
- [`pub fn result<alloc_byte_vec, fmt_alloc_err> fmt_format([]u8 pattern, u64 arg0, []u8 sarg)`](../../lib/alloc/fmt_alloc.wky#L56)
