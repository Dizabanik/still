# `core.mem`

[Library index](README.md) · [Guide](../library/streams.md) · [Source](../../lib/core/mem.wky)

`import core.mem;`

## Types

- [`pub enum mem_err { out_of_range, overlap }`](../../lib/core/mem.wky#L5)

## Functions

- [`@noalloc pub fn result<u64, mem_err> mem_copy(mut []u8 dst, u64 dst_off, []u8 src, u64 src_off, u64 count)`](../../lib/core/mem.wky#L13)
- [`@noalloc pub fn result<u64, mem_err> mem_move(mut []u8 buf, u64 dst_off, u64 src_off, u64 count)`](../../lib/core/mem.wky#L29)
- [`@noalloc pub fn result<u64, mem_err> mem_fill(mut []u8 dst, u64 dst_off, u64 count, u8 byte_val)`](../../lib/core/mem.wky#L52)
- [`@noalloc pub fn void mem_zero(mut []u8 dst)`](../../lib/core/mem.wky#L63)
- [`@noalloc pub fn bool mem_eq([]u8 a, []u8 b)`](../../lib/core/mem.wky#L70)
- [`@noalloc pub fn i32 mem_cmp([]u8 a, []u8 b)`](../../lib/core/mem.wky#L80)
- [`@noalloc pub fn option<u64> mem_find_byte([]u8 haystack, u8 needle)`](../../lib/core/mem.wky#L92)
