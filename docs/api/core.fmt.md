# `core.fmt`

[Library index](README.md) · [Guide](../library/streams.md) · [Source](../../lib/core/fmt.wky)

`import core.fmt;`

## Types

- [`pub enum fmt_err { insufficient_space, invalid_format }`](../../lib/core/fmt.wky#L5)
- [`pub struct fmt_outcome { pub u64 written; pub u64 required; pub bool ok_fit; }`](../../lib/core/fmt.wky#L10)
- [`pub struct fmt_writer { pub u64 pos; pub u64 required; pub u64 skip; pub bool overflowed; }`](../../lib/core/fmt.wky#L16)

## Functions

- [`@noalloc pub fn fmt_writer fmt_writer_init()`](../../lib/core/fmt.wky#L23)
- [`@noalloc pub fn fmt_writer fmt_writer_window(u64 start_offset)`](../../lib/core/fmt.wky#L28)
- [`@noalloc pub fn void fmt_write_byte(mut fmt_writer w, mut []u8 dst, u8 b)`](../../lib/core/fmt.wky#L33)
- [`@noalloc pub fn void fmt_write_bytes(mut fmt_writer w, mut []u8 dst, []u8 src)`](../../lib/core/fmt.wky#L47)
- [`@noalloc pub fn void fmt_write_bool(mut fmt_writer w, mut []u8 dst, bool v)`](../../lib/core/fmt.wky#L54)
- [`@noalloc pub fn void fmt_write_u64(mut fmt_writer w, mut []u8 dst, u64 value)`](../../lib/core/fmt.wky#L70)
- [`@noalloc pub fn void fmt_write_i64(mut fmt_writer w, mut []u8 dst, i64 value)`](../../lib/core/fmt.wky#L91)
- [`@noalloc pub fn void fmt_write_hex_u64(mut fmt_writer w, mut []u8 dst, u64 value)`](../../lib/core/fmt.wky#L106)
- [`@noalloc pub fn result<fmt_outcome, fmt_err> fmt_format_window(mut []u8 dst, u64 start_offset, []u8 pattern, u64 arg0, []u8 sarg)`](../../lib/core/fmt.wky#L130)
- [`@noalloc pub fn result<fmt_outcome, fmt_err> fmt_format_into(mut []u8 dst, []u8 pattern, u64 arg0, []u8 sarg)`](../../lib/core/fmt.wky#L170)
- [`@noalloc pub fn u64 fmt_measure_u64_pattern([]u8 pattern, u64 arg0, []u8 sarg)`](../../lib/core/fmt.wky#L177)
