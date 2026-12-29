# `std.encoding`

[Library index](README.md) · [Guide](../library/services.md) · [Source](../../lib/std/encoding.wky)

`import std.encoding;`

## Types

- [`pub enum enc_err_kind { buffer_too_small, invalid_byte, invalid_length, invalid_padding, non_canonical_bits, overflow }`](../../lib/std/encoding.wky#L5)
- [`pub struct enc_err { pub enc_err_kind kind; pub u64 offset; }`](../../lib/std/encoding.wky#L14)

## Functions

- [`@noalloc pub fn result<u64, enc_err> hex_encoded_len(u64 src_len)`](../../lib/std/encoding.wky#L38)
- [`@noalloc pub fn result<u64, enc_err> hex_encode_into([]u8 src, mut []u8 dst)`](../../lib/std/encoding.wky#L59)
- [`@noalloc pub fn result<u64, enc_err> hex_encode_upper_into([]u8 src, mut []u8 dst)`](../../lib/std/encoding.wky#L64)
- [`@noalloc pub fn result<u64, enc_err> hex_decode_into([]u8 src, mut []u8 dst)`](../../lib/std/encoding.wky#L69)
- [`@noalloc pub fn result<u64, enc_err> b64_encoded_len(u64 src_len, bool pad)`](../../lib/std/encoding.wky#L110)
- [`@noalloc pub fn result<u64, enc_err> b64_encode_into([]u8 src, mut []u8 dst)`](../../lib/std/encoding.wky#L168)
- [`@noalloc pub fn result<u64, enc_err> b64_url_encode_into([]u8 src, mut []u8 dst)`](../../lib/std/encoding.wky#L173)
- [`@noalloc pub fn result<u64, enc_err> b64_decode_into([]u8 src, mut []u8 dst)`](../../lib/std/encoding.wky#L244)
- [`@noalloc pub fn result<u64, enc_err> b64_url_decode_into([]u8 src, mut []u8 dst)`](../../lib/std/encoding.wky#L249)
- [`@noalloc pub fn result<u16, enc_err> read_u16_le([]u8 src, u64 off)`](../../lib/std/encoding.wky#L254)
- [`@noalloc pub fn result<u16, enc_err> read_u16_be([]u8 src, u64 off)`](../../lib/std/encoding.wky#L260)
- [`@noalloc pub fn result<i32, enc_err> write_u16_le(mut []u8 dst, u64 off, u16 v)`](../../lib/std/encoding.wky#L266)
- [`@noalloc pub fn result<i32, enc_err> write_u16_be(mut []u8 dst, u64 off, u16 v)`](../../lib/std/encoding.wky#L274)
- [`@noalloc pub fn result<u32, enc_err> read_u32_le([]u8 src, u64 off)`](../../lib/std/encoding.wky#L282)
- [`@noalloc pub fn result<u32, enc_err> read_u32_be([]u8 src, u64 off)`](../../lib/std/encoding.wky#L288)
- [`@noalloc pub fn result<i32, enc_err> write_u32_le(mut []u8 dst, u64 off, u32 v)`](../../lib/std/encoding.wky#L294)
- [`@noalloc pub fn result<i32, enc_err> write_u32_be(mut []u8 dst, u64 off, u32 v)`](../../lib/std/encoding.wky#L304)
- [`@noalloc pub fn result<u64, enc_err> read_u64_le([]u8 src, u64 off)`](../../lib/std/encoding.wky#L314)
- [`@noalloc pub fn result<u64, enc_err> read_u64_be([]u8 src, u64 off)`](../../lib/std/encoding.wky#L322)
- [`@noalloc pub fn result<i32, enc_err> write_u64_le(mut []u8 dst, u64 off, u64 v)`](../../lib/std/encoding.wky#L330)
- [`@noalloc pub fn result<i32, enc_err> write_u64_be(mut []u8 dst, u64 off, u64 v)`](../../lib/std/encoding.wky#L337)
