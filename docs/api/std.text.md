# `std.text`

[Library index](README.md) · [Guide](../library/data.md) · [Source](../../lib/std/text.wky)

`import std.text;`

## Types

- [`pub enum text_err { invalid_utf8, embedded_nul, out_of_range, alloc_failed, invalid_number, invalid_format }`](../../lib/std/text.wky#L9)
- [`pub unique struct byte_buf { pub owner<u8> data; pub i64 len; }`](../../lib/std/text.wky#L18)
- [`pub unique struct string`](../../lib/std/text.wky#L23)
- [`pub view struct format_arg`](../../lib/std/text.wky#L386)

## `impl string`

- [`pub fn string new()`](../../lib/std/text.wky#L28)
- [`pub fn result<string, text_err> from_str(str input)`](../../lib/std/text.wky#L33)
- [`pub fn i64 len(self)`](../../lib/std/text.wky#L39)
- [`pub fn str as_str(self) from(self)`](../../lib/std/text.wky#L41)
- [`pub fn result<bool, text_err> append(self*, str input)`](../../lib/std/text.wky#L43)
- [`pub fn result<byte_buf, text_err> to_bytes(self)`](../../lib/std/text.wky#L48)

## Functions

- [`pub fn bool is_valid_utf8([]u8 raw)`](../../lib/std/text.wky#L83)
- [`pub fn result<string, text_err> utf8_from_bytes(str raw)`](../../lib/std/text.wky#L119)
- [`pub fn result<string, text_err> utf8_from_buf([]u8 raw, i64 n)`](../../lib/std/text.wky#L123)
- [`pub unsafe fn result<string, text_err> utf8_from_owner(owner<u8> raw, i64 n)`](../../lib/std/text.wky#L129)
- [`pub unsafe fn result<string, text_err> utf8_from_owner_range(owner<u8> raw, i64 start, i64 n)`](../../lib/std/text.wky#L134)
- [`pub unsafe fn result<string, text_err> utf8_from_cstr(u8* ptr, i64 max_len)`](../../lib/std/text.wky#L147)
- [`pub fn i64 utf8_byte_len(string s)`](../../lib/std/text.wky#L155)
- [`pub fn i64 utf8_codepoint_count(string s)`](../../lib/std/text.wky#L159)
- [`pub fn result<i32, text_err> utf8_codepoint_at_byte(string s, i64 idx)`](../../lib/std/text.wky#L169)
- [`pub fn result<byte_buf, text_err> utf8_to_cstr(string s)`](../../lib/std/text.wky#L191)
- [`pub fn result<string, text_err> utf8_concat(string a, string b)`](../../lib/std/text.wky#L199)
- [`@noalloc pub fn result<i64, text_err> utf8_codepoint_count_bytes([]u8 raw)`](../../lib/std/text.wky#L209)
- [`@noalloc pub fn bool utf8_is_char_boundary([]u8 raw, i64 idx)`](../../lib/std/text.wky#L221)
- [`@noalloc pub fn result<[]u8, text_err> utf8_slice_checked([]u8 raw, i64 start, i64 end) from(raw)`](../../lib/std/text.wky#L228)
- [`@noalloc pub fn result<i64, text_err> utf8_concat_into(mut []u8 dst, []u8 a, []u8 b)`](../../lib/std/text.wky#L239)
- [`pub fn option<i64> find(str text, str needle)`](../../lib/std/text.wky#L268)
- [`pub fn result<vec<str>, text_err> split(str text, str separator) from(text)`](../../lib/std/text.wky#L274)
- [`pub fn str trim(str text) from(text)`](../../lib/std/text.wky#L311)
- [`pub fn result<u64, text_err> parse_u64(str text)`](../../lib/std/text.wky#L341)
- [`pub fn result<i64, text_err> parse_i64(str text)`](../../lib/std/text.wky#L346)
- [`pub fn result<f64, text_err> parse_f64(str text)`](../../lib/std/text.wky#L355)
- [`pub fn format_arg format_value(str value) from(value)`](../../lib/std/text.wky#L394)
- [`pub fn format_arg format_value(string value) from(value)`](../../lib/std/text.wky#L398)
- [`pub fn format_arg format_value(i64 value)`](../../lib/std/text.wky#L402)
- [`pub fn format_arg format_value(u64 value)`](../../lib/std/text.wky#L406)
- [`pub fn format_arg format_value(f64 value)`](../../lib/std/text.wky#L410)
- [`pub fn format_arg format_value(bool value)`](../../lib/std/text.wky#L414)
- [`pub fn format_arg format_value(char value)`](../../lib/std/text.wky#L418)
- [`pub fn format_arg format_value(i8 value)`](../../lib/std/text.wky#L422)
- [`pub fn format_arg format_value(i16 value)`](../../lib/std/text.wky#L423)
- [`pub fn format_arg format_value(i32 value)`](../../lib/std/text.wky#L424)
- [`pub fn format_arg format_value(u8 value)`](../../lib/std/text.wky#L425)
- [`pub fn format_arg format_value(u16 value)`](../../lib/std/text.wky#L426)
- [`pub fn format_arg format_value(u32 value)`](../../lib/std/text.wky#L427)
- [`pub fn format_arg format_value(f16 value)`](../../lib/std/text.wky#L428)
- [`pub fn format_arg format_value(bf16 value)`](../../lib/std/text.wky#L429)
- [`pub fn format_arg format_value(f32 value)`](../../lib/std/text.wky#L430)
- [`pub fn result<string, text_err> format(str pattern, []format_arg arguments)`](../../lib/std/text.wky#L464)
- [`pub fn result<string, text_err> format(str pattern)`](../../lib/std/text.wky#L493)
