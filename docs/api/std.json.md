# `std.json`

[Library index](README.md) · [Guide](../library/data.md) · [Source](../../lib/std/json.wky)

`import std.json;`

## Types

- [`pub enum json_err { syntax, nesting_limit, trailing_bytes, invalid_escape, invalid_utf8, invalid_number, missing_field, type_mismatch, out_of_range, out_of_memory }`](../../lib/std/json.wky#L9)
- [`pub enum json_kind { null, boolean, integer, floating, text, array, object }`](../../lib/std/json.wky#L22)
- [`pub struct json_node { pub json_kind kind; pub bool bool_val; pub bool is_neg; pub i64 int_val; pub f64 float_val; pub u64 str_off; pub u64 str_len; pub u64 first_child; pub u64 child_count; }`](../../lib/std/json.wky#L32)
- [`pub struct json_entry { pub u64 key_off; pub u64 key_len; pub u64 val_node; }`](../../lib/std/json.wky#L44)
- [`pub unique struct json_doc { pub owner<json_node> nodes; pub u64 node_count; pub owner<u64> children; pub u64 child_count; pub owner<json_entry> entries; pub u64 entry_count; pub owner<u8> strings; pub u64 str_len; pub u64 root; }`](../../lib/std/json.wky#L50)

## Functions

- [`pub fn result<json_doc, json_err> json_parse_max_depth([]u8 src, u64 max_depth)`](../../lib/std/json.wky#L378)
- [`pub fn result<json_doc, json_err> json_parse([]u8 src)`](../../lib/std/json.wky#L403)
- [`pub fn result<u64, json_err> json_get_field(json_doc doc, u64 obj_id, []u8 key)`](../../lib/std/json.wky#L407)
- [`pub fn result<bool, json_err> json_as_bool(json_doc doc, u64 id)`](../../lib/std/json.wky#L424)
- [`pub fn result<i64, json_err> json_as_i64(json_doc doc, u64 id)`](../../lib/std/json.wky#L432)
- [`pub fn result<u16, json_err> json_as_u16(json_doc doc, u64 id)`](../../lib/std/json.wky#L440)
- [`pub fn result<u32, json_err> json_as_u32(json_doc doc, u64 id)`](../../lib/std/json.wky#L446)
- [`pub fn result<f64, json_err> json_as_f64(json_doc doc, u64 id)`](../../lib/std/json.wky#L452)
- [`pub fn result<string, json_err> json_as_utf8(json_doc doc, u64 id)`](../../lib/std/json.wky#L461)
- [`pub fn result<u64, json_err> json_array_len(json_doc doc, u64 id)`](../../lib/std/json.wky#L476)
- [`pub fn result<u64, json_err> json_array_get(json_doc doc, u64 id, u64 idx)`](../../lib/std/json.wky#L484)
- [`pub fn result<u64, json_err> json_escape_string([]u8 s, mut []u8 dst)`](../../lib/std/json.wky#L493)
- [`pub fn result<u64, json_err> json_write_into(json_doc doc, u64 node_id, mut []u8 dst)`](../../lib/std/json.wky#L656)
