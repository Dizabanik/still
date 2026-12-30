# Borrowed text and owned strings

[Whisky manual](../README.md) / [Libraries and native code](../README.md#libraries-and-native-code)

Try writing a function that returns the trimmed part of a line.
The caller already has those bytes. Now try adding `items=` ahead
of the number in that line. Where would those extra bytes live?
This time we'll let `format` allocate the answer.

## Strings

`str` is a borrowed byte view. Import `std.text` for `string`, which
owns valid UTF-8 and can grow as you append to it. `as_str()` borrows the
bytes without copying. A `byte_buf` owns bytes in any encoding.

Which part of the output of `wky run --contracts format.wky`
comes from the original text?

<!-- run: items=42 -->
```wky
import std.text;

fn result<string, text_err> label(str record) {
    i64 count = try(parse_i64(trim(record)));
    return format("items={}", count);
}

pub fn i32 main() {
    match label(" 42 ") {
        ok(text) => { println(text.as_str()); },
        err(_) => { return 1; },
    }
    return 0;
}
```

`format` accepts strings, booleans, characters and numbers. Use `{}`
for a value, `{:x}` for a nonnegative integer in hexadecimal, and
`{{` or `}}` for literal braces. Generate a dynamic argument list
with `format_value(value)` and pass the resulting `[]format_arg`
as the second argument. An invalid pattern or argument count returns
`text_err.invalid_format`.

Use `find(text, needle)` for the byte offset of the first match, or
`none` if the needle is absent. `split(text, separator)` returns
borrowed fields in a vector and preserves empty fields. An empty
separator yields the whole input as one field. `trim(text)` borrows
the range after removing Unicode whitespace from both ends.

`parse_i64`, `parse_u64` and `parse_f64` read a whole decimal
value. Call `trim` first when the input may include whitespace.
Floating-point parsing accepts a decimal point and an optional exponent
and uses a decimal point independently of the process locale.

## UTF-8 and C strings

| Operation | Use |
| --- | --- |
| `is_valid_utf8(raw)` | Validate a borrowed byte slice without constructing an owner. |
| `string.from_str(raw)`, `utf8_from_buf(raw, n)` | Copy and validate an entire slice or its first `n` bytes. |
| `utf8_byte_len(text)`, `utf8_codepoint_count(text)` | Count bytes or Unicode scalar values. |
| `utf8_codepoint_at_byte(text, index)` | Read a scalar at a byte boundary. A continuation-byte index is an error. |
| `utf8_concat(a, b)` | Allocate a concatenated string. Handle `text_err.alloc_failed`. |
| `utf8_to_cstr(text)` | Allocate a `byte_buf` whose length includes the terminator. Embedded NUL is an error. |

The unsafe `utf8_from_owner(raw, n)` and `utf8_from_cstr(ptr, max_len)`
require a readable extent. For the C-string form, ensure there is a readable
terminator at or before `max_len` or that storage is readable through index
`max_len`.

## Paths and files

Use `path_join(dir, leaf)` for basic path assembly. An absolute leaf
replaces the base, and an empty leaf or embedded NUL yields an error.
Use the types in [`std/path.wky`](../../lib/std/path.wky) when an API
needs to distinguish a path, relative path and single file name.

`file_read_bytes(path, max_bytes)` checks the size of a seekable file
before allocating. Use `file_read_utf8` when the result must be valid
text. `file_write_bytes` truncates an existing file and writes exactly
the supplied bytes, including embedded NUL. Handle `fs_err` at the call
site.

For an API that should operate under an explicit directory, use
[`std/fs_cap.wky`](../../lib/std/fs_cap.wky). Open a `read_dir` or
`write_dir`, then use a relative path with operations such as
`read_dir_read_bytes` or `write_dir_write_atomic`. Check the result
and close or transfer the handle when done. An atomic replacement
uses a temporary file. Concurrent writers can still replace one
another's results, so coordinate writers if each update must build
on the previous one. A separate native link needs
`wky_fs_posix`.
[File fixtures](../../scripts/test_phase9_io_fs_json.py)

## JSON

Use [`std/json.wky`](../../lib/std/json.wky) to parse bytes into an
owned `json_doc`. Use `json_parse_max_depth` when input nesting needs a
specific limit. Look up a node with `json_get_field(doc, object_id, key)`,
then convert it using `json_as_i64`, `json_as_utf8` or another typed
accessor. Each operation returns a typed result. To serialize into memory
you control, use `json_write_into(doc, node_id, mut destination)`.

For instance, a configuration reader can look up `port` and ask for a
`u16`. A missing field and a wrong value both go through the error path,
while a valid field leaves the JSON document free to drop at the end of
the call. Running `wky run --contracts config.wky` prints `8080`.

What happens if the port is `65536`? The field is still a JSON number.
Which conversion now fails?

<!-- run: 8080 -->
```wky
import std.json;

fn result<u16, json_err> port_from_json([]u8 source) {
    auto doc = try(json_parse(source));
    auto node = try(json_get_field(doc, doc.root, "port"));
    return json_as_u16(doc, node);
}

pub fn i32 main() {
    match port_from_json("{\"port\":8080}") {
        ok(port) => { println("{port}"); },
        err(_) => { return 1; },
    }
    return 0;
}
```

## Complex numbers and matrices

`complex32` and `complex64` are C-layout records with `re` and `im`
fields. Use the `c32_*` and `c64_*` functions for complex arithmetic.

Use `matmul_into(mut c, c_rows, c_cols, a, a_rows, a_cols, b, b_rows, b_cols)`
to multiply row-major `f64` buffers into a preallocated output. The
function checks shapes and extents before writing. Success is `ok(0)`.
The inputs may borrow the same storage. The output must be disjoint from
them. This API avoids allocating a matrix for the result.
[Math module](../../lib/std/math.wky)

## Arithmetic with a recoverable error

When computing a buffer size, use [`checked_byte_count`](../api/core.numeric.md)
and handle `numeric_err`. Unlike the built-in `checked_mul`, the
library function returns a typed result. [Bit operations](../api/core.bits.md)
and [floating-point utilities](../api/std.math.md) have separate modules.

[Text](../api/std.text.md) · [Paths](../api/std.path.md) · [File capabilities](../api/std.fs_cap.md) · [JSON](../api/std.json.md)
