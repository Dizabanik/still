# `std.path`

[Library index](README.md) · [Guide](../library/data.md) · [Source](../../lib/std/path.wky)

`import std.path;`

## Types

- [`pub enum path_err { empty, embedded_nul, separator_in_name, reserved_component, absolute_not_allowed, parent_traversal, alloc_failed }`](../../lib/std/path.wky#L5)
- [`pub unique struct path { pub byte_buf raw; }`](../../lib/std/path.wky#L15)
- [`pub unique struct relative_path { pub byte_buf raw; }`](../../lib/std/path.wky#L19)
- [`pub unique struct file_name { pub byte_buf raw; }`](../../lib/std/path.wky#L23)

## Functions

- [`@noalloc pub fn bool path_is_abs_bytes([]u8 raw)`](../../lib/std/path.wky#L37)
- [`@noalloc pub fn bool path_has_nul([]u8 raw)`](../../lib/std/path.wky#L42)
- [`pub fn result<path, path_err> path_new([]u8 raw)`](../../lib/std/path.wky#L50)
- [`pub fn result<file_name, path_err> file_name_new([]u8 raw)`](../../lib/std/path.wky#L57)
- [`pub fn result<relative_path, path_err> relative_path_new([]u8 raw)`](../../lib/std/path.wky#L71)
- [`pub fn bool path_is_absolute(path p)`](../../lib/std/path.wky#L92)
- [`pub fn result<byte_buf, path_err> path_filename([]u8 raw)`](../../lib/std/path.wky#L96)
- [`pub fn result<byte_buf, path_err> path_parent([]u8 raw)`](../../lib/std/path.wky#L107)
- [`pub fn result<byte_buf, path_err> path_extension([]u8 raw)`](../../lib/std/path.wky#L123)
- [`pub fn result<byte_buf, path_err> path_stem([]u8 raw)`](../../lib/std/path.wky#L141)
- [`pub fn result<byte_buf, path_err> path_join_bytes([]u8 base, []u8 leaf)`](../../lib/std/path.wky#L154)
- [`pub fn result<byte_buf, path_err> path_with_extension([]u8 raw, []u8 ext)`](../../lib/std/path.wky#L171)
- [`pub fn result<byte_buf, path_err> path_normalize([]u8 raw)`](../../lib/std/path.wky#L199)
