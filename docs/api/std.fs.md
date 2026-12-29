# `std.fs`

[Library index](README.md) · [Guide](../library/data.md) · [Source](../../lib/std/fs.wky)

`import std.fs;`

## Types

- [`pub enum fs_err { invalid_path, embedded_nul, io_error, too_large, invalid_utf8 }`](../../lib/std/fs.wky#L14)

## Functions

- [`pub fn result<string, fs_err> path_join(string dir, string leaf)`](../../lib/std/fs.wky#L22)
- [`pub fn result<i32, fs_err> file_write_bytes(string path, byte_buf data)`](../../lib/std/fs.wky#L48)
- [`pub fn result<byte_buf, fs_err> file_read_bytes(string path, i64 max_bytes)`](../../lib/std/fs.wky#L79)
- [`pub fn result<string, fs_err> file_read_utf8(string path, i64 max_bytes)`](../../lib/std/fs.wky#L135)
