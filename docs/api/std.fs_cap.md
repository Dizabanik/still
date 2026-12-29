# `std.fs_cap`

[Library index](README.md) · [Guide](../library/data.md) · [Source](../../lib/std/fs_cap.wky)

`import std.fs_cap;`

## Constants

- [`pub const u64 FS_DEFAULT_MAX_BYTES = 16777216;`](../../lib/std/fs_cap.wky#L29)

## Types

- [`pub enum fs_cap_err { not_found, permission_denied, too_large, symlink_escape, invalid_path, embedded_nul, io_error, durability_after_publish, depth_limit, entry_limit, cycle, interrupted, would_block, out_of_memory, already_exists, not_dir, is_dir, invalid_utf8 }`](../../lib/std/fs_cap.wky#L31)
- [`pub unique struct read_dir { pub i32 fd; }`](../../lib/std/fs_cap.wky#L73)
- [`pub unique struct write_dir { pub i32 fd; }`](../../lib/std/fs_cap.wky#L77)
- [`pub unique struct confined_file { pub i32 fd; }`](../../lib/std/fs_cap.wky#L81)
- [`pub struct walk_counts { pub u64 files; pub u64 dirs; }`](../../lib/std/fs_cap.wky#L85)
- [`pub enum file_kind { file, dir, symlink, other }`](../../lib/std/fs_cap.wky#L296)
- [`pub struct file_metadata { pub u64 size; pub file_kind kind; pub u32 mode; pub i64 mtime_sec; }`](../../lib/std/fs_cap.wky#L303)

## Functions

- [`@noalloc pub fn fs_cap_err fs_cap_err_from_code(i32 code)`](../../lib/std/fs_cap.wky#L52)
- [`pub fn result<read_dir, fs_cap_err> open_read_dir([]u8 path)`](../../lib/std/fs_cap.wky#L90)
- [`pub fn result<i32, fs_cap_err> read_dir_close(take read_dir d)`](../../lib/std/fs_cap.wky#L101)
- [`pub fn result<write_dir, fs_cap_err> open_write_dir([]u8 path)`](../../lib/std/fs_cap.wky#L109)
- [`pub fn result<i32, fs_cap_err> write_dir_close(take write_dir d)`](../../lib/std/fs_cap.wky#L120)
- [`pub fn result<bool, fs_cap_err> read_dir_exists(read_dir d, []u8 rel)`](../../lib/std/fs_cap.wky#L128)
- [`pub fn result<byte_buf, fs_cap_err> read_dir_read_bytes(read_dir d, []u8 rel, u64 max_bytes)`](../../lib/std/fs_cap.wky#L139)
- [`pub fn result<string, fs_cap_err> read_dir_read_text(read_dir d, []u8 rel, u64 max_bytes)`](../../lib/std/fs_cap.wky#L160)
- [`pub fn result<u64, fs_cap_err> read_dir_list_count(read_dir d, []u8 rel, u64 max_entries)`](../../lib/std/fs_cap.wky#L176)
- [`pub fn result<walk_counts, fs_cap_err> read_dir_walk_count(read_dir d, []u8 rel, u32 max_depth, u64 max_entries, bool follow_symlinks)`](../../lib/std/fs_cap.wky#L187)
- [`pub fn result<i32, fs_cap_err> write_dir_mkdir(write_dir d, []u8 rel)`](../../lib/std/fs_cap.wky#L201)
- [`pub fn result<i32, fs_cap_err> write_dir_write_atomic(write_dir d, []u8 rel, []u8 data, bool sync_dir)`](../../lib/std/fs_cap.wky#L211)
- [`pub fn result<confined_file, fs_cap_err> read_dir_open_file(read_dir d, []u8 rel)`](../../lib/std/fs_cap.wky#L223)
- [`pub fn result<confined_file, fs_cap_err> write_dir_open_file(write_dir d, []u8 rel, bool create, bool truncate)`](../../lib/std/fs_cap.wky#L234)
- [`pub fn result<u64, fs_cap_err> confined_file_read(mut confined_file f, mut []u8 dst)`](../../lib/std/fs_cap.wky#L247)
- [`pub fn result<u64, fs_cap_err> confined_file_write(mut confined_file f, []u8 data)`](../../lib/std/fs_cap.wky#L258)
- [`pub fn result<i64, fs_cap_err> confined_file_seek(mut confined_file f, i64 offset, i32 whence)`](../../lib/std/fs_cap.wky#L269)
- [`pub fn result<i32, fs_cap_err> confined_file_finish(take confined_file f)`](../../lib/std/fs_cap.wky#L278)
- [`pub fn result<i32, fs_cap_err> confined_file_close(take confined_file f)`](../../lib/std/fs_cap.wky#L288)
- [`pub fn result<file_metadata, fs_cap_err> read_dir_stat(read_dir d, []u8 rel, bool follow_symlinks)`](../../lib/std/fs_cap.wky#L317)
- [`pub fn result<i32, fs_cap_err> write_dir_remove_file(mut write_dir d, []u8 rel)`](../../lib/std/fs_cap.wky#L331)
- [`pub fn result<i32, fs_cap_err> write_dir_remove_dir(mut write_dir d, []u8 rel)`](../../lib/std/fs_cap.wky#L341)
- [`pub fn result<i32, fs_cap_err> write_dir_rename(mut write_dir d, []u8 from_rel, []u8 to_rel)`](../../lib/std/fs_cap.wky#L351)
- [`pub fn result<u64, fs_cap_err> write_dir_copy(mut write_dir d, []u8 from_rel, []u8 to_rel, u64 max_bytes)`](../../lib/std/fs_cap.wky#L363)
- [`pub fn result<i32, fs_cap_err> write_dir_create_dirs(mut write_dir d, []u8 rel)`](../../lib/std/fs_cap.wky#L376)
- [`pub fn result<i32, fs_cap_err> write_dir_append_bytes(mut write_dir d, []u8 rel, []u8 data)`](../../lib/std/fs_cap.wky#L386)
