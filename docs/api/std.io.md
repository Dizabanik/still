# `std.io`

[Library index](README.md) · [Guide](../library/streams.md) · [Source](../../lib/std/io.wky)

`import std.io;`

## Types

- [`pub enum io_err { eof, unexpected_eof, would_block, interrupted, buffer_too_small, limit_exceeded, invalid_input, io_failure, out_of_memory }`](../../lib/std/io.wky#L8)
- [`pub struct mem_reader { pub u64 pos; pub u64 len; }`](../../lib/std/io.wky#L28)
- [`pub struct mem_writer { pub u64 pos; pub u64 cap; }`](../../lib/std/io.wky#L100)
- [`pub unique struct buf_reader { pub i32 fd; pub owner<u8> buf; pub u64 cap; pub u64 pos; pub u64 filled; pub bool eof; }`](../../lib/std/io.wky#L170)
- [`pub unique struct buf_writer { pub i32 fd; pub owner<u8> buf; pub u64 cap; pub u64 pos; }`](../../lib/std/io.wky#L237)
- [`pub struct stack_buf_reader { pub i32 fd; pub [4096]u8 buf; pub u64 pos; pub u64 filled; pub bool eof; }`](../../lib/std/io.wky#L286)

## Functions

- [`pub fn io_err io_err_from_fs(i32 code)`](../../lib/std/io.wky#L20)
- [`pub fn mem_reader mem_reader_new([]u8 src)`](../../lib/std/io.wky#L33)
- [`@noalloc pub fn result<u64, io_err> mem_read(mut mem_reader r, []u8 src, mut []u8 dst)`](../../lib/std/io.wky#L39)
- [`@noalloc pub fn result<u64, io_err> mem_read_limit(mut mem_reader r, []u8 src, mut []u8 dst, u64 max_len)`](../../lib/std/io.wky#L52)
- [`@noalloc pub fn result<i32, io_err> mem_read_exact(mut mem_reader r, []u8 src, mut []u8 dst)`](../../lib/std/io.wky#L66)
- [`@noalloc pub fn result<u64, io_err> mem_read_until(mut mem_reader r, []u8 src, u8 delim, mut []u8 dst)`](../../lib/std/io.wky#L80)
- [`@noalloc pub fn result<u64, io_err> mem_read_line(mut mem_reader r, []u8 src, mut []u8 dst)`](../../lib/std/io.wky#L95)
- [`pub fn mem_writer mem_writer_new(mut []u8 dst)`](../../lib/std/io.wky#L105)
- [`@noalloc pub fn result<u64, io_err> mem_write(mut mem_writer w, mut []u8 dst, []u8 data)`](../../lib/std/io.wky#L109)
- [`@noalloc pub fn result<i32, io_err> mem_write_all(mut mem_writer w, mut []u8 dst, []u8 data)`](../../lib/std/io.wky#L122)
- [`@noalloc pub fn result<i32, io_err> mem_flush(mut mem_writer w)`](../../lib/std/io.wky#L134)
- [`@noalloc pub fn result<u64, io_err> io_copy_mem(mut mem_reader r, []u8 src, mut mem_writer w, mut []u8 dst)`](../../lib/std/io.wky#L140)
- [`@noalloc pub fn result<u64, io_err> io_copy_n_mem(mut mem_reader r, []u8 src, mut mem_writer w, mut []u8 dst, u64 limit)`](../../lib/std/io.wky#L153)
- [`pub fn buf_reader buf_reader_new(i32 fd)`](../../lib/std/io.wky#L179)
- [`pub fn result<u64, io_err> buf_reader_read(mut buf_reader br, mut []u8 dst)`](../../lib/std/io.wky#L184)
- [`pub fn result<u64, io_err> buf_reader_read_line(mut buf_reader br, mut []u8 dst)`](../../lib/std/io.wky#L209)
- [`pub fn buf_writer buf_writer_new(i32 fd)`](../../lib/std/io.wky#L244)
- [`pub fn result<i32, io_err> buf_writer_flush(mut buf_writer bw)`](../../lib/std/io.wky#L249)
- [`pub fn result<i32, io_err> buf_writer_write_all(mut buf_writer bw, []u8 data)`](../../lib/std/io.wky#L264)
- [`@noalloc pub fn stack_buf_reader stack_buf_reader_new(i32 fd)`](../../lib/std/io.wky#L294)
- [`pub fn result<u64, io_err> stack_buf_reader_read(mut stack_buf_reader br, mut []u8 dst)`](../../lib/std/io.wky#L299)
