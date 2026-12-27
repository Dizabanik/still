# Streams

Whisky's [formatted printing](../language-guide/formatted-io.md) writes
to stdout and knows the length of the bytes it writes. The built-in
`std.io.puts` and `std.io.eputs` follow C-string rules. In the example
below, `puts` adds a newline and the stderr call receives its own.

```wky
import stdc;

pub fn i32 main() {
    unsafe {
        std.io.puts("working");
        std.io.eputs("example diagnostic\n");
    }
    return 0;
}
```

These calls expect a readable NUL terminator and stop there. A slice of a
larger buffer may have no terminator at its end. The stderr helper's
return value is the string length, which cannot report a short write.
Buffered stdout can appear after a direct stderr write.

## Read and write through buffers

A parser or serializer often needs to advance through a buffer and
report a short input or output. In [`std/io.wky`](../../lib/std/io.wky),
`mem_reader_new` and `mem_writer_new` keep those cursors over
caller-owned slices. Pass the
source and destination into `mem_read`, `mem_read_exact` or
`mem_write_all`. Match the `io_err` result for short input or insufficient
space. This API is useful for parsing a bounded record in memory.

Use `buf_reader_new(fd)` or `buf_writer_new(fd)` for a native descriptor.
For a buffered writer, call `buf_writer_flush(mut writer)` and check its
result when a write has to reach the descriptor before returning.
`stack_buf_reader_new` uses inline reader storage. A separate native link
for descriptor operations needs `wky_fs_posix`.
[I/O fixtures](../../scripts/test_phase9_io_fs_json.py)
