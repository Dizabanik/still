# Reading exactly two bytes

[Whisky manual](../README.md) / [Libraries and native code](../README.md#libraries-and-native-code)

A decoder might know exactly how many bytes it needs next. Make that
part of the read. Here's how to exercise it without opening a file.

<!-- run: AB -->
```wky
import std.io;

pub fn i32 main() {
    [3]u8 bytes = {65, 66, 67};
    auto reader = mem_reader_new(bytes);
    [2]u8 pair = {};
    match mem_read_exact(mut reader, bytes, mut pair) {
        ok(_) => { println("{pair[..]}"); },
        err(_) => { return 1; },
    }
    return 0;
}
```

What if we repeat the call? There's a byte left, but we asked for
**two**. Use `mem_read` when a short read is useful and examine the
returned count. The reader stores a position and a length. Pass the
same source on each call. A writer keeps a position and a capacity.

## Read and write through buffers

To go the other way, create a writer with `mem_writer_new` and pass
the destination and data to `mem_write_all`. Match the `io_err` result
to handle insufficient space. [Reader and writer signatures](../api/std.io.md)

Use `buf_reader_new(fd)` or `buf_writer_new(fd)` for a native descriptor.
For a buffered writer, call `buf_writer_flush(mut writer)` and check its
result when a write has to reach the descriptor before returning.
`stack_buf_reader_new` uses inline reader storage. A separate native link
for descriptor operations needs `wky_fs_posix`.
[I/O fixtures](../../scripts/test_phase9_io_fs_json.py)

For overlapping regions within a single buffer, pass one writable
buffer and two offsets to [`mem_move`](../api/core.mem.md). For
formatting directly into supplied storage see [core.fmt](../api/core.fmt.md).

## C strings and standard streams

Whisky's [formatted printing](../language/printing.md) writes
to stdout and knows the length of the bytes it writes. The built-in
`std.io.puts` and `std.io.eputs` follow C-string rules. In the example
below, `puts` adds a newline and the stderr call receives its own.

<!-- run: working -->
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
