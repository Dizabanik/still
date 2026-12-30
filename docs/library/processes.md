# What arguments did the program receive?

[Whisky manual](../README.md) / [Libraries and native code](../README.md#libraries-and-native-code)

How many arguments does `wky run --contracts args.wky -- "two words" ""`
pass to the program? The output has three lines. The program name
occupies position zero, the two words share position one and the
empty argument has position two all to itself.

The process argument list is available without an import. Here an
exclusive range from zero to `arg_count()` gives precisely the valid
indices for `arg_at(i)`. The first entry is normally the program name.
Each argument is a `str` and its byte length excludes the C terminator.

```wky
pub fn i32 main() {
    auto count = std.process.arg_count();
    for (i in 0..count) {
        println("{i}: {std.process.arg_at(i)}");
    }
    return 0;
}
```

The native entry point can also take `main(i32 argc, str* argv)` or
`main(i32 argc, char** argv)`. Access through a raw pointer requires
`unsafe`. Return from `main` to run lexical cleanup and set the status.
`unsafe { std.process.exit(1); }` terminates through libc without
unwinding Whisky scopes.

## Arguments and output of a child process

Import `std.process` for subprocess APIs. Supply the executable and a slice
of NUL-separated argument strings with the argument count. Arguments go
to the child directly. Use `proc_spawn` when you need an owned child handle
and separate reads from stdout and stderr. Finish with
`child_wait_and_close(take child)`. A separate native link needs
`wky_sys_posix`.

When output is small enough to bound in advance, `proc_run_capture` can
manage the spawn and wait together. The caller supplies mutable stdout
and stderr buffers and a timeout in milliseconds. On success the result
contains byte counts and the child's exit status.
The [process fixtures](../../scripts/test_phase9_services.py) include
capturing output and handling a timeout.

Check both outcomes of a child process. Successfully starting the
program doesn't tell you what status it returned. For repeated reads
keep the handle and drain the output streams. [Process declarations](../api/std.process.md)
