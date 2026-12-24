# Process arguments and exit

`std.process.arg_count()` returns the host argument count as `i32`. Index
zero is normally the program name. `std.process.arg_at(index)` returns a
`str` view of the bytes of that argument, excluding the terminating NUL.
A negative index or an index at or beyond the count traps.

```wky
fn i32 main() {
    let count = std.process.arg_count();
    for (i in 0..count) {
        println("{i}: {std.process.arg_at(i)}");
    }
    return 0;
}
```

Still also accepts `main(i32 argc, str* argv)` for sized argument views
or `main(i32 argc, char** argv)` for C argument pointers. Access via the
pointer requires `unsafe`.

Return from `main` to run lexical cleanup and set the status. If you need
to terminate from inside a call, `unsafe { std.process.exit(1); }` calls libc
`exit`. It never returns to the current function or its callers to run
their defers.
