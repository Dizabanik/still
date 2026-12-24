# Streams

Use `print` and `println` for length-aware [formatted output](../language-guide/formatted-io.md).
The dotted stream functions use C-string semantics.

| Call | Behavior |
| --- | --- |
| `std.io.puts(text)` | Calls libc `puts` on stdout and appends a newline. |
| `std.io.eputs(text)` | Measures a NUL-terminated string and writes those bytes directly to stderr. Add `\n` yourself if you want a newline. |

```wky
import stdc;

fn i32 main() {
    unsafe {
        std.io.puts("working");
        std.io.eputs("example diagnostic\n");
    }
    return 0;
}
```

Pass a NUL-terminated string, such as a literal in the example. An arbitrary
slice may have no terminator at its end. These calls stop at the first NUL.
The stderr wrapper returns the string length, so its return value does not
report short writes or I/O errors. Stdout can still have buffered data when
the stderr write occurs.
