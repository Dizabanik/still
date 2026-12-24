# Formatted printing

`println(value)` writes a value and a newline. `print(value)` writes a value
without adding a newline. Use `println()` for an empty line.

Within a print call, braces in a string literal can enclose an expression.
Still compiles the formatting into typed print calls. The expressions run
when the program reaches the print statement.

```wky
fn i32 main() {
    i32 id = 42;
    f64 ratio = 3.14159265;
    println("id={id:05d}, hex={id:X}, ratio={ratio:.3f}");
    println("{{id}} is {id}");
    return 0;
}
```

```text
id=00042, hex=2A, ratio=3.142
{id} is 42
```

| Form | Formatting |
| --- | --- |
| `{value}` | Default format for the value's type |
| `{value:.2f}` | Fixed-point with two digits after the decimal |
| `{value:5d}`, `{value:05d}` | Minimum integer width, padded with spaces or zeros |
| `{value:x}`, `{value:X}` | Lowercase or uppercase hexadecimal |
| `{{`, `}}` | Literal brace |

Byte arrays, byte slices and strings print using their length, including
embedded NUL bytes. Printing a raw character pointer requires `unsafe` and
scans a NUL-terminated C string. Output uses Whisky's buffered stdout path.
See [stream functions](../stdlib/std-io.md) when writing to stderr or
passing a C string to libc.
