# Formatted printing

A line of output can mix text and values. Within a print literal, Still
evaluates the expression in each pair of braces and formats the result
according to its type. In the first line below, the same integer appears
in decimal and in hexadecimal. The format after the colon accounts for
the difference.

```wky
pub fn i32 main() {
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

| Format | Meaning |
| --- | --- |
| `{value}` | Default for the value's type |
| `{value:5d}`, `{value:05d}` | Minimum integer width, with space or zero padding |
| `{value:x}`, `{value:X}` | Lowercase or uppercase hexadecimal |
| `{value:.2f}` | Fixed-point with two digits after the decimal |
| `{{`, `}}` | A literal brace |

`{value}`, `{value:x}`, `{value:X}`, and width/padding formats (`{value:041u}`,
`{value:041d}`) also support `i128` and `u128`.
`print` writes without a trailing newline. `println` adds one, and
`println()` emits an empty line. These calls use buffered stdout. A byte
array, byte slice or string contributes its length, so they can write
embedded NUL bytes.
Printing a raw character pointer requires `unsafe` and reads up to the
first NUL. For stderr and file descriptors, see [stream I/O](../stdlib/std-io.md).
