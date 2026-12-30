# Printing values

[Whisky manual](../README.md) / [The language](../README.md#the-language)

The same number appears twice in the first line. `05d` asks for
decimal digits with leading zeros. `X` asks for hexadecimal.

Run this with `wky run --contracts print.wky`. The runtime's
floating-point formatter lacks a proof of trap freedom.

<!-- run: id=00042, hex=2A, ratio=3.142\n{id} is 42 -->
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
first NUL. For stderr and file descriptors, see [stream I/O](../library/streams.md).

For a format string that comes from a file, use [the text
library](../library/data.md). It can report a bad format as a typed
error. For a caller-supplied output buffer look at [core.fmt](../api/core.fmt.md).
