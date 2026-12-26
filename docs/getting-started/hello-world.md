# A first Whisky program

Whisky starts execution in `main`. Here it computes a value, interpolates
it into a line of output, and returns a successful process status.

```wky
pub fn i32 main() {
    auto count = 2 + 3;
    println("Whisky counted to {count}.");
    return 0;
}
```

`auto` asks Still to infer the type from the initializer. In
`fn i32 main()`, `i32` is the return type. The braces inside the string
evaluate the expression when `println` runs.

For a program at `hello.wky`, the build and its output look like this.

```console
$ still hello.wky -o hello
$ ./hello
Whisky counted to 5.
```

`still --check hello.wky` runs the compiler's checks without linking.
For instance, an undeclared name in place of `count` is diagnosed during
this check. If a diagnostic includes a code, `still --explain` can
describe what it means.

[Function declarations](../language-guide/functions-and-operators.md) ·
[Binding syntax](../language-guide/basic-types-and-variables.md) ·
[Formatted output](../language-guide/formatted-io.md)
