# Control flow

[Whisky manual](../README.md) / [The language](../README.md#the-language)

Two ways of spelling almost the same thing can have very different
consequences when you're indexing an array.

<!-- run: false -->
```wky
fn bool starts_with_zero([]u8 bytes) {
    return bytes.len > 0 && bytes[0] == 0;
}

pub fn i32 main() {
    [1]u8 a = {0};
    println("{starts_with_zero(a[0..0])}");
    return 0;
}
```

`&&` stops at the first false operand. Exchange the operands and
we'll read past the end before testing the length. `||` stops at
the first true one. Both `if (condition) { ... } else { ... }` and
`condition ? yes : no` run only the selected branch. You can omit an
`else` on a statement.

When you want a value, write `i32 high = if (a > b) { a } else { b };`.
Each branch ends with an expression. The semicolon goes after the
whole assignment. See [using `if` in a specification](math.md).

## Iteration

Here the endpoints are part of the algorithm. We want the middle two
entries and can write their half-open range directly.

<!-- run: 20\n30 -->
```wky
pub fn i32 main() {
    [4]i32 values = {10, 20, 30, 40};
    for (i in 1..3) {
        println("{values[i]}");
    }
    return 0;
}
```

| Form | Use |
| --- | --- |
| `for (i in start..end)` | Iterate indices up to the excluded end. Use `..=` to include it. |
| `for (item in values)`, `batch (item in values)` | Visit collection elements directly. |
| `while (condition)` | Repeat until a condition fails. |
| `for (auto i = 0; i < n; i += 1)` | Supply your own initializer, test and step. |

`break` exits the loop. `continue` skips the remainder of the current
iteration and still runs the step in a three-part `for`.

To edit elements use `for (mut x in mut values)`. To take ownership
of successive elements from a vector, use `for (take u32 x in take values)`
with the appropriate element type. Don't use the consumed vector after
the loop. [Ranges](../sequences/reference.md) and [pull iterators](../sequences/iterators.md)
have different rules for these bindings.

## Matching a value

A `match` on tagged data can run a block or compute a value. The selected
arm can bind the payload associated with that tag. A value-producing match must
cover all variants, either with explicit arms or an `else` arm.
[Enum payload patterns](variants.md)

Use `switch` for cases selected by a scalar constant. Execution falls
through to the next case unless a control transfer such as `break`
leaves the switch.

```wky
fn str label(i32 count) {
    switch (count) {
        case 0: return "empty";
        case 1: return "one";
        default: return "many";
    }
    return "many";
}
```

An [`else` block on a result or option](propagation.md#skipping-a-missing-reading)
can leave the current path with `return`, `break` or `continue`. A
failure branch that reaches the end of the block is rejected because
there would be no success value to bind.

## Scope cleanup

Cleanup at the bottom of a function is easy to skip when an early return
is introduced. A `defer` belongs to the surrounding scope and runs on
exit, including on `return`, loop exits and [error propagation](errors.md).
Each loop iteration has its own body scope. Deferred actions run in reverse
registration order. A capture list determines which values are copied at
registration, as the two prints below show.

<!-- run: final value 2\nregistered value 1 -->
```wky
pub fn i32 main() {
    i32 count = 1;
    defer(count) { println("registered value {count}"); }
    defer { println("final value {count}"); }
    count = 2;
    return 0;
}
```

The second defer reads `2` at scope exit. The capture list on the first
defer copies `count` at registration, so it prints `1`.
