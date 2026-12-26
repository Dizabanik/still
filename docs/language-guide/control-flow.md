# Control flow

An `if (condition)` executes one branch, with an optional `else` for
the other path. The expression `condition ? yes : no` also evaluates
only one branch. Similarly, `&&` and `||` stop once the left operand
determines the answer. This matters when the right operand is only valid
under a condition, such as a division guarded by a nonzero test.

## Iteration

Here the endpoints are part of the algorithm. We want the middle two
entries and can write their half-open range directly.

```wky
pub fn i32 main() {
    [4]i32 values = {10, 20, 30, 40};
    i32 total = 0;
    for (i in 1..3) {
        total += values[i];
    }
    println("{total}");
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

## Matching a value

A `match` on tagged data can run a block or compute a value. The selected
arm can bind the payload associated with that tag. A value-producing match must
cover all variants, either with explicit arms or an `else` arm.
[Enum payload patterns](enums-and-tagged-unions.md)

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

## Scope cleanup

Cleanup at the bottom of a function is easy to skip when an early return
is introduced. A `defer` belongs to the surrounding scope and runs on
exit, including on `return`, loop exits and [error propagation](typed-errors.md).
Each loop iteration has its own body scope. Deferred actions run in reverse
registration order. A capture list determines which values are copied at
registration, as the two prints below show.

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
