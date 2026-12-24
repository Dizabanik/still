# Control flow

Use `if (condition) { ... }`, optionally followed by `else if` or `else`.
`&&` stops at a false left operand, and `||` stops at a true left operand.
Use `condition ? yes : no` to select a value. Only the selected branch runs.

## Loops

```wky
fn i32 main() {
    [4]i32 values = {10, 20, 30, 40};
    i32 total = 0;
    for (i in 0..values.len) {
        if (values[i] == 20) { continue; }
        total += values[i];
    }
    println("{total}");
    return 0;
}
```

| Form | What it does |
| --- | --- |
| `while (condition) { ... }` | Tests the condition before each iteration. |
| `for (i in start..end) { ... }` | Visits integer indices up to but excluding `end`. Write `..=` to include it. |
| `for (value in items) { ... }` | Visits elements of an array or slice. |
| `batch (value in items) { ... }` | Uses the collection-iteration form directly. |
| `for (let i = 0; i < n; i += 1) { ... }` | Runs an initializer, a condition test, and a step after each iteration. |

`break` exits the loop. `continue` proceeds to its next iteration, including
the step for a three-part `for`.

## Match and switch

A `match` chooses one arm. It can execute a block or produce a value. Use
`else` for a fallback. A value-producing match must cover the possible inputs.

```wky
let label = match count {
    0 => "empty",
    1 => "one",
    else => "many",
};
```

For tagged values, a match can bind [the selected variant's payload](enums-and-tagged-unions.md).
C-style `switch (value)` uses `case constant:` and `default:`. Its cases
fall through unless control leaves the case. A `break` inside the switch
exits the switch.

## Scope cleanup

`defer` runs at the end of the enclosing scope, including on early return,
`break`, `continue`, or typed error propagation out of that scope.
Each loop iteration has its own body scope. Deferred actions run in reverse
registration order.

```wky
fn i32 main() {
    i32 count = 1;
    defer(count) { println("captured: {count}"); }
    defer { println("current: {count}"); }
    count = 2;
    return 0;
}
```

This prints `current: 2` followed by `captured: 1`. A capture list copies
the listed values when the defer is registered. Ordinary references to
enclosing bindings read their values when the defer runs.
