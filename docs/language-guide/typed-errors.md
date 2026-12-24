# Typed errors

Use `option<T>` when a value can be absent, and `result<T, E>` when failure
carries an error. Create options with `some(value)` or `none()` and results
with `ok(value)` or `err(error)`. A `result<void, E>` uses `ok()` for success.

## Propagate with try

```wky
fn result<i64, i32> nonnegative(i64 input) {
    if (input < 0) { return err(7); }
    return ok(input);
}

fn result<i64, i32> doubled(i64 input) {
    let value = try(nonnegative(input));
    return ok(value * 2);
}

fn i32 main() {
    let answer = match doubled(21) {
        Ok(value) => value,
        Err(code) => -(i64)code,
    };
    println("{answer}");
    return 0;
}
```

`try(expression)` evaluates its input once and extracts the success value.
An `Err` returns from the enclosing function with a compatible result
type. A `None` propagates
through an option-returning function. You can match `Some(value)` and `None`
when you want to handle absence locally. Fallible functions must return on
every reachable path.

When a payload owns storage, use `ok(move(value))` or `err(move(error))`
to transfer a named owning value into the result. Consume an owning result
with `match move(outcome)` to take its payload into the selected arm.

## Handle an error within a function

Use `match` to handle both outcomes at the call site.

```wky
struct ReadError { i32 code; }

fn result<i64, ReadError> read_value() {
    return err(ReadError { code: 17 });
}

fn i32 main() {
    match read_value() {
        Ok(value) => { println("{value}"); },
        Err(problem) => { println("read failed: {problem.code}"); },
    }
    return 0;
}
```

Scope cleanup runs when control leaves the scope. Use `errdefer` for
cleanup or state restoration that should happen on a fault exit.
Returning an error does not by itself undo writes to a caller's data.
[Verify rollback](../compiler-and-toolchain/verification.md#state-what-changes-on-success-or-failure)
