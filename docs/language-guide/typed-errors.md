# Typed errors

A search that finds nothing can return `none()`. A parser usually has
more to say: it may have found a negative quantity or a value outside the
allowed range. `result<T, E>` gives the failure a payload of its own.
Success is `ok(value)`, or `ok()` for `result<void, E>`; errors use
`err(error)`. For `option<T>`, the two constructors are `some(value)`
and `none()`.

## Propagation and recovery

The validation below is useful on its own. A second function doubles the
validated number and leaves the decision about errors to its caller.
The `try` expression accounts for both paths.

```wky
enum InputError { Negative, TooLarge }

fn result<i64, InputError> checked_input(i64 value) {
    if (value < 0) { return err(InputError.Negative); }
    if (value > 100) { return err(InputError.TooLarge); }
    return ok(value);
}

fn result<i64, InputError> doubled(i64 input) {
    auto value = try(checked_input(input));
    return ok(value * 2);
}

pub fn i32 main() {
    match doubled(21) {
        ok(value) => { println("{value}"); },
        err(problem) => { println("input outside 0..100"); },
    }
    return 0;
}
```

`try` evaluates its argument once. On success it yields the payload.
On failure it exits the current function with the corresponding error.
The function's return type must support the same failure. In `main`
the program can finally decide what to print because it matches the two
outcomes. For options, match `some(value)` and `none`, or propagate
`none` with `try` from an option-returning function.

A standalone call that returns `result<T, E>` is a compile error. Use
`_ = save();` when you intend to ignore either outcome.

To return an owner in a result, move it into the payload with
`ok(move(value))` or `err(move(error))`. The caller can take the payload
with `match move(outcome)`.

## Restore state on failure

Returning an error runs the usual scope cleanup. It does not undo a write
to a caller's field. If a function updates that field and later encounters
an error, an `errdefer` can restore the old value only on the fault path. Use
[`@strong_fault_rollback`](../compiler-and-toolchain/verification.md#state-what-changes-on-success-or-failure)
when callers need a checked rollback guarantee.
