# What should the caller do with an error?

[Whisky manual](../README.md) / [The language](../README.md#the-language)

If a search misses, `none()` is often all we need. For a quantity
outside its allowed range the caller might want to explain *which*
limit was crossed. We'll give that error a type of its own.

<!-- run: 42 -->
```wky
enum InputError { Negative, TooLarge }

fn result<i32, InputError> checked_input(i32 value) {
    if (value < 0) { return err(InputError.Negative); }
    if (value > 100) { return err(InputError.TooLarge); }
    return ok(value);
}

fn result<i64, InputError> doubled(i32 input) {
    auto value = try(checked_input(input));
    return ok((i64)value * 2);
}

pub fn i32 main() {
    match doubled(21) {
        ok(value) => { println("{value}"); },
        err(problem) => { println("input outside 0..=100"); },
    }
    return 0;
}
```

There are three different decisions here. `checked_input` decides what
counts as invalid. `doubled` has nothing useful to say about an error,
so `try` sends it back to its own caller. `main` decides what the user
sees. Try changing `21` to `-1`. No multiplication takes place.

Why cast before multiplying? Twice any `i32` fits in an `i64`.
The arithmetic is safe even if we later raise the limit in `checked_input`.

## Choosing the result type

| Return type | Construct success | Other outcome | Patterns |
| --- | --- | --- | --- |
| `option<T>` | `some(value)` | `none()` | `some(v)`, `none` |
| `result<T, E>` | `ok(value)` | `err(error)` | `ok(v)`, `err(e)` |
| `result<void, E>` | `ok()` | `err(error)` | Match the success or handle the error |

`try(expr)` evaluates `expr` once. The enclosing function must be able
to return the corresponding failure. For different error types, a
single [`@from` variant](propagation.md#one-error-type-for-the-caller)
can wrap the error automatically. Use [`else (e)`](propagation.md#when-the-call-site-matters)
to add context at the call site, or `else { continue; }` to skip a
missing value in a loop. Use `match` when both outcomes need work.

A standalone call that returns `result<T, E>` is a compile error. Use
`_ = save();` when you intend to ignore either outcome.

To return an owner in a result, move it into the payload with
`ok(move(value))` or `err(move(error))`. The caller can take the payload
with `match move(outcome)`.

## Does error code zero mean success?

A tagged `result` distinguishes `ok` from `err` by its tag. Even the
first variant of an error enum, with tag zero, is a valid failure.

```wky
enum InputError { Empty, TooLong }

@no_abort
pub fn result<u8, InputError> fail() {
    return err(InputError.Empty);
}
```

The verifier does not require the payload of a tagged result or fault
to be a nonzero integer. The [integer status convention](../verification/state.md#make-the-two-outcomes-explicit)
does require a nonzero code in `err(code)` because zero denotes success.

## Restore state on failure

Returning an error runs the usual scope cleanup. It does not undo a write
to a caller's field. If a function updates that field and later encounters
an error, an `errdefer` can restore the old value only on the fault path. Use
[`@strong_fault_rollback`](../verification/state.md)
when callers need a checked rollback guarantee.

## Can I just let it trap?

A bug inside a calculation and a request for a missing file are
different situations. If the caller should be able to retry, use a
typed result. A runtime trap doesn't run a recovery arm. If a trap
would be unacceptable even for a bug, add [`@no_abort`](../verification/intro.md)
and check what the prover can establish.
