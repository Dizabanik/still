# Bindings and types

Write a type before the name when you want to specify it. Use `let` with an
initializer to infer the type. Both forms give the binding a fixed type.

```wky
i32 count = 0;
let name = "Whisky";
let first = 2, second = first + 3;
const i64 LIMIT = 64;
```

Ordinary bindings can be reassigned. Comma-separated declarations initialize
left to right. `const` protects a binding and any inline fields or array
elements it contains. For access through a reference or slice, use the
access mode that matches the operation.
[Parameter access modes](../compiler-and-toolchain/mir.md#choose-parameter-access)

## Scalars and literals

| Type | Examples |
| --- | --- |
| Signed integers `i8`, `i16`, `i32`, `i64` | `-42`, `1_000_000`. `int` is an alias for `i32`. |
| Unsigned integers `u8`, `u16`, `u32`, `u64` | `u8 mask = 0b1100_0000;` |
| Floating point `f16`, `bf16`, `f32`, `f64` | `1.5f16`, `1.25bf16`, `0.25f32`, `2.5e-2` |
| `bool` | `true`, `false` |
| `char` | `'a'`, `'\n'`, `'\0'` |
| `str` | `"hello"`. Holds an address and a byte length. |

Unsuffixed floating-point literals infer `f64`. Integers can be decimal,
hexadecimal (`0x`), binary (`0b`), or octal (`0o`). Use `alias NewName =
ExistingType;` to name an existing type. Write comments with `//`.

## Arithmetic and conversions

Signed addition, subtraction and multiplication check for overflow. Unsigned
arithmetic wraps at its type's width. Invalid integer division and shift counts
can trap. Use `wrap_add`, `wrap_sub` and `wrap_mul` when you want explicit
wrapping. The corresponding `sat_*` operations clamp to the type's range.

Still accepts numeric conversions in assignments, calls and other typed
contexts. A cast such as `(i32)value` makes the target explicit and retains
the compiler's checked conversion rules. Use a named conversion such as
`lossy_u8(value)` when you mean to discard information. Floating-point
reassociation, contraction and finite-only assumptions have separate
[function attributes](functions-and-operators.md#attributes).

## Derived bindings

`orbit name := expression;` gives a name to a read-only expression that runs
each time you read it. Its dependencies resolve in the scope where you
declared it. An explicit type goes before the name.

```wky
fn i32 main() {
    i32 count = 2;
    orbit i32 next := count + 1;
    println("{next}");
    count = 10;
    println("{next}");
    return 0;
}
```

This prints `3` and then `11`. Orbit expressions must be free of side effects
and can call functions whose purity Still has verified.
