# Bindings and types

The type of a binding is fixed when you declare it. In this example,
the storage for `flags` is exactly one byte. The type of `name` follows
from the string initializer.

```wky
u8 flags = 0b1100_0000;
auto name = "Whisky";
auto first = 2, second = first + 3;
const i64 LIMIT = 64;
```

`second` can refer to `first` because declarations on the same line
initialize from left to right. Ordinary bindings can be reassigned.
`const` prevents reassignment and protects inline fields and elements.
An [access mode](../compiler-and-toolchain/mir.md#choose-parameter-access)
controls writes through a borrow.

| Type | Literals and uses |
| --- | --- |
| `i8`, `i16`, `i32`, `i64`, `i128` | Signed integers such as `-42`. `int` is an alias for `i32`. `i128` spans `-2^127` through `2^127 - 1`. |
| `u8`, `u16`, `u32`, `u64`, `u128` | Unsigned integers for bytes, masks and nonnegative quantities. `u128` spans `0` through `2^128 - 1`. |
| `f16`, `bf16`, `f32`, `f64` | Examples include `1.5f16`, `1.25bf16`, `0.25f32` and `2.5e-2`. Unsuffixed floating-point literals infer `f64`. |
| `bool` | `true` and `false` |
| `char` | Character literals such as `'a'`, `'\n'` and `'\0'` |
| `str` | Address and byte length, as in `"hello"` |

Integer literals support decimal, hexadecimal (`0x`), binary (`0b`), octal
(`0o`) and digit separators up to `u128::MAX` (and `-170141183460469231731687303715884105728`
for `i128`). Both `i128` and `u128` have size 16 bytes and alignment 16 bytes,
and work with `atomic<i128>`/`atomic<u128>` (requiring `CMPXCHG16B` on x86-64),
`i128xN`/`u128xN` SIMD lanes, iterator `.sum()`, Lean 4 `BitVec 128` export,
range optimization, loop-accumulator inference, and counterexample replay.
Use `alias Id = u64;` to give an existing type another name.
Use `//` for line comments.

## Overflow and conversion

Ordinary addition, subtraction and multiplication trap when the result
falls outside the type's range. This applies to signed and unsigned
integers. In code such as a ring counter you can request wraparound with
`wrap_add` or its subtraction and multiplication
variants. The `sat_*` operations clamp to the type's limits. Division and
shifts have their own validity checks.

Integer comparisons use numeric values across signed and unsigned types.
For example, a negative signed integer is less than any unsigned integer.

The compiler can convert numbers at typed boundaries such as assignments
and calls. A cast such as `(i32)value` selects the target and retains
checked conversion rules. Use a named conversion such as `lossy_u8(value)`
when discarding information is intended. [Floating-point attributes](functions-and-operators.md#attributes)

## Derived bindings

A normal initializer runs once. Suppose `next` should always be one
more than the current `count`. An `orbit` binding evaluates the expression
on each read, using the names in scope at the declaration.

```wky
pub fn i32 main() {
    i32 count = 2;
    orbit i32 next := count + 1;
    println("{next}");
    count = 10;
    println("{next}");
    return 0;
}
```

The two reads print `3` and `11`. Orbit expressions cannot have side
effects. Calls in them need verified purity.

## Refinement types

If several APIs require a positive price, each can take a `Price`.
The predicate is then checked when a price enters the type, and callers
can pass the checked value between those APIs.

```wky
type Price = u64 where it > 0;

@no_abort
pub fn u64 raw_price(Price price)
    ensures result > 0
{
    return price;
}
```

`it` is the candidate value. A checked construction or conversion into
`Price` must satisfy the predicate. The verifier can use it inside
`raw_price`. At sites that require a runtime refinement check, a failed
predicate traps. Use a [typed result](typed-errors.md) when invalid input
should be handled by the caller.
