# Names and numbers

[Whisky manual](../README.md) / [The language](../README.md#the-language)

A pixel has intensity 250. Turn it up by 10. Should that give us 260,
255, 4, or an error? All four are reasonable answers to slightly
different questions. Let's get the first three in the same program.

<!-- run: 260 255 4 -->
```wky
pub fn i32 main() {
    u8 pixel = 250;
    u8 delta = 10;
    u16 wide = (u16)pixel + (u16)delta;
    u8 clipped = pixel +| delta;
    u8 wrapped = pixel +% delta;
    println("{wide} {clipped} {wrapped}");
    return 0;
}
```

An ordinary `u8` addition checks that the result fits. In this example
it would trap. Widen **before** doing the calculation to keep the whole
answer. Saturating arithmetic (`+|`, `-|`, `*|`) stops at the limit.
Wrapping arithmetic (`+%`, `-%`, `*%`) discards the overflow. The named
forms include `wrap_add`, `wrap_sub`, `wrap_mul` and the corresponding
`sat_` functions.

For a counter that should never reach its limit, [ask Still to prove
that](../verification/intro.md).

## Declaring a name

<!-- run: 5 -->
```wky
pub fn i32 main() {
    u8 flags = 0b1100_0000;
    auto name = "Whisky";
    auto first = 2, second = first + 3;
    const i64 LIMIT = 64;
    println("{second}");
    return 0;
}
```

These declarations can also appear at module scope. During global
initialization Still can use the value just assigned to `first` to
check `first + 3`. A later write to a mutable global changes what
subsequent code may assume about it.

`auto` asks for inference once. You can assign another value of the
same type later. Initializers on one line run left to right. `const`
prevents reassignment and changes to inline fields and elements.
[Borrow modes](../ownership/reference.md) control writes through a
reference. Inside a function, `local [64]u8 scratch = {};` declares
local scratch storage.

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
and work with [`atomic<i128>`/`atomic<u128>`](../concurrency/checks.md#atomics-and-memory-order) (requiring `CMPXCHG16B` on x86-64),
[`i128xN`/`u128xN` SIMD lanes](../performance/simd.md), iterator `.sum()`, Lean 4 `BitVec 128` export,
range optimization, loop-accumulator inference, and counterexample replay.
Use `alias Id = u64;` to give an existing type another name.
Use `//` for line comments.

## Overflow and conversion

Integer division and remainder check zero divisors and the signed
minimum divided by minus one. A shift count must be nonnegative and
strictly less than the width of the left operand. Still rejects an
invalid constant shift at compile time. Signed
and unsigned comparisons compare numeric values, so a negative integer
is smaller than an unsigned one.

A numeric assignment, argument or cast may require a range check.
`(u8)n` can fail. `lossy_u8(n)` explicitly permits loss. In particular,
a cast doesn't retroactively widen an expression inside its parentheses.
See [128-bit products](../performance/quotes.md) and [floating-point
permissions](functions.md#attributes).

Casts are also available [in contracts](../verification/intro.md#casts-in-contracts).
For example, `ensures result == (u128)x` specifies a widened result.

## Derived bindings

Why does the second print give a different answer? No one assigned
anything to `next`.

<!-- run: 3\n11 -->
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

`orbit` re-evaluates the expression at each read using the names bound
at its declaration. Calls must be pure. If you meant to remember the
old value, use an ordinary initializer.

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
predicate traps. Use a [typed result](errors.md) when invalid input
should be handled by the caller.
