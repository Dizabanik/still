# Counting spaces one vector at a time

[Whisky manual](../README.md) / [The language](../README.md#the-language)

If a buffer has 17 bytes and our machine reads 16 at once, what do
we do with the last byte? We'll use a mask to say which lanes belong
to the input. First, here's a vector small enough to print the sum.

## A vector as a value

A vector is an ordinary value in a function. Here the type annotation
on `lanes` selects a four-element load and `+` acts lane by lane. The
source slice must cover the four elements.

An explicit range such as `prices[i..+4]` must have exactly four elements
for an `f32x4` load or store. The compiler checks a known range length at
build time and checks a dynamic range at runtime. In `prices[i..]` the
vector type supplies the length from the starting offset.

Use `wky run --contracts lanes.wky`. The runtime function that
prints an `f64` doesn't have a proof of trap freedom.

<!-- run: 20 -->
```wky
pub fn i32 main() {
    [4]f32 prices = {1.0f32, 2.0f32, 3.0f32, 4.0f32};
    f32x4 lanes = prices[0..];
    f32x4 doubled = lanes + lanes;
    println("{doubled.sum()}");
    return 0;
}
```

The reduction prints `20`. Vector types cover `i8`, `u8`, `i16`, `u16`,
`i32`, `u32`, `i64`, `u64`, `i128`, `u128`, `f32`, and `f64` (including
`i128x2`/`u128x2` and `i128xN`/`u128xN`, plus `wide()` from `i64`/`u64` lanes).
A scalar initializer broadcasts to all lanes
and a range can initialize a vector of indices. For integer lanes,
ordinary checked operations can trap on overflow. Saturation (`+|`)
is useful for quantities like pixel intensity. Wrapping (`+%`) is
useful when the lane width is also the modulus.

For instance, `0..2` gives these two 128-bit lanes the values 0 and 1.

<!-- run: 1 -->
```wky
pub fn i32 main() {
    i128x2 iota = 0..2;
    println("{iota.sum()}");
    return 0;
}
```

## Handle the final partial vector

The byte count need not be a multiple of the vector width. In the last
iteration only some lanes may correspond to input bytes. Vector iteration
provides a mask, `live`, for those lanes. Intersecting it with the
comparison prevents the count from including padding.

```wky
fn u64 count_spaces([]u8 text) {
    u64 count = 0;
    for (u8xN chunk, live in text) {
        count += (live & (chunk == ' ')).count();
    }
    return count;
}
```

Use `wky check --contracts spaces.wky` to check this function.
The default check needs more information to prove this vector loop
terminates. The loop handles a short tail and an empty slice without
a separate scalar loop. Other mask queries include `.any()`, `.all()`, `.first()` and
`.bits()`.

Use `v[::-1]` to reverse lanes, `v[::2]` to pick alternating lanes,
and `v[3,2,1,0]` for explicit shuffle indices. The compiler checks
constant shuffle indices. Table lookup, gather and scatter use
vector indices and have their own bounds rules.

## Choose a target

Set `--simd-target=<neon|sse4.2|avx2|avx512f>` when the deployment
target is known. Use the fixed-width types when the algorithm requires a
specific lane count. Target-specific wrappers in `lib/std/simd` require
a matching `@target(...)` context. Ensure the machine that runs the
program supports the selected instructions.
[SIMD examples and negative checks](../../scripts/test_simd.py)

## Try a different comparison

Count zero bytes instead of spaces. This makes the mask particularly
important. Inactive lanes filled with zero would otherwise look just
like matches. Test empty input, a short slice, exactly one vector and
one byte more. [A native byte scan](../../bench/systems/bench.wky)
uses the same pattern for newlines.

[Shuffle and arithmetic reference](vectors.md) · [Target wrappers](../api/README.md)
