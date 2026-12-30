# SIMD operations

[Whisky manual](../README.md) / [The language](../README.md#the-language)

[Start with a masked loop](simd.md). A vector type gives both the
element type and the number of lanes. `simd<f32, 4>` and `f32x4`
denote the same type. `u8xN` follows the target. A `mask16` records
sixteen true or false results. See [lane types and targets](simd.md) for available widths.

## Moving data

| Expression | Result |
| --- | --- |
| `u32x4 v = 7;` | Four sevens |
| `u32x4 i = 0..4;` | Consecutive indices |
| `u8x16 hex = "0123456789abcdef";` | One byte per lane |
| `v.lo`, `v.hi` | Lower and upper halves |
| `v[::-1]`, `v[1::2]` | Reversed lanes, odd lanes |
| `v[i => i ^ 1]` | Swap adjacent lanes |
| `(v,w)[0,4,1,5]` | Interleave the first two lanes from each four-lane vector |
| `hex[bytes >> 4]` | Table lookup using the upper nibble of each byte |
| `data[indices]` | Gather at vector indices |
| `data[indices] = values;` | Scatter in ascending lane order. For repeated indices the later lane wins. |
| `bytes[mask] = '_';` | Write only the selected lanes |
| `mask ? a : b` | Select a value per lane |

Constant shuffle positions must exist. For dynamic lookup and indexed
memory access the indices must be in bounds. In a verified `@no_abort`
function you'll need to establish those bounds for the relevant lanes.
A mask can't undo an out-of-bounds load that already happened.

## Why widen before multiplying?

```wky
pub fn u8x16 grayscale(u8x16 r, u8x16 g, u8x16 b) {
    u16x16 y = wide(r)*77 + wide(g)*150 + wide(b)*29;
    return narrow<u8>(y >> 8);
}
```

The coefficients add to 256. Even pure white gives at most 65280 before the shift, which
fits in sixteen bits. Shifting by eight gives at most 255. That's why
`narrow<u8>` is safe here. Use `narrow_sat<u8>` if you really want
out-of-range values clipped.

## Processing whole blocks

Each iteration consumes 48 bytes of interleaved RGB data and writes
16 grayscale values. The caller must supply exactly three input bytes
per output pixel and a whole number of blocks.

```wky
pub fn void grayscale([]u8 rgb, mut []u8 gray)
    requires rgb.len == 3 * gray.len && gray.len % 16 == 0
{
    for (u64 i = 0; i < gray.len; i += 16) {
        auto (r, g, b) = unzip3<u8x16>(rgb[3*i..]);
        u16x16 y = wide(r)*77 + wide(g)*150 + wide(b)*29;
        gray[i..] = narrow<u8>(y >> 8);
    }
}
```

The two requirements in `grayscale.wky` have different jobs.
One relates the input length to the output length. The other
ensures the loop never needs a partial vector.

`i` counts pixels, so the input offset is `3*i`. Still recognizes the
[counted loop](../verification/loops.md#writing-every-byte-of-a-slice)
during contract checking. This example declares input requirements.
It doesn't ask for a proof of the output values. The [SIMD tests](../../scripts/test_simd.py)
compare them with a scalar calculation and inspect the generated IR.

For a partial final row, handle the remainder separately or use an
appropriate [masked loop](simd.md). For floating-point reductions
check the rounding consequences before enabling `@fp_reassoc`.

[NEON](../api/std.simd.neon.md) · [AVX2](../api/std.simd.avx2.md) · [AVX-512](../api/std.simd.avx512.md)
