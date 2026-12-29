# `core.bits`

[Library index](README.md) · [Guide](../library/data.md) · [Source](../../lib/core/bits.wky)

`import core.bits;`

## Functions

- [`@noalloc pub fn bool is_power_of_two_u64(u64 x) ensures return == (x != 0 && (x & (x - 1)) == 0)`](../../lib/core/bits.wky#L4)
- [`@noalloc pub fn bool is_power_of_two_u32(u32 x) ensures return == (x != 0 && (x & (x - 1)) == 0)`](../../lib/core/bits.wky#L12)
- [`@noalloc pub fn u32 rotl32(u32 x, u32 n)`](../../lib/core/bits.wky#L20)
- [`@noalloc pub fn u32 rotr32(u32 x, u32 n)`](../../lib/core/bits.wky#L27)
- [`@noalloc pub fn u64 rotl64(u64 x, u64 n)`](../../lib/core/bits.wky#L34)
- [`@noalloc pub fn u64 rotr64(u64 x, u64 n)`](../../lib/core/bits.wky#L41)
- [`@noalloc pub fn u32 bswap32(u32 x)`](../../lib/core/bits.wky#L48)
- [`@noalloc pub fn u64 bswap64(u64 x)`](../../lib/core/bits.wky#L56)
- [`@noalloc pub fn u32 popcount_u32(u32 x)`](../../lib/core/bits.wky#L63)
- [`@noalloc pub fn u32 popcount_u64(u64 x)`](../../lib/core/bits.wky#L74)
- [`@noalloc pub fn u32 clz_u32(u32 x)`](../../lib/core/bits.wky#L85)
- [`@noalloc pub fn u32 clz_u64(u64 x)`](../../lib/core/bits.wky#L98)
- [`@noalloc pub fn u32 ctz_u32(u32 x)`](../../lib/core/bits.wky#L106)
- [`@noalloc pub fn u32 ctz_u64(u64 x)`](../../lib/core/bits.wky#L119)
- [`@noalloc pub fn u64 next_power_of_two_u64(u64 x)`](../../lib/core/bits.wky#L128)
