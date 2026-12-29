# `core.numeric`

[Library index](README.md) · [Guide](../library/data.md) · [Source](../../lib/core/numeric.wky)

`import core.numeric;`

## Types

- [`pub enum numeric_err { overflow, underflow, div_by_zero, invalid_alignment }`](../../lib/core/numeric.wky#L5)

## Functions

- [`@noalloc pub fn result<u64, numeric_err> checked_add_u64(u64 a, u64 b)`](../../lib/core/numeric.wky#L12)
- [`@noalloc pub fn result<u64, numeric_err> checked_sub_u64(u64 a, u64 b)`](../../lib/core/numeric.wky#L19)
- [`@noalloc pub fn result<u64, numeric_err> checked_mul_u64(u64 a, u64 b)`](../../lib/core/numeric.wky#L25)
- [`@noalloc pub fn result<u64, numeric_err> checked_byte_count(u64 count, u64 elem_size)`](../../lib/core/numeric.wky#L33)
- [`@noalloc pub fn result<u64, numeric_err> checked_next_power_of_two_u64(u64 x)`](../../lib/core/numeric.wky#L38)
- [`@noalloc pub fn result<u64, numeric_err> align_down_u64(u64 val, u64 align)`](../../lib/core/numeric.wky#L48)
- [`@noalloc pub fn u64 sat_add_u64(u64 a, u64 b)`](../../lib/core/numeric.wky#L54)
- [`@noalloc pub fn u64 sat_sub_u64(u64 a, u64 b)`](../../lib/core/numeric.wky#L60)
- [`@noalloc pub fn u64 wrap_add_u64(u64 a, u64 b)`](../../lib/core/numeric.wky#L65)
- [`@noalloc pub fn u64 wrap_sub_u64(u64 a, u64 b)`](../../lib/core/numeric.wky#L72)
- [`@noalloc pub fn u64 wrap_mul_u64(u64 a, u64 b)`](../../lib/core/numeric.wky#L79)
- [`@noalloc pub fn u64 midpoint_u64(u64 a, u64 b)`](../../lib/core/numeric.wky#L90)
- [`@noalloc pub fn u64 clamp_u64(u64 x, u64 lo, u64 hi)`](../../lib/core/numeric.wky#L95)
- [`@noalloc pub fn i64 sign_i64(i64 x)`](../../lib/core/numeric.wky#L102)
- [`@noalloc pub fn result<i64, numeric_err> floor_div_i64(i64 a, i64 b)`](../../lib/core/numeric.wky#L109)
- [`@noalloc pub fn result<u64, numeric_err> ceil_div_u64(u64 num, u64 den)`](../../lib/core/numeric.wky#L121)
- [`@noalloc pub fn result<u64, numeric_err> align_padding_u64(u64 addr, u64 align)`](../../lib/core/numeric.wky#L130)
- [`@noalloc pub fn result<u64, numeric_err> align_up_u64(u64 val, u64 align)`](../../lib/core/numeric.wky#L142)
- [`@noalloc pub fn result<i64, numeric_err> checked_neg_i64(i64 x)`](../../lib/core/numeric.wky#L148)
- [`@noalloc pub fn result<u64, numeric_err> abs_i64(i64 x)`](../../lib/core/numeric.wky#L155)
- [`@noalloc pub fn result<i64, numeric_err> checked_div_i64(i64 a, i64 b)`](../../lib/core/numeric.wky#L163)
- [`@noalloc pub fn u64 gcd_u64(u64 a, u64 b)`](../../lib/core/numeric.wky#L171)
- [`@noalloc pub fn result<u64, numeric_err> lcm_u64(u64 a, u64 b)`](../../lib/core/numeric.wky#L183)
- [`@noalloc pub fn result<u64, numeric_err> mul_div_u64(u64 a, u64 b, u64 d)`](../../lib/core/numeric.wky#L192)
- [`@noalloc pub fn u64 isqrt_u64(u64 x)`](../../lib/core/numeric.wky#L235)
- [`@noalloc pub fn u64 min_u64(u64 a, u64 b) ensures return <= a && return <= b && (return == a || return == b)`](../../lib/core/numeric.wky#L256)
- [`@noalloc pub fn u64 max_u64(u64 a, u64 b) ensures return >= a && return >= b && (return == a || return == b)`](../../lib/core/numeric.wky#L263)
