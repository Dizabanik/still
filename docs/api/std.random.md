# `std.random`

[Library index](README.md) · [Guide](../library/services.md) · [Source](../../lib/std/random.wky)

`import std.random;`

## Types

- [`pub enum entropy_err { invalid_input, unavailable }`](../../lib/std/random.wky#L7)
- [`pub struct rng { pub u64 s0; pub u64 s1; pub u64 s2; pub u64 s3; }`](../../lib/std/random.wky#L12)

## Functions

- [`@noalloc pub fn rng rng_seed(u64 seed)`](../../lib/std/random.wky#L33)
- [`@noalloc pub fn u64 rng_next_u64(mut rng rng)`](../../lib/std/random.wky#L44)
- [`@noalloc pub fn u32 rng_next_u32(mut rng rng)`](../../lib/std/random.wky#L57)
- [`@noalloc pub fn u64 rng_range_u64(mut rng rng, u64 upper)`](../../lib/std/random.wky#L63)
- [`@noalloc pub fn f64 rng_next_f64(mut rng rng)`](../../lib/std/random.wky#L75)
- [`@noalloc pub fn void rng_fill_bytes(mut rng rng, mut []u8 dst)`](../../lib/std/random.wky#L81)
- [`pub fn result<i32, entropy_err> os_entropy_fill(mut []u8 dst)`](../../lib/std/random.wky#L93)
- [`pub fn result<rng, entropy_err> rng_from_os_entropy()`](../../lib/std/random.wky#L103)
