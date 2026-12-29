# `core.testing`

[Library index](README.md) · [Guide](../tools/testing.md) · [Source](../../lib/core/testing.wky)

`import core.testing;`

## Types

- [`pub struct test_rng { pub u64 state; }`](../../lib/core/testing.wky#L4)
- [`pub struct fault_script { pub u64 fail_at; pub u64 calls; pub u64 failures; }`](../../lib/core/testing.wky#L31)
- [`pub struct shrink_result { pub bool found; pub u64 value; pub u64 steps; }`](../../lib/core/testing.wky#L52)

## Functions

- [`@noalloc pub fn test_rng rng_seed(u64 seed)`](../../lib/core/testing.wky#L8)
- [`@noalloc pub fn u64 rng_next_u64(mut test_rng rng)`](../../lib/core/testing.wky#L14)
- [`@noalloc pub fn u64 rng_range_u64(mut test_rng rng, u64 bound)`](../../lib/core/testing.wky#L25)
- [`@noalloc pub fn fault_script fault_script_init(u64 fail_at)`](../../lib/core/testing.wky#L37)
- [`@noalloc pub fn bool fault_script_should_fail(mut fault_script fs)`](../../lib/core/testing.wky#L42)
- [`pub fn shrink_result shrink_u64(u64 initial_fail, callback<bool, u64> fails)`](../../lib/core/testing.wky#L60)
