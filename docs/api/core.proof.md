# `core.proof`

[Library index](README.md) · [Guide](../verification/loops.md) · [Source](../../lib/core/proof.wky)

These are proof declarations. They have no runtime entry points.

## Functions

- [`spec fn bool is_pow2_spec(u64 x)`](../../lib/core/proof.wky#L5)
- [`spec fn u64 min_spec(u64 a, u64 b)`](../../lib/core/proof.wky#L9)
- [`spec fn u64 max_spec(u64 a, u64 b)`](../../lib/core/proof.wky#L13)
- [`@lemma_version("1.0.0") proof fn void lemma_min_le_both(u64 a, u64 b) ensures min_spec(a, b) <= a && min_spec(a, b) <= b`](../../lib/core/proof.wky#L17)
- [`@lemma_version("1.0.0") proof fn void lemma_max_ge_both(u64 a, u64 b) ensures max_spec(a, b) >= a && max_spec(a, b) >= b`](../../lib/core/proof.wky#L23)
- [`@lemma_version("1.0.0") proof fn void lemma_add_comm_u64(u64 a, u64 b) requires a <= 18446744073709551615 - b ensures a + b == b + a`](../../lib/core/proof.wky#L29)
- [`@lemma_version("1.0.0") proof fn void lemma_ceil_div_exact_bound(u64 num, u64 den) requires den > 0 && den <= 4096 && (den & (den - 1)) == 0 && num > 0 && num <= 18446744073709551615 - den ensures (((num - 1) / den) + 1) * den >= num`](../../lib/core/proof.wky#L38)
- [`@lemma_version("1.0.0") proof fn void lemma_div_mod_identity_u32(u32 num, u32 den) requires den > 0 && num > 0 && den <= 16 && num <= 65536 ensures ((num - 1) / den) * den + ((num - 1) % den) == num - 1`](../../lib/core/proof.wky#L45)
- [`@lemma_version("1.0.0") proof fn void lemma_ceil_div_shift_bound(u64 num, u64 sh) requires sh < 13 && num > 0 && num <= 18446744073709551615 - ((1 << sh) - 1) ensures (((num - 1) >> sh) + 1) << sh >= num`](../../lib/core/proof.wky#L52)
- [`@lemma_version("1.0.0") proof fn void lemma_align_pad_bounded(u64 addr, u64 align) requires is_pow2_spec(align) ensures (align - (addr & (align - 1))) <= align`](../../lib/core/proof.wky#L59)
- [`@lemma_version("1.0.0") proof fn void lemma_cursor_advance_preserves_cap(u64 cursor, u64 cap, u64 pad, u64 size) requires cursor <= cap && pad <= cap - cursor && size <= (cap - cursor) - pad ensures cursor + pad + size <= cap`](../../lib/core/proof.wky#L66)
- [`@lemma_version("1.0.0") proof fn void lemma_prefix_disjoint_suffix(u64 lo, u64 mid, u64 hi, u64 i, u64 j) requires lo <= mid && mid <= hi && lo <= i && i < mid && mid <= j && j < hi ensures i < j && i != j`](../../lib/core/proof.wky#L73)
- [`@lemma_version("1.0.0") proof fn void lemma_ordered_trans(u64 a, u64 b, u64 c) requires a <= b && b <= c ensures a <= c`](../../lib/core/proof.wky#L80)
- [`@lemma_version("1.0.0") proof fn void lemma_range_shift_in_bounds(u64 off, u64 count, u64 cap, u64 i) requires off <= cap && count <= cap - off && i < count ensures off + i < cap`](../../lib/core/proof.wky#L87)
