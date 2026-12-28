# Iterators

Whisky uses single-object pull cursors in `std.iter` instead of C++ iterator pairs (`begin`/`end`). Every iterator holds its own position and borrows its backing container through Whisky's origin tracking, so mutating or freeing a container while an iterator is live is rejected at compile time.

```wky
import std.iter;

fn i64 sum_slice([]i64 xs) {
    i64 total = 0;
    for (x in xs.iter().skip(2).take(10).step_by(2).rev()) {
        total = total +% x;
    }
    return total;
}
```

> Whisky currently does not have general lambdas or closures, so iterator adapters focus on structural slicing, stepping, reversal, pairing, chaining, chunking, windowing, and numeric consumers.

## Cursor semantics

For cursor-based iterators, `pos()` sits **between** elements in `[0, len]`:

```text
elements:    [10]    [20]    [30]
positions: 0      1       2       3
```

- `next()` returns the element at `pos()` and advances `pos -> pos + 1`, or `none()` at `len()`.
- `prev()` moves `pos -> pos - 1` and returns the element at the new position, or `none()` at `0`.
- `jump(offset)` moves `pos` by a signed `i64` offset only if `0 <= pos + offset <= len` (overflow-free, rejecting `INT64_MIN`). Out-of-bounds calls return `false` and leave `pos()` unchanged.
- `seek(index)` sets `pos` directly if `0 <= index <= len`.
- `peek()` and `peek_prev()` inspect the next/previous element without advancing.
- `reset()` moves to `0`; `to_end()` moves to `len()`.

## Interfaces

Each concrete iterator implements one primary interface in `std.iter`:

| Interface | Required methods | Typical types |
|---|---|---|
| `iter` | `alias item;`, `next(self*) -> option<item>` | `map_val_iter`, `map_word_iter`, `map_i64_iter`, `set_word_iter`, `set_i64_iter`, `map_u64_iter`, `set_u64_iter`, `take_iter`, `step_fwd_iter`, `enumerate_iter`, `zip_iter` |
| `bidi_iter` | `iter` + `prev(self*) -> option<item>` | `chars_iter`, `ordered_map_word_iter`, `ordered_map_i64_iter`, `ordered_map_val_iter`, `ordered_set_word_iter`, `ordered_set_i64_iter`, `ordered_map_u64_iter`, `ordered_set_u64_iter`, `rev_iter`, `rev_bidi_iter` |
| `random_iter` | `bidi_iter` + `jump(self*, i64) -> bool`, `at(self, i64) -> option<item>`, `remaining(self) -> i64` | `slice_iter`, `slice_ref_iter`, `stride_iter`, `range_iter`, `bytes_iter`, `deque_iter`, `small_vec_iter`, `pqueue_iter`, `skip_iter`, `step_iter`, `chain_iter`, `chunks_iter`, `windows_iter` |

Any custom struct implementing `next(self*) -> option<T>` automatically works with `for (x in it)`, `for ((a, b) in it)`, and generic method rewrites (`.skip()`, `.step_by()`, `.zip()`, `.zip_shortest()`, `.chain()`, `.count()`, `.sum()`, `.min()`, `.max()`, `.first()`, `.last()`, `.nth()`, `.advance_by()`, `.collect_vec()`).

## Sources and collections

| Source | Method(s) | Item type | Category |
|---|---|---|---|
| `[]T`, `[N]T`, `vec<T>` | `.iter()`, `.rev_iter()` | `T` (copied) | random-access |
| `[]T`, `[N]T`, `vec<T>` | `.iter_ref()` | `ref<T>` (zero-copy; works for `unique` types) | random-access |
| `stride<T>` | `.iter()`, `.rev_iter()` | `T` | random-access |
| `str`, `[]u8` | `.bytes()` | `u8` | random-access |
| `str` | `.chars()` | `u32` (UTF-8 scalar; invalid bytes yield `0xFFFD`) | bidirectional |
| integer ranges | `iter_range(a, b)`, `iter_range_inclusive(a, b)`, `iter_range_step(a, b, step)` | `i64` | random-access |
| slices | `iter_chunks(s, n)`, `iter_windows(s, w)` | `[]T` | random-access |
| `std.map<K, V>` | `.iter()` / `.values()`, `.entries_word()`, `.entries_i64()` | `ref<V>`, `(u64, ref<V>)`, `(i64, ref<V>)` | forward |
| `std.ordered_map<K, V>` | `.iter()` / `.entries_word()`, `.entries_i64()`, `.values()` | `(u64, ref<V>)`, `(i64, ref<V>)`, `ref<V>` | bidirectional (4-state B-tree cursor) |
| `std.set<T>` | `.iter()` / `.keys_word()`, `.keys_i64()` | `u64`, `i64` | forward |
| `std.ordered_set<T>` | `.iter()` / `.keys_word()`, `.keys_i64()` | `u64`, `i64` | bidirectional |
| `collections.map_u64` | `.iter()` | `map_u64_entry` | forward |
| `collections.ordered_map_u64` | `.iter()` | `ordered_entry_u64` | bidirectional |
| `collections.set_u64` | `.iter()` | `u64` | forward |
| `collections.ordered_set_u64` | `.iter()` | `u64` | bidirectional |
| `collections.deque<T>` | `.iter()` | `T` | random-access |
| `collections.small_vec<T>` | `.iter()` | `T` (inline and spilled) | random-access |
| `collections.pqueue<T>` | `.iter()` | `T` (backing heap-array order; pop for priority order) | random-access |

Notes on key types:

- `map.values()` and `ordered_map.values()` support arbitrary byte keys (including keys over 1,024 bytes). `ordered_map_val_iter` owns a lazy scratch `vec<u8>` (zero heap allocation for word keys), so reverse it with `iter_rev_bidi_take(take om.values())`.
- `entries_i64()` and `keys_i64()` decode biased order-preserving keys back to signed `i64` (including `INT64_MIN`).
- Use `iter_rev_bidi(...)` (or `.rev()`) for bidirectional-only iterators such as `chars_iter`, `ordered_map`, and `ordered_set`, and `iter_rev(...)` (or `.rev()`) for random-access iterators.

## Adapters and consumers

- **Adapters (lazy, zero heap allocation):** `.skip(n)`, `.take(n)`, `.step_by(k)`, `.rev()`, `.enumerate()`, `.zip(other)`, `.zip_shortest(other)`, `.chain(other)`, `iter_chunks(s, n)`, `iter_windows(s, w)`.
- **Consumers:** `.count()`, `.sum()`, `.min()`, `.max()`, `.first()`, `.last()`, `.nth(k)`, `.advance_by(k)`, `.collect_vec()`, `.try_collect_vec()`.
- `step_by(0)`, `chunks(0)`, `windows(0)`, and mismatched-length `zip` trap via `@cold` helpers.
- `range_iter` computes `sum()`, `min()`, and `max()` in O(1) using overflow-free parity-split arithmetic.
- `slice_iter.skip()` / `.take()` collapse directly into a narrower `slice_iter`, and `slice_iter.step_by()` collapses directly into `stride_iter`.

## Borrow safety and `for` loops

Iterator methods return views carrying `from(self)`. Holding a live iterator prevents mutating, pushing, removing, clearing, or dropping its container (`MIR error [5]`).

Iterator-protocol `for` loops (`for (x in it)` and `for ((a, b) in it)`) desugar to read-only bindings (`mut`/`take` modes are rejected). For mutable in-place element updates on slices and arrays, use `for (mut x in mut xs)`.

For `@no_abort @total` functions, prefer the built-in canonical counted loops (`for ((i, x) in enumerate(xs))`, `for (c in xs.chunks(n))`, `for (w in xs.windows(n))`, `for ((x, y) in zip(a, b))`).

## Performance

At `-O3 --target-cpu=native`, Still runs a scalarizing pass over 2-field aggregate PHIs (`wky_llvm_scalarize_option_phis`) before loop versioning and LLVM vectorization. That turns `option`-returning `next()` / `prev()` pull loops into canonical counted loops with zero heap allocation and NEON/SIMD auto-vectorization matching hand-written loops.

Measured on Apple M4 Pro (1,000,000 `i64` or `u8` elements, median of 7 runs, `us/op`):

| Workload | Whisky raw | Whisky iterator | C++20 | Rust |
|---|---:|---:|---:|---:|
| Slice sum | `66.83` | `65.62` (`.iter()`), `65.92` (`while match it.next()`) | `66.67` | `65.81` (raw), `65.57` (`.iter()`) |
| `skip(17).take(900k).step_by(2).rev()` | `63.04` | `61.96` | `59.75` (raw) | `1018.68` |
| Range loop (`i ^ (i >> 3)`) | `112.38` | `112.54` | `111.79` | `111.67` |
| Byte sum (`str.bytes()`) | `41.88` | `41.88` | `41.92` | `42.45` |
