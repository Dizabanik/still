# Arrays and slices

An array `[N]T` contains its elements inline, and `N` is part of the
type. A function that only needs the elements generally has no reason to
depend on that exact length. A slice `[]T` describes a contiguous range
of live storage and carries the length in elements. It can refer to a
whole array or to a subrange.

Passing an array to a parameter of type `[N]T` requires the same length and
element type, including every dimension of a nested array. Use a slice
parameter when the length can vary. To copy a header into a fixed array,
write `[4]u8 header = packet[offset..+4];`. The length in the range gives
Still enough information to check the destination type. Use `prefix`
when the header can share the input's storage.

Here `set_first` writes to the original array through a mutable slice.

```wky
fn void set_first(mut []i32 values, i32 replacement) {
    values[0] = replacement;
}

pub fn i32 main() {
    [4]i32 values = {10, 20, 30, 40};
    set_first(mut values, 99);
    []i32 middle = values[1..3];
    println("{values[0]} {middle.len}");
    return 0;
}
```

The assignment changes the array, so the first number printed is `99`.
The slice `middle` starts at index 1 and stops before index 3, giving a
length of `2`. Neither slice copies elements. An empty half-open range is
valid. The range must fit in the backing storage, and the backing storage
must live through the last read or write.

| Expression | Range |
| --- | --- |
| `values[start..end]` | Start included, end excluded |
| `values[..end]` | Zero through the excluded end |
| `values[start..]` | Start through the end of the storage |
| `values[start..=end]` | Both endpoints included |
| `values[start..+count]` | Exactly `count` elements starting at `start` |
| `values[^1]` | Last element |
| `values[^3..]` | Last three elements |
| `values[..^1]` | Everything before the last element |

Use `range selected = 1..3;` when the same range specification is used
more than once. Reusable `range` values preserve `^n` from-end bounds,
open-ended bounds (`lo..`, `..hi`, `..`), `..+count`, `..=`, `step k`,
and unsigned `u64` bounds. Pass `selected` to `values[selected]`,
`mut values[selected]`, `values.get(selected)`, `values.clamp(selected)`,
`v.drain(selected)`, `v.try_drain(selected)`, `v.splice(selected, src)`,
`v.try_splice(selected, src)`, or `for (i in selected)`. A dynamic `step == 1`
is accepted everywhere a contiguous range is expected. On `v.drain`/`v.try_drain`,
any nonzero `step` (positive or negative) drains every `step`-th index in place
(dropping removed non-`Copy` elements with zero heap allocation). On contiguous
`s[selected]`, `s.clamp(selected)`, and `v.splice(selected, src)`, a dynamic
`step != 1` traps (or returns `none` in `get`/`try_*`); override with
`values[selected step k]` when a `stride<T>` is needed. In `for (i in selected)`,
open-ended ranges (`1..`, `..`, `0.. step 2`, `5.. step -2`) iterate until `break`
or `return` (trapping only on integer overflow), and `for (u64 i in selected)`
iterates across the full `0..=u64::MAX` range. Static `^n` in integer `for` loops
is rejected at compile time (and traps when passed via a dynamic `range` value
without a slice/array length). On `str`, offsets count bytes. Slicing and
from-end indexing check UTF-8 character boundaries. Use a `[]u8` binding when an
operation works on raw bytes.

## Choosing how a range fails

Bracket syntax requires an in-bounds index or range. Still reports a
constant invalid range at compile time. A dynamic invalid range traps.
`^n` means `values.len - n`. A negative index is out of bounds.

Use `values.get(i)` when the caller can recover from a missing element.
It returns `option<ref<T>>`. Use `values.get(lo..hi)` to check a whole
range and receive `option<[]T>`. Use `values.clamp(lo..hi)` when you want
the intersection of the requested offsets with the available storage.
A reversed clamped range yields an empty view at the clamped start.
For a stepped range, `get` returns `option<stride<T>>`. The `some`
arm of a checked range carries the length of the resulting view.

Still tracks lengths and element contents through supported slice
operations during contract verification. A guard such as
`if (s.len < 2) { return 0; }` establishes that `s[1..][0]` is safe on
the remaining path. You can state a returned view's length or elements
with postconditions such as `ensures return.len == s.len - 1`,
`ensures return[0] == 42`, or
`ensures forall(k in 0..return.len) return[k] == 0`.
It also uses the length and element offset of a view unpacked from
`get`. For example, `some(view)` from `s.get(i..+2)` establishes that
`view[0]` is in bounds and preserves quantified facts over the backing
slice. On `mut []T` parameters, direct element writes are modeled
element-wise so `@strong_fault_rollback` verifies `errdefer` restores of
modified elements, while bulk writes (`fill`, `copy`, `sort`) and
mutable sub-slice creation conservatively forget element contents.

| Operation | Trapping form | Fallible / clamping form | Notes |
| --- | --- | --- | --- |
| Element access | `s[i]`, `s[^n]` | `s.get(i)` -> `option<ref<T>>` | `str` checks UTF-8 boundaries |
| Sub-slice / stride | `s[lo..hi]`, `s[lo..+n]`, `s[lo..hi step k]` | `s.get(...)` -> `option<[]T>` / `option<stride<T>>`, `s.clamp(...)` | `get` returns `none` on `step == 0`, OOB, or bad UTF-8 boundary |
| Split | `s.split_at(mid)` -> `([]T, []T)` | `s.try_split_at(mid)` -> `option<([]T, []T)>` | Supports immediate destructuring or `parts.0` / `parts.1` |
| Equal-length copy | `dst[..] = src[..]` | `dst.try_copy_from(src)` -> `option<i64>` | Overlap-safe; returns `none` without writing on length mismatch |
| Paired iteration | `zip(a, b)` | `try_zip(a, b)` -> `option<(viewA, viewB)>`, `zip_shortest(a, b)` | Iterate a pair with `for ((x, y) in p)`; canonical counted loops verify under `@no_abort @total` |
| Windows / chunks | `s.windows(w)`, `s.chunks(n)` | — | Traps only when size `<= 0`; `windows(w)` yields 0 items when `s.len < w` |
| Stepped integer range | `for (i in lo..hi step k)` | — | Traps if `lo > hi` or `k == 0` |
| `vec` pop / reserve | `vec_pop(v)`, `vec_reserve(v, n)` | `std_vec_pop(v)` -> `option<T>`, `vec_try_reserve(v, n)` -> `bool` | `vec_try_reserve` updates tracked capacity for `@no_abort` |
| `vec` edits | `drain`, `splice`, `insert`, `extend` | `try_drain`, `try_splice`, `try_insert`, `try_extend` -> `option<i64>` | `try_*` return `some(new_len)` or `none` leaving `v` unchanged |

## Writable ranges

Write `mut values[1..3]` to borrow a writable subrange. The source must
allow writes. Two constant ranges can coexist when Still can prove that
they are disjoint. For a runtime split point, use
`auto(left, right) = mut values.split_at(mid);` or bind the tuple with
`auto parts = mut values.split_at(mid);` and access `parts.0` and
`parts.1` (or `parts._0` and `parts._1`). Use `try_split_at(mid)` when
the split point or UTF-8 boundary can fail at runtime. The two views
exclusively borrow disjoint parts of the source. The split point must
be in `0..=values.len`.

Use `values[1..3] = source[0..2]` to copy between equal-length ranges,
or `dst.try_copy_from(src)` to return `option<i64>` without trapping.
An overlapping copy behaves as if the source were read before any
destination elements were written. Use `values[..].fill(0)` to write the
same value to each element. `values.sort()` sorts a writable range of
scalar values in place. These operations need no heap storage of their
own. Copy and fill support `Copy` elements including read-only borrow
origins (forbidding mutable borrows). Range copies also accept owning
`vec<T>` or `[N]T` sources for non-`Copy` elements by moving ownership,
dropping overwritten destination elements after the length check (or
dropping the moved source on `try_copy_from` mismatch).

## Traversing data

`values[1..4 step -1]` walks indices 3, 2 and 1. A stepped range returns
`stride<T>`. Its length counts the elements visited. Use a negative step
to start at the high end of a range, or use `step 2` to skip every second
element. The step must be nonzero. A writable stride uses
`mut stride<T>` and the same exclusive borrowing rules as a slice.
Use contiguous slices for SIMD and FFI. Integer ranges can also use a
step, as in `for (i in 0..10 step 2)`.

| Loop | Iteration |
| --- | --- |
| `for ((i, x) in enumerate(values))` | Index and value |
| `for ((x, y) in zip(a, b))` | Pairs with one length check before the loop |
| `for ((x, y) in p)` | Pairs from a 2-tuple of sequence views such as `try_zip(a, b)` |
| `for ((x, y) in zip_shortest(a, b))` | Pairs up to the shorter length |
| `for (chunk in values.chunks(4))` | Consecutive views, including a possible short tail |
| `for (pair in values.windows(2))` | Overlapping views of length two |
| `for (mut x in mut values)` | An exclusive element binding for each iteration |

Use a slice pattern when each length calls for different handling.
`[]` matches an empty view, `[only]` binds a single element, and
`[first, ...middle, last]` matches lengths of at least two. The middle
binding borrows the remaining contiguous range. Every possible length
must match a pattern.

## Searching, comparing and copying values

`needle in values` tests membership. `values.find(needle)` returns
the first matching index as `option<i64>`, and `values.count(needle)`
counts matches. A text needle searches for a substring. On comparable
scalar slices, equality compares lengths and elements, and ordering is
lexicographic. Use `a.ct_eq(b)` for integer or boolean elements when
element contents are secret and the lengths are public.

Use `values.sum()`, `values.min()` and `values.max()` for supported
numeric slices. The function forms `sum(values)`, `min(values)` and
`max(values)` also work. `dot(a, b)` sums corresponding products up to
the shorter length. Use `@soa` for field-wise processing when each field
should have its own contiguous storage.

`[16]u8 zeros = {0; 16};` repeats a value into fixed storage.
`[4]i32 ends = {...a[0..+2], ...a[^2..]};` copies two ranges with
compile-time lengths. A `vec<i32>` literal with spreads materializes
an owning copy and may allocate. Use `vec<T>` for changes in length.
`drain` removes a range, `splice` replaces a range, `insert` adds one
element and `extend` appends a sequence. Their fallible forms
`try_drain`, `try_splice`, `try_insert`, and `try_extend` return
`option<i64>` with the new length, or `none` without modifying the vec
on out-of-bounds ranges, overflow, or allocation failure. `try_drain`
never allocates and is allowed under `@noalloc`; the other three may
allocate and are allowed under `@fallible_alloc` and `@no_abort`. Under
`--verify-contracts` and `@no_abort`, infallible `drain` requires proved
range bounds and infallible `splice`/`insert`/`extend` require proved
bounds and `new_len <= vec_capacity(v)` (for example after
`vec_try_reserve`). Bulk copies, fills, and `vec` edits support `Copy`
elements with read-only borrow origins while tracking element origins
across slices and rejecting mutable borrows or escaping lifetimes. For
non-`Copy` owning elements, `drain`/`try_drain` drop removed elements,
`insert`/`try_insert` move a single value, and `extend`/`splice` (plus
`try_*`) move from owning `vec<T>` or `[N]T` sources (borrowed `[]T`
sources and non-`Copy` `fill` are rejected). Fallible `try_*` reserve
capacity before dropping replaced elements and drop moved inputs on
failure. Under `@no_abort`, structs with a verified `@destroy @no_abort`
destructor are allowed in bulk edits and drops (with globals conservatively
havoced for impure destructors); unverified destructors (or non-`@total`
destructors dropped inside `@total` functions) fail closed. Non-`Copy` `fill`
and borrowed-slice (`[]T`) sources remain rejected until a `Clone` trait exists
(avoiding double-frees), and live views prevent resizing `vec` to prevent
use-after-free.

See [borrow origins](memory-and-errors.md#views-stored-by-a-call) and
[SIMD](simd.md).

## Borrowing a fixed prefix

Use `prefix` when the next operation works on a fixed-width header and
the input comes from a slice. Give the call an expected
`option<ref<[N]T>>` type. Still checks the slice length once and returns a
read-only borrow of its first `N` elements. The borrow shares the slice's
storage and must stay within its lifetime.

```wky
fn option<u8> header_kind([]u8 packet) {
    ref<[4]u8> header = try(prefix(packet));
    return some(header[3]);
}
```
