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

Use `range selected = 1..3;` when the same pair of absolute endpoints
is used more than once. Then `values[selected]` makes a view of that range.
On `str`, offsets count bytes. Slicing and from-end indexing check UTF-8
character boundaries. Use a `[]u8` binding when an operation works on raw
bytes.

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

Still tracks lengths through supported slice operations during contract
verification. A guard such as `if (s.len < 2) { return 0; }` establishes
that `s[1..][0]` is safe on the remaining path. You can state a returned
view's length with a postcondition such as
`ensures return.len == s.len - 1`.
It also uses the length of a view unpacked from `get`. For example,
`some(view)` from `s.get(i..+2)` establishes that `view[0]` is in bounds.

## Writable ranges

Write `mut values[1..3]` to borrow a writable subrange. The source must
allow writes. Two constant ranges can coexist when Still can prove that
they are disjoint. For a runtime split point, use
`auto(left, right) = mut values.split_at(mid);`. The two bindings
exclusively borrow disjoint parts of the source. The split point must
be in `0..=values.len`.

Use `values[1..3] = source[0..2]` to copy between equal-length ranges.
An overlapping copy behaves as if the source were read before any
destination elements were written. Use `values[..].fill(0)` to write the
same value to each element. `values.sort()` sorts a writable range of
scalar values in place. These operations need no heap storage of their
own. Copy and fill require Copy elements without borrow origins.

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
element and `extend` appends a sequence. Those methods require Copy
elements without borrow origins. Live views prevent resizing. Invalid
edit ranges and allocation failures trap.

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
