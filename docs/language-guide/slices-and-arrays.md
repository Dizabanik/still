# Arrays and slices

`[N]T` stores `N` elements inline. The length is part of the type. `[]T`
is a read-only view into a contiguous range of existing elements. Use a
`mut []T` parameter when a function needs writable access to the range.

```wky
fn set_first(mut []i32 values, i32 replacement) -> void {
    values[0] = replacement;
}

fn i32 main() {
    [4]i32 values = {10, 20, 30, 40};
    set_first(mut values, 99);
    []i32 middle = values[1..3];
    println("{values[0]} {middle.len}");
    return 0;
}
```

The result is `99 2`. An array can also initialize a slice or be passed to
a slice parameter directly. `.len` counts elements. `.data` exposes the
backing pointer. Dereferencing a raw pointer requires `unsafe`.

| Slice expression | Elements selected |
| --- | --- |
| `values[start..end]` | Start included, end excluded |
| `values[..end]` | From zero up to the excluded end |
| `values[start..]` | From start to the end of the input |
| `values[start..=end]` | Both endpoints included |

A slice must stay within the backing storage. An empty half-open range is
valid. Returning a slice of a local array would outlive the array and is
rejected. For growable owned storage, use `vec(T)`.
[Memory and ownership](memory-and-errors.md)

## Index checks

The default backend uses `--bounds-check=safe`. It retains checks where
needed and can omit them when the index is statically known to be in range.
Constant indices and bounds proved by source contracts can qualify.

`--bounds-check=always` enables bounds checks. MIR lowering can still
omit checks for constant in-bounds indices and proved sites.
`--bounds-check=never` suppresses ordinary array and slice bounds
checks at supported lowering sites. A raw pointer has no
allocation length for Still to check.

## Numeric reductions and field arrays

`sum(items)`, `min(items)` and `max(items)` accept supported numeric
arrays and slices. `dot(a, b)` multiplies corresponding elements and
sums over the length of the shorter input.

A struct marked `@soa` can expose fixed arrays as fields and use indexed
field syntax. In the example, `points[0].x` addresses `points.x[0]`.

```wky
@soa struct Points {
    [4]f32 x;
    [4]f32 y;
}
```
