# Arrays and slices

An array `[N]T` contains its elements inline, and `N` is part of the
type. A function that only needs the elements generally has no reason to
depend on that exact length. A slice `[]T` describes a contiguous range
of live storage and carries the length in elements. It can refer to a
whole array or to a subrange.

Passing an array to a parameter of type `[N]T` requires the same length and
element type, including every dimension of a nested array. Use a slice
parameter when the length can vary. To initialize a fixed array from a
slice, check the slice length and copy the required elements explicitly.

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

Use `vec<T>` for a growable owner. Use `.data` when you need the native
address for interop and establish its extent before dereferencing it.
[Borrow origins](memory-and-errors.md#views-stored-by-a-call)

## Index checks

An access like `values[0]` requires a nonempty slice. In this example
the caller supplies four elements. Callers with an arbitrary slice need
to account for the empty case. With `--bounds-check=safe`, a constant index
into a known extent or a proved range can eliminate an individual check. `always` enables bounds checking and still permits lowering-time
omission of known or proved sites. `never` suppresses ordinary checks at
supported lowering sites. A raw pointer carries no length to check.

## Numeric arrays

Use `sum`, `min` and `max` on supported arrays or slices. `dot(a, b)`
sums products of corresponding elements up to the shorter length.

For field-wise processing, `@soa` lets you store each field as its own
array and still write `points[0].x` for `points.x[0]`.

```wky
@soa struct Points {
    [4]f32 x;
    [4]f32 y;
}
```

See [SIMD](simd.md) for lane operations and masked iteration over buffers.

## Borrowing a fixed prefix

Use \`prefix\` when the next operation works on a fixed-width header and
the input comes from a slice. Give the call an expected
\`option<ref<[N]T>>\` type. Still checks the slice length once and returns a
read-only borrow of its first \`N\` elements. The borrow shares the slice's
storage and must stay within its lifetime.

~~~wky
fn option<u8> header_kind([]u8 packet) {
    ref<[4]u8> header = try(prefix(packet));
    return some(header[3]);
}
~~~
