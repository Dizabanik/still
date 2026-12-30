# Do we need an array or a slice?

[Whisky manual](../README.md) / [The language](../README.md#the-language)

An array contains its elements. A slice tells us where some elements
are and how many we can use. That's why a function can take a slice
and modify the array it came from.

<!-- run: 99 2 -->
```wky
fn void set_first(mut []i32 values, i32 replacement) {
    if (values.len == 0) { return; }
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

The program prints `99 2`. Try passing `mut values[1..3]` to
`set_first`. Now the first element of the **slice** is the second
element of the array. `values[0]` is still 10.

An empty slice has no first element. Here `set_first` leaves it alone.
If an empty input indicates a mistake, we could return an error instead.
For a fixed-width field we can tell the rest of the program exactly how
much storage is available.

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

The call to `prefix` can fail. The subscript that follows it is always
in bounds. Compare that with `[4]u8 header = packet[offset..+4];`,
which copies the bytes and requires the range to exist. An argument
of type `[4]u8` itself must already have the right length and element
type. For `[R][C]T` each dimension has to agree.

## Walking a buffer

If you want adjacent pairs, `for (pair in values.windows(2))` takes
care of the empty and one-element cases. It also avoids computing
`values.len - 1` yourself. For disjoint packets use `chunks` and take
care with the final short chunk.

[Ranges and checks](reference.md) · [Iterator cursors](iterators.md) · [Changing the length](edits.md)
