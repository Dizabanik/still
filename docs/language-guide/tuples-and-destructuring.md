# Tuples and destructuring

Use a tuple to group values by position. Its type lists the element types
in order. Read fields as `pair.0` and `pair.1`, or as `pair._0` and `pair._1`.

```wky
fn (i32, i32) divmod(i32 value, i32 divisor) {
    return (value / divisor, value % divisor);
}

fn i32 main() {
    let (quotient, remainder) = divmod(23, 5);
    println("{quotient} remainder {remainder}");
    return 0;
}
```

A positional pattern also works with a fixed array or with the fields of a
struct in declaration order. Use a named pattern to bind only the fields
you need. The name to the right of `:` is the new binding.

```wky
struct Point { i32 x; i32 y; }

fn i32 main() {
    let point = Point { x: 10, y: 20 };
    let Point { x: px, y: py } = point;
    let { x } = point;
    [2]i32 values = {px, py};
    let (start, end) = values;
    return end - start - x;
}
```

These patterns respect field visibility. Tuple layout is internal to Whisky.
For native interfaces, use an explicit [C-layout record](../design/c-cpp-interop.md#c-records).
