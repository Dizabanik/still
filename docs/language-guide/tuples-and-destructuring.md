# Tuples and destructuring

Division yields both a quotient and a remainder. A tuple lets a helper
return both values without requiring a named type. The caller can give
the two positions names with a destructuring binding.

```wky
fn (i32, i32) divmod(i32 value, i32 divisor) {
    return (value / divisor, value % divisor);
}

pub fn i32 main() {
    auto (quotient, remainder) = divmod(23, 5);
    println("{quotient} remainder {remainder}");
    return 0;
}
```

To keep the tuple intact, assign it to one binding. Read positions with
`pair.0` and `pair.1`, or with `pair._0` and `pair._1`. A positional
pattern can also unpack an array or a struct in field order.

Records have names of their own. A named pattern can pick one field and
rename it, as `y: height` does below. A field without a rename uses its
existing name.

```wky
struct Point { i32 x; i32 y; }

pub fn i32 main() {
    auto point = Point { x: 10, y: 20 };
    auto Point { y: height } = point;
    auto { x } = point;
    println("{x} {height}");
    return 0;
}
```

Field visibility applies to destructuring. For a layout shared with native
code, use a [C-layout record](../design/c-cpp-interop.md#c-records).
