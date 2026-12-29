# Taking a value apart

[Whisky manual](../README.md) / [The language](../README.md#the-language)

What was the remainder? We could pass an extra output parameter to
division. Returning the two answers together lets us name them right
where we make the call.

<!-- run: 4 remainder 3 -->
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

<!-- run: 10 20 -->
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
code, use a [C-layout record](../interop/c.md#c-records).

This `divmod` is fine for 23 and 5. For arbitrary `i32` inputs first
handle zero and the signed minimum divided by minus one. If both cases
mean “no answer”, `option<(i32, i32)>` is a useful result type.
