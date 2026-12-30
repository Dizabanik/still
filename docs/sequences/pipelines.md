# One pass over a sequence

[Whisky manual](../README.md) / [The language](../README.md#the-language)

Suppose a sensor produces a million unsigned 16-bit samples. We want
the sum of their squares. Do we need room for a million squares too?

<!-- run: 30 -->
```wky
math fn u64 sum_squares([]u16 xs) {
    if (xs.len > 1000000) { 0 } else {
        xs
        |> map([](u16 x) -> u64 { return (u64)x * (u64)x; })
        |> fold((u64)0, [](u64 sum, u64 y) -> u64 { return sum + y; })
             invariant (sum, seen) => sum <= (u64)seen.len * 4294836225
    }
}

pub fn i32 main() {
    [4]u16 samples = {1, 2, 3, 4};
    u64 total = sum_squares(samples);
    println("{total}");
    return 0;
}
```

The output of `wky run samples.wky` is `30`. Still combines
the map and the fold into a single loop. After reading 3,
the running total is 14. The next iteration adds 16. The loop never
needs an array of squares.

`a |> f(b)` passes `a` as the first argument of `f`. For a fused
pipeline start with a slice, array or vector and write the [lambdas](../language/lambdas.md)
inline. Finish with a consumer such as `fold`. Inside a [`math fn`](../language/math.md)
the lambdas must be read-only. They can't use `mutable`, `once`,
`mut` captures or `take` captures.

## Why is the addition safe?

The greatest possible sample is 65,535. Squaring it gives
4,294,836,225. We widen **before** the multiplication. After reading
`i` samples, the sum is at most `i` times that bound.

The `invariant` after `fold` names the accumulator and the prefix of
the source we've passed. `seen.len` is the loop index. At the start
both the accumulator and the bound are zero. Each step adds at most
one more square. The length check keeps even the final bound within
`u64`. Returning zero for an oversized input is a choice made by this
example. A caller that needs to distinguish it from silence could
return a typed error instead.

Try changing the input and the mapper to `u32`. Even two maximal
squares won't fit. See [the same proof for a loop](../verification/loops.md#summing-a-bounded-slice).

## Which elements reach the fold?

<!-- run: 50 -->
```wky
pub fn i32 main() {
    [4]u64 sizes = {2, 0, 3, 0};
    u64 total = sizes
        |> keep([](u64 n) -> bool { return n > 0; })
        |> map([](u64 n) -> u64 { return n *% 10; })
        |> fold((u64)0, [](u64 sum, u64 n) -> u64 { return sum +% n; });
    println("{total}");
    return 0;
}
```

`keep` skips zero sizes. `map` converts the remaining sizes to units
of ten. Here multiplication and addition deliberately wrap. Use
checked arithmetic and prove a bound if wrapping would be a bug.

## Comparing two inputs

<!-- run: false false -->
```wky
pub fn i32 main() {
    [3]i32 a = {1, 2, 3};
    [3]i32 b = {1, 2, 4};
    bool same = a |> zip(b) |> all([](i32 x, i32 y) -> bool { return x == y; });
    bool zero = b |> any([](i32 x) -> bool { return x == 0; });
    println("{same} {zero}");
    return 0;
}
```

`zip` checks equal lengths before traversal. Its extra input supplies
an extra parameter to the consumer at the same source index. A `fold`
over two inputs takes the accumulator first, then the two elements.
For unequal lengths see [`try_zip` and `zip_shortest`](reference.md).

`all` stops at the first false result. `any` stops at the first true
one. With no elements to inspect, `all` gives true and `any` gives false.
A `fold` over an empty input returns its initial value.

## Keeping the intermediate answers

Use `scan` to write the accumulator **after** each update. Supply
writable storage at least as long as the input.

<!-- run: 2 5 10 -->
```wky
pub fn i32 main() {
    [3]u64 xs = {2, 3, 5};
    [3]u64 sums = {0, 0, 0};
    xs |> scan((u64)0, [](u64 acc, u64 x) -> u64 { return acc +% x; }, mut sums);
    println("{sums[0]} {sums[1]} {sums[2]}");
    return 0;
}
```

The result of `scan` is the output storage. Each write uses the
original input index. If a preceding `keep` skips an item, its
output slot stays unchanged. Likewise, `seen.len` in a `fold` or
`scan` invariant counts source positions, including skipped ones.

## Reusing a vector

If the input already belongs to us, we can transform its elements
in place and hand the storage to the result. The two values printed
by `wky run --contracts reuse.wky` occupy the original buffer.

<!-- run: 10 20 -->
```wky
pub fn i32 main() {
    vec<i32> v = {1, 2};
    vec<i32> w = map_reuse(take v, [](i32 x) -> i32 { return x * 10; });
    println("{w[0]} {w[1]}");
    return 0;
}
```

`take v` consumes the vector. A borrow of `v` can't remain live across
the move. The mapper must return the same element type. Reusing the
buffer avoids allocating a second vector. The original vector still
has to be created, and the mapper can have its own effects.
`map_reuse` mutates storage and is forbidden inside `math fn`.

## When can a fold regroup the additions?

Checked addition can overflow in one grouping and succeed in another.
`par_fold` requires an operation with a recognized identity that
allows regrouping.

<!-- run: 10 -->
```wky
pub fn i32 main() {
    [4]u64 xs = {1, 2, 3, 4};
    u64 sum = xs |> par_fold((u64)0, [](u64 a, u64 b) -> u64 { return a +% b; });
    println("{sum}");
    return 0;
}
```

Use a capture-free lambda combining its two parameters directly.
The recognized pairs are wrapping addition, bitwise OR or XOR with
zero, wrapping multiplication with one, bitwise AND with `-1`,
`&&` with `true` and `||` with `false`. Checked `+` and `*`,
subtraction and floating-point reductions are rejected. The current
implementation uses the fused loop. The name gives no guarantee
that worker threads will be started.

[Iterator adapters](iterators.md) · [Measuring generated code](../performance/measurement.md)
