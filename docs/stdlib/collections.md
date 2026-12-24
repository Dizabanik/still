# Vectors and sorting

Import `std.vec` for growable owning buffers and `std.algo` for range
algorithms. Vector types use Whisky's generic syntax, `vec(T)`.

```wky
import std.vec;
import std.algo;

fn main() {
    vec(i32) scores = std.vec.with_capacity(8);
    scores.push(42);
    scores.push(7);
    scores.push(20);

    std.algo.sort(mut scores);
    println("{scores[0]} {std.algo.lower_bound(scores.view(), 20)}");
    return 0;
}
```

The program prints `7 1`. The sort borrows the vector's storage. The
read-only view passed to `lower_bound` borrows the same storage without
copying elements. The search returns the first index where the key could
be inserted without changing the order, or the length when it belongs
after the last element.

## Vector methods

| Operation | Behavior |
| --- | --- |
| `std.vec.new()` | Construct an empty vector. Use the declaration to select the element type. |
| `std.vec.with_capacity(n)` | Construct an empty vector with space for `n` elements. |
| `v.len()`, `v.capacity()`, `v.empty()` | Inspect the live length and allocation capacity. |
| `v.reserve(n)` | Ensure total capacity of at least `n` without changing the length. A failed reservation traps. |
| `v.try_reserve(n)` | Return `false` for an invalid capacity or allocation failure and preserve the existing buffer. Capacities use `i64`. |
| `v.push(value)` | Append a value. Moving a named owner into the vector transfers cleanup to the vector. Use `v.push(take value)` to make that transfer visible. |
| `v.pop()` | Remove the last element as `option<T>`. `None` means the vector was empty. The allocation stays available. |
| `v[index]` | Index a live element with the ordinary bounds checks. |
| `v.get(index)` | Return `option<ref<T>>` for a single checked read-only borrow. Out-of-range indices return `None`. |
| `v.view()` | Borrow the live elements as a read-only `[]T`. |

Push can allocate when the buffer is full. Reserve enough space before
the hot loop to keep its appends allocation-free. Keep a reference from
`get` or a slice from `view` only as long as needed. MIR rejects a
conflicting move, drop or mutation while the borrow is live, including an
attempt to reserve through an alias.
[Review ownership across calls](../compiler-and-toolchain/reviewing-safety.md#trace-ownership-across-a-call)

## Pick a sort

All sorts accept an exclusive `mut []T`, including a fixed array or vector
passed with `mut`. They reorder copyable elements in place in the caller's
range.

| Function | Algorithm and cost |
| --- | --- |
| `std.algo.sort` | Default unstable introsort. Handles already ordered ranges in a linear scan. Uses median-of-three partitioning, a branchless partition for elements up to 16 bytes, insertion sort for small ranges, and a heapsort fallback after a depth limit. Worst-case `O(n log n)` time with no heap scratch. |
| `std.algo.quicksort` | Unstable partition sort with a small-range insertion sort. Expected `O(n log n)` on typical inputs, worst-case `O(n²)`. |
| `std.algo.heapsort` | Unstable `O(n log n)` sort with constant auxiliary space. |
| `std.algo.mergesort` | Stable `O(n log n)` sort. Returns early on ordered input. Otherwise sorts small runs first and alternates passes through one `O(n)` scratch buffer. For elements up to 16 bytes it merges from both ends when each run has enough elements. |
| `std.algo.insertionsort` | Stable `O(n²)` worst-case sort for small or nearly ordered ranges, with constant auxiliary space. |

Use the default unless stability or the input distribution calls for
another algorithm. Stability preserves the order of records whose keys
compare equal.

## Define the order in an impl

The default order uses `<`. A record can define that operator with a
public `self_lt` method. Use a comparator value to choose another order
at the call site. Put its `before` method in an ordinary `impl`.

```wky
import std.algo;

struct Record { i32 score; i32 sequence; }
impl Record {
    pub fn bool self_lt(self, Record other) {
        return self.score < other.score;
    }
}

struct HighScore {}
impl HighScore {
    pub fn bool before(self, ref<Record> left, ref<Record> right) {
        return left.score > right.score;
    }
}

fn main() {
    [3]Record records = {
        Record{score: 10, sequence: 0},
        Record{score: 20, sequence: 1},
        Record{score: 20, sequence: 2},
    };
    std.algo.mergesort_by(mut records, HighScore{});
    println("{records[0].sequence} {records[1].sequence}");
    return 0;
}
```

This prints `1 2`. Every sort and `lower_bound` has a `_by` form. A
comparator can carry configuration in its fields. Still specializes calls
for the concrete comparator type, so the comparator can be inlined. The
comparator must define a strict weak ordering for the input values.
Search with the same order used to sort the range. Comparators used with
the heap-free sorts must also satisfy the allocation checks.

[Benchmark the standard library](../../bench/README.md#standard-library-benchmarks)
