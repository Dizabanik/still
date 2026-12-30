# Which equal element comes first?

[Whisky manual](../README.md) / [Libraries and native code](../README.md#libraries-and-native-code)

Two players have the same score. We'd like the one who submitted
first to appear first. We could compare submission times to break
ties. If the records already arrive in submission order, a stable
sort does exactly what we want.

## Define the order in an impl

The default order uses `<`. A record can define that operator with a
public `self_lt` method. Use a comparator value to choose another order
at the call site. Put its `before` method in an ordinary `impl`.

<!-- run: 1 2 -->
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

fn i32 main() {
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

Try changing `>` to `>=`. Now a record can come before itself.
That's a broken comparator even if a small example happens to look
sorted. When searching the result with `lower_bound_by`, pass the
same order you sorted with.

## Did we keep every score?

A function that overwrites every score with zero would leave the
scores in order. We also want the same number of occurrences of each
score. Here we ask about an arbitrary byte `x`.

```wky
pub fn bool reorder(mut []u8 sizes, u8 x)
    ensures result == true
    ensures forall(i in 0..sizes.len - 1) sizes[i] <= sizes[i + 1]
{
    i64 before = sizes.count(x);
    sizes.sort();
    return sizes.count(x) == before;
}
```

With `wky check scores.wky`, the first clause requires the
count comparison to succeed for every choice of `x`. The second compares
neighbors. Neither property distinguishes the order of records
with equal keys in the earlier example.

For supported slice operations, the verifier also knows that a
zero count rules out a matching element and that a successful
`find` supplies an index into the slice. Sorting a subrange leaves
elements outside that range alone.

## Ordering algorithms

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

Choose mergesort if equal keys must preserve their order and an auxiliary
buffer is acceptable. Choose the default sort for the usual unstable,
bounded-cost case. Use the same comparison for sorting and searching.

[Algorithm signatures](../api/std.algo.md) · [Sorting a vector](collections.md)
