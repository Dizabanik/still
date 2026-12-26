# Collections and sorting

A vector owns a buffer and tracks how much of it contains elements. It
can grow the allocation when the buffer fills. Sorting and searching are
operations on ranges, so the same functions work with a vector or an
array. Here the sort takes a writable borrow and the search takes a
read-only slice of that same buffer.

```wky
import std.vec;
import std.algo;

fn i32 main() {
    vec<i32> scores = std.vec.with_capacity(8);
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

## Length, capacity, and views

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

Capacity matters because growing a vector can replace its backing
allocation. Reserving once before an append loop can avoid allocations in
the loop. It also explains why a read through a previously obtained view
cannot follow a conflicting push or reserve. Still tracks that dependence
through `get` and `view`, even if the buffer is accessed through an alias.
[Review ownership across calls](../compiler-and-toolchain/reviewing-safety.md#trace-ownership-across-a-call)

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

## Containers with an explicit allocator

Choose the source modules in [`lib/collections`](../../lib/collections)
when a data structure needs a particular allocation budget or policy.
Use `AllocCtx` from `contracts.wky` to create the container and pass it
to operations that can grow or free storage. Keep it alive through the
container's last use. Match typed errors for allocation and capacity
failures. Use the matching destroy operation with the context.

| Need | Module |
| --- | --- |
| Queue operations at both ends | `deque.wky` |
| Next item by priority | `pqueue.wky` |
| Vector storage supplied through a provider | `vec_in.wky` |
| Small sequences that may spill to larger storage | `small_vec.wky` |
| Hash lookups for supported keys | `map.wky` and `set.wky` |
| Ordered iteration and range lookup | `ordered_map.wky` and `ordered_set.wky` |

The example below inserts and reads one entry. Use the same context
for each operation that can allocate or free storage. The two zeros in
`col_ctx_new` disable injected failure and the configured byte budget.

```wky
import "lib/collections/map.wky";

fn result<u64, MapErr> store_and_read(mut MapU64 table, mut AllocCtx ctx) {
    try(map_u64_put(mut table, mut ctx, 10, 42));
    return map_u64_get(table, 10);
}

pub fn i32 main() {
    AllocCtx ctx = match col_ctx_new(1, 0, 0) {
        Ok(value) => move(value),
        Err(_) => { return 1; },
    };
    MapU64 table = match map_u64_new(mut ctx, 0, 0) {
        Ok(value) => move(value),
        Err(_) => { col_ctx_destroy(take ctx); return 1; },
    };
    auto found = store_and_read(mut table, mut ctx);
    auto closed = map_u64_destroy(take table, mut ctx);
    col_ctx_destroy(take ctx);
    match closed {
        Ok(_) => {},
        Err(_) => { return 1; },
    }
    match found {
        Ok(value) => { println("{value}"); },
        Err(_) => { return 1; },
    }
    return 0;
}
```

The program prints `42`. The module uses the Kama and allocator
archives. For a source file at `lookup.wky`, the link looks like this.

```sh
still lookup.wky -L build-cmake -l wky_kama -l wky_col_alloc -o lookup
./lookup
```

Ordered containers and the small-vector implementation use Abseil-backed
runtime code. See the [collection
fixtures](../../scripts/test_phase8_collections.py) for native linking and
capacity-failure examples.
