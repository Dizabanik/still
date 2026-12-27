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
| `v.pop()` | Remove the last element as `option<T>`. `none` means the vector was empty. The allocation stays available. |
| `v[index]` | Index a live element with the ordinary bounds checks. |
| `v.get(index)` | Return `option<ref<T>>` for a single checked read-only borrow. Out-of-range indices return `none`. |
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

## Maps and sets

| Import | Type | Use |
| --- | --- | --- |
| `std.map` | `map<K, V>` | Hash lookup, insertion and removal by key. |
| `std.set` | `set<T>` | Hash-based membership and deduplication. |
| `std.ordered_map` | `ordered_map<K, V>` | Ordered traversal and lower-bound lookup. |
| `std.ordered_set` | `ordered_set<T>` | Membership and traversal in key order. |

`new()` creates an empty container. `insert` is fallible and returns
`ok(true)` for a new key. In a map, `ok(false)` means it replaced the
value. In a set it means the key was already present. Hash containers
accept `reserve(n)` to reduce growth work before a batch of insertions.
An allocation failure during an Abseil B-tree split terminates the
process because the tree cannot safely continue after a partial split.

```wky
import std.map;

struct JobKey { i32 id; }
struct Job { i32 priority; bool ready; }

pub fn collection_key collection_key(JobKey key) {
    return collection_key(key.id);
}

fn result<i32, collection_err> priority() {
    map<JobKey, Job> jobs = map<JobKey, Job>.new();
    try(jobs.insert(JobKey{id: 7}, Job{priority: 42, ready: true}));
    return match jobs.get(JobKey{id: 7}) {
        some(job) => ok(job.priority),
        none => ok(0),
    };
}
```

`get` and `lower_bound` return read-only borrows of values already in
the map. Use the borrow before the next mutation of the map. A map
takes ownership of the value passed to `insert`, including on a failed
insertion. Use `take_value` to remove and recover the value. Replacement,
`remove`, `clear` and scope exit drop values still in the map.

### Key identity

Integer and boolean keys use a machine-word representation. Floating-point
keys treat the two signed zeros as equal and group NaNs after positive
infinity. String and read-only byte-slice keys compare by bytes, including
embedded zeros. The backend copies byte keys at insertion, so the caller
can reuse the original buffer. Kama supplies hash indexes. Abseil B-trees
supply ordered indexes.

For byte keys, Kama uses the hash to find candidate entries. A candidate
matches only when its byte length and contents match the lookup key.
Strings with the same hash can therefore be separate keys.

For a custom type, add a `collection_key` overload that projects the fields
that define its identity. The projection must return the same representation
kind for every key of that type. Equal projections identify the same entry.
Encode every field that participates in equality. A hash digest used as the
projection can merge distinct records before Kama compares their keys.
An ordered container compares word projections numerically and byte
projections lexicographically.

```wky
import std.map;

struct AssetKey {
    [128]u8 identity;
    [256]u8 metadata;
}

pub fn collection_key collection_key(AssetKey key) from(key) {
    return collection_key(key.identity[0..128]);
}
```

`identity` is a fixed-size array stored inside the record.
`key.identity[0..128]` borrows all 128 bytes, and `from(key)` tells Still
that the returned `collection_key` borrows from the input record. The
record must stay alive while the projection is in use. When a hash map
inserts a new key, Kama copies those bytes into the table. Two
`AssetKey` values with identical `identity` bytes refer to the same entry
even if their `metadata` differs.

### Traverse an index

Create a `collection_cursor.new()` and pass it with a writable byte buffer
to `next`. A map returns `ok(some(value))` or `ok(none)`; a set returns
`ok(true)` or `ok(false)`. Inspect the current key projection with
`cursor.word_key()`, `cursor.signed_key()` for a signed integer, or the
first `cursor.byte_len()` bytes of the buffer when `cursor.is_byte_key()`
is true. The cursor reports the projected key when a custom type defines
its identity this way.

If `next` returns `BufferTooSmall`, use `cursor.required_bytes()` to
grow the buffer and retry. Preserve its previous key bytes when growing
the buffer for an ordered cursor. Start a new cursor after a mutation.
Hash traversal order is unspecified.

The CMake build and install link the required collection archives for
ordinary executable builds. When linking emitted objects separately, use
`-lwky_kama` for hash containers or `-lwky_absl` and a C++ linker for
ordered containers, followed by `-lwky_col_alloc`.

## Containers with an explicit allocator

Choose the source modules in [`lib/collections`](../../lib/collections)
when a data structure needs a particular allocation budget or policy.
Use `alloc_ctx` from `contracts.wky` to create the container and pass it
to operations that can grow or free storage. Keep it alive through the
container's last use. Match typed errors for allocation and capacity
failures. Use the matching destroy operation with the context.

| Need | Type | Module |
| --- | --- | --- |
| Queue operations at both ends | `deque<T>` | `deque.wky` |
| Next item by priority | `pqueue<T>` | `pqueue.wky` |
| Vector storage supplied through a provider | `alloc_vec<T>` | `vec_in.wky` |
| Small sequences that may spill to larger storage | `small_vec<T>` | `small_vec.wky` |
| Hash lookups through the explicit allocator | `map_u64`, `bytes_map`, `f64_map`, `owned_map_u64`, `set_u64`, `bytes_set` | `map.wky` and `set.wky` |
| Ordering through the explicit allocator | `ordered_map_u64`, `ordered_set_u64` | `ordered_map.wky` and `ordered_set.wky` |

The example below inserts and reads one entry. Use the same context
for each operation that can allocate or free storage. The two zeros in
`col_ctx_new` disable injected failure and the configured byte budget.

```wky
import "lib/collections/map.wky";

fn result<u64, map_err> store_and_read(mut map_u64 table, mut alloc_ctx ctx) {
    try(map_u64_put(mut table, mut ctx, 10, 42));
    return map_u64_get(table, 10);
}

pub fn i32 main() {
    alloc_ctx ctx = match col_ctx_new(1, 0, 0) {
        ok(value) => move(value),
        err(_) => { return 1; },
    };
    map_u64 table = match map_u64_new(mut ctx, 0, 0) {
        ok(value) => move(value),
        err(_) => { col_ctx_destroy(take ctx); return 1; },
    };
    auto found = store_and_read(mut table, mut ctx);
    auto closed = map_u64_destroy(take table, mut ctx);
    col_ctx_destroy(take ctx);
    match closed {
        ok(_) => {},
        err(_) => { return 1; },
    }
    match found {
        ok(value) => { println("{value}"); },
        err(_) => { return 1; },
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
