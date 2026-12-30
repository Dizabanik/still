# Why is the vector empty?

[Whisky manual](../README.md) / [Libraries and native code](../README.md#libraries-and-native-code)

`std.vec.with_capacity(8)` gives us space for eight scores. Try
printing `scores[0]` immediately after the declaration below. The
subscript fails. We haven't put a score there yet.

<!-- run: 7 1 -->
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
[Review ownership across calls](../verification/review.md#trace-ownership-across-a-call)

[Sorting and comparators](sorting.md) · [Maps and sets](maps.md) · [Bulk edits](../sequences/edits.md)

## Do we still need the check before a pop?

Here we use the built-in `vec_pop`, which requires a live element.
The library method `v.pop()` above handles an empty vector for us.

```wky
pub fn i32 last_or(i32 price, i32 fallback)
    ensures result == price || result == fallback
{
    vec<i32> v = vec_new();
    if (!vec_try_reserve(v, 1)) { return fallback; }
    vec_push(v, price);
    return vec_pop(v);
}
```

Run `wky verify prices.wky`. If the reservation fails, we return
immediately. Otherwise the empty vector has room for one element.
The push establishes both the length and the value we'll pop.
Remove the push and the pop becomes unsafe.

Read the inventory by property. In this example Still can report
`contracts=verified` for the returned value while allocation and
trap freedom remain unresolved. See [reading the inventory](../verification/review.md#read-the-inventory)
before relying on the result.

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

<!-- run: 42 -->
```wky
import collections.map;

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
archives. With a matching installation, `wky` links them for you.

```sh
wky build --contracts lookup.wky -o lookup
./lookup
```

Ordered containers and the small-vector implementation use Abseil-backed
runtime code. See the [collection
fixtures](../../scripts/test_phase8_collections.py) for native linking and
capacity-failure examples.
