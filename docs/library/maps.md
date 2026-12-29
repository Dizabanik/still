# What counts as the same key?

[Whisky manual](../README.md) / [Libraries and native code](../README.md#libraries-and-native-code)

Suppose a job's priority changes while it's waiting. Should looking
it up with the old priority still work? That depends on what you
use as its key. Here we'll give each job a permanent identifier.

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
to `next`. A map returns `ok(some(value))` or `ok(none)`. A set returns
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

## Updating an entry in place

For the explicit-allocator `map_u64`, `bytes_map` and `ordered_map_u64`
you can borrow an entry for a block. Given an initialized `map_u64 m`,
the first access below starts a missing count at ten. The second
finds the existing value, so the default of 99 is never inserted.

<!-- run: 16 -->
```wky
import collections.map;

pub fn i32 main() {
    alloc_ctx ctx = match col_ctx_new(1, 0, 0) {
        ok(value) => move(value),
        err(_) => { return 1; },
    };
    defer col_ctx_destroy(take ctx);
    map_u64 m = match map_u64_new(mut ctx, 0, 0) {
        ok(value) => move(value),
        err(_) => { return 1; },
    };
    defer _ = map_u64_destroy(take m, mut ctx);
    with (mut m.entry(7, 10) as count) { count += 5; }
    with (mut m.entry(7, 99) as count) { count += 1; }
    match map_u64_get(m, 7) {
        ok(value) => { println("{value}"); },
        err(_) => { return 1; },
    }
    return 0;
}
```

The result is 16. Finish the block before doing anything that might
invalidate the entry. [Creating the map and its allocator](collections.md#containers-with-an-explicit-allocator)

[Hash map](../api/std.map.md) · [Ordered map](../api/std.ordered_map.md) · [Cursors](../sequences/iterators.md)
