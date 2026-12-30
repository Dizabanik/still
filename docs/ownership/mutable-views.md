# Returning a writable view

[Whisky manual](../README.md) / [Writing safe programs](../README.md#writing-safe-programs)

A price level has a price and a quantity. We want to hand a caller
the quantity to edit. If we return a `u32`, the caller gets a copy.
How do we let the caller change the original?

Here the caller in `update.wky` changes a bid for seven lots to four.

<!-- run: 101 4 -->
```wky
struct Level { u32 price; u32 size; }

pub fn mut ref<u32> quantity(mut Level level) from(level) {
    return mut level.size;
}

pub fn i32 main() {
    Level bid = { price: 101, size: 7 };
    auto slot = quantity(mut bid);
    *slot = 4;
    println("{bid.price} {bid.size}");
    return 0;
}
```

In the output of `wky run update.wky`, the price is still `101`
and the quantity is now `4`.
`mut ref<u32>` gives us one writable slot. The `from(level)` clause
tells us which argument keeps the slot alive. In the body, `mut level.size`
borrows the field. At the call, `mut bid` gives the function permission
to make that loan. The assignment through `*slot` changes `bid.size`.

## When can we use the original again?

If `bid.size = 9;` comes immediately **before** `*slot = 4;`,
`wky check update.wky` rejects it. There would be two ways to
write the same field while `slot` is live. Move the assignment immediately **after**
`*slot = 4;` instead. It now prints `101 9`. The loan ends at the
last use of the reference.

A writable result must come from writable storage. Try removing `mut`
from the parameter of `quantity`. A read-only borrow can't grant write
access. A reference to a local variable would also fail, since the
variable dies when the function returns.

If a function can choose between two arguments, list both in
`from(a, b)`. The caller must allow for either choice. A vector
can't grow while a returned reference to one of its elements is live.

## What if there is no first element?

<!-- run: 4 -->
```wky
fn option<mut ref<u32>> first(mut []u32 sizes) from(sizes) {
    if (sizes.len == 0) { return none(); }
    return some(mut sizes[0]);
}

pub fn i32 main() {
    [2]u32 sizes = {7, 9};
    match first(mut sizes) {
        some(slot) => { *slot = 4; },
        none => { return 1; },
    }
    println("{sizes[0]}");
    return 0;
}
```

Use `some(mut sizes[0])` to lend the element without copying it. Try
passing `mut sizes[0..0]`. The empty slice takes the `none` path.
If a caller needs to know why the lookup failed, use
`result<mut ref<u32>, E>` and return `ok(mut sizes[i])` after checking
the index. Wrapping a borrow in an option or a result preserves its
connection to the original storage.

## Every other element

Six samples hold three stereo frames, left then right. We'd like to
silence the left channel without copying it out and back.

<!-- run: 0 2 0 6 -->
```wky
fn mut stride<i32> left(mut [6]i32 audio) from(audio) {
    return mut audio[0..6 step 2];
}

pub fn i32 main() {
    [6]i32 audio = {1, 2, 3, 4, 5, 6};
    auto channel = left(mut audio);
    channel.fill(0);
    println("{audio[0]} {audio[1]} {audio[4]} {audio[5]}");
    return 0;
}
```

The stride visits indices 0, 2 and 4. Try `step -2` on the same
half-open interval. It starts at the last element and visits 5, 3
and 1, so this time it silences the right channel.

For consecutive elements, use `mut []i32` and return a writable
slice such as `mut audio[0..2]`. With an input of unknown length,
check that the range fits before forming the view. A `from` clause
tells us about the source of the borrow. It gives no length guarantee.

A write through any of these views can invalidate a fact about its
source. If the quantity was previously checked as an array index,
check the updated quantity before indexing again.

[Ranges and strides](../sequences/reference.md) ·
[Proving that the price stays the same](../verification/lean-model.md)
