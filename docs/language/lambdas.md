# What does a lambda remember?

[Whisky manual](../README.md) / [The language](../README.md#the-language)

Suppose we accept any price up to a limit. We set the limit to 100,
make a function to test prices, then raise the limit to 110. Will the
function accept 105?

<!-- run: false 110 -->
```wky
pub fn i32 main() {
    i32 limit = 100;
    auto accepts = [limit](i32 price) { return price <= limit; };
    limit = 110;
    println("{accepts(105)} {limit}");
    return 0;
}
```

No. The function still uses 100. The expression beginning with `[limit]` is a
**lambda**. When we create it, `[limit]` copies the current value of
`limit`. When we call it, we supply just the price. A function together
with the values it captures is called a **closure**.

Write the types of the parameters. Still infers the result from the
`return` statements, which must agree. A body with no return value
has result type `void`. You can also give the result type explicitly,
as in `[limit](i32 price) -> bool { return price <= limit; }`.
A lambda is an expression, so you can call it straight away by putting
`(105)` after the closing brace.

If we want to use whichever limit applies at the time of the call,
we can pass it as a second argument. Would `[&limit]` work instead?
Try it. Still rejects the assignment to `limit` because `accepts`
holds a read-only borrow until the call.

## Choosing what to capture

| Capture | What the lambda gets | What happens to the original |
| --- | --- | --- |
| `[limit]` | A copy | You can still change `limit` independently. |
| `[&prices]` | A read-only borrow | You can read the prices, but a write must wait. |
| `[mut total]` | An exclusive borrow | Access `total` through the lambda until its last use. |
| `[take packet]` | Ownership of the packet | The packet has moved. |
| `[n = vec_len(prices)]` | The result of evaluating the expression once | Later changes to the vector leave `n` alone. |

Separate captures with commas. Write `[]` when you need none. Each
outer local used in the body needs a capture, even in a nested lambda.
Still rejects duplicate entries and implicit capture lists such as `[=]`
and `[&]`. For a move-only value such as a vector, choose a borrow or
`take`. A plain `[packet]` would require a copy.

## Whose counter changes?

Sometimes we want a counter that belongs to the function. Put
`mutable` after the parameters to let the body change its own copy.

<!-- run: 8 9 7 -->
```wky
pub fn i32 main() {
    i32 n = 7;
    auto next = [n]() mutable {
        if (n < 2147483647) { n += 1; }
        return n;
    };
    i32 first = next();
    i32 second = next();
    println("{first} {second} {n}");
    return 0;
}
```

The second call starts where the first left off. The outer `n` is
still 7. The guard stops the counter at the largest `i32`. We could
dispense with the outer variable altogether by writing `[n = 7]() mutable`.

Now suppose the caller wants the total. We can borrow it with
`[mut total]`. There's a problem with the placement of the print here.

<!-- reject: cannot read `total` -->
```wky
pub fn i32 main() {
    i64 total = 0;
    auto add = [mut total](i32 n) { total = sat_add(total, (i64)n); };
    add(5);
    println("{total}");
    add(7);
    return 0;
}
```

The second call keeps the exclusive borrow live across the print.
Move the print below `add(7)` and it prints 12. There's no need for
an extra scope. The borrow ends at the last use of `add`.
`[mut total]` already makes the call mutable. Adding `mutable`
would also let the body change its own stored values.

## Giving a captured value away

Moving a packet *into* a lambda still lets us inspect it many times.
What if we want to hand it back to the caller? In the output of
`wky run --contracts packet.wky`, the length is still three.
What happened to the original vector?

<!-- run: 3 -->
```wky
pub fn i32 main() {
    vec<u8> packet = {4, 5, 6};
    auto unpack = [take packet]() once { return move(packet); };
    auto data = unpack();
    println("{vec_len(data)}");
    return 0;
}
```

`[take packet]` moves the vector into `unpack`. To give it a different
name inside the body, use `[bytes = take packet]` and return `move(bytes)`.

The call consumes `unpack`, so its body can move the vector out again.
Without `once` the body would have to leave a packet for the next call. A second call to `unpack()` is a use after a move.

`once` means *at most once*. If we never call `unpack`, ordinary
[scope cleanup](../ownership/reference.md) drops its packet.

## A contract on a lambda

Here the caller has to establish that the used quantity fits. The
body has to prove that it returns exactly what remains.

<!-- run: 75 -->
```wky
pub fn i32 main() {
    auto remaining = [](u32 limit, u32 used) -> u32
        @effects(none) @no_abort
        requires used <= limit
        ensures result + used == limit
    { return limit - used; };
    println("{remaining(100, 25)}");
    return 0;
}
```

Try `remaining(25, 100)`. Still reports a failed precondition at
the call. Now restore the arguments and change the body to
`return 0;`. The subtraction is gone, but the postcondition fails.

Place `@effects(...)`, `@noalloc`, `@no_abort` or `@total` before
the contract clauses. The [usual proof rules](../verification/intro.md)
apply to a direct call. If the lambda can change a captured value,
a fact about that value from before the call may no longer hold.
For example, after a call through `[mut indices]`, check the new
index before using it to read another array.

[Passing a lambda to a loop](../generics/functions.md#passing-a-lambda) ·
[Storing a lambda](../generics/boxes.md) ·
[Sending a value to a worker](../concurrency/intro.md)
