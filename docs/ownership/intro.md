# How long can I keep a slice?

[Whisky manual](../README.md) / [Writing safe programs](../README.md#writing-safe-programs)

Say you're reading a log, one line at a time. Almost every line goes
straight to the terminal. Occasionally you want to keep one. Do you have
to copy every line just in case?

Let's start with a line that we don't keep. We'll use a tiny buffer
so we can see everything that happens to it.

<!-- run: hi\nHi -->
```wky
pub fn i32 main() {
    [3]u8 buf = {104, 105, 10};
    []u8 line = buf[0..2];
    println("{line}");
    buf[0] = 72;
    println("{buf[0..2]}");
    return 0;
}
```

This prints `hi` and then `Hi`. Now move the assignment up one line.

<!-- reject: live binding -->
```wky
pub fn i32 main() {
    [3]u8 buf = {104, 105, 10};
    []u8 line = buf[0..2];
    buf[0] = 72;
    println("{line}");
    return 0;
}
```

You might expect `Hi`. The slice points at the very bytes we changed.
Still rejects the write precisely because we'd see it through a
read-only view we're still using.

Why did the first program work? `line` is in scope right to the closing
brace in both programs. In the first one, we've finished reading it by
the time we write to `buf`. That's when the borrow can end.

## Keeping the line

We know this particular line is two bytes long. Change the type of the
binding and give it a range of known length.

<!-- run: hi\nHi -->
```wky
pub fn i32 main() {
    [3]u8 buf = {104, 105, 10};
    [2]u8 saved = buf[0..+2];
    buf[0] = 72;
    println("{saved[..]}");
    println("{buf[0..2]}");
    return 0;
}
```

Now `saved` has its own two bytes. We can refill the buffer as often as
we like. If we don't know the length until we run the program, we can
use a [vector](../library/collections.md) and append the bytes to it.

There's a third possibility. If we own the buffer, we can give the whole
thing away. That's handy if the next stage of the program runs on a
different thread.

## Giving the buffer away

Run this one with `wky run --contracts pair.wky`. We want to see who
frees the buffer. With the default checks, `own` itself is a problem
because it can trap if the allocation fails.

<!-- run: 42 -->
```wky
fn i32 sum(take owner<i32> pair) {
    return pair[0] + pair[1];
}

pub fn i32 main() {
    owner<i32> pair = own(2);
    pair[0] = 20;
    pair[1] = 22;
    println("{sum(take pair)}");
    return 0;
}
```

`own(2)` gives us two zero-initialized elements. Someone has to free
them. Until the call that's `main`'s job. After the call it's already
been done, when `sum` returned. Try reading `pair[0]` again in `main`.

If all we ever want is the sum, a better signature is probably
`fn i32 sum([]i32 pair)`. Then the caller can keep using the buffer.
Neither signature says there are at least two elements. For that, use a
[fixed array or prefix](../sequences/intro.md) or
[a precondition](../verification/intro.md).

[Returning and storing views](views.md) · [Access modes and cleanup](reference.md) · [Common mistakes](pitfalls.md)
