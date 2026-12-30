# Did we get the whole message?

[Whisky manual](../README.md) / Getting started

In [the first program](first-program.md) we lumped missing input and an
empty message together. A reader on a socket needs to tell them apart.
It can deliver an empty message immediately. For an incomplete one it
needs to wait for more bytes.

We'll allow the buffer to contain several messages. If the bytes are
`2, 65, 66, 1, 67`, only `65, 66` belong to the first payload.

<!-- run: AB -->
```wky
enum ShortRead { Header, Body }

fn result<[]u8, ShortRead> payload([]u8 input) from(input) {
    if (input.len == 0) { return err(ShortRead.Header); }
    i64 count = input[0];
    if (count > input.len - 1) { return err(ShortRead.Body); }
    return ok(input[1..+count]);
}

pub fn i32 main() {
    [5]u8 bytes = {2, 65, 66, 1, 67};
    match payload(bytes) {
        ok(body) => { println("{body}"); },
        err(_) => { println("need more bytes"); },
    }
    return 0;
}
```

The program prints `AB`. `1..+count` means “start at index one and take
`count` elements”. Try a zero length. The result is a successful slice of
length zero, so `println` prints a blank line. Now set the first byte to
`5`. There are only four bytes left. We get `ShortRead.Body`.

## Who owns the two bytes?

`body` still points into `bytes`. The signature tells you that, even if
you can't see the implementation. `from(input)` says where the returned
view can come from. It doesn't say which part we took, or how long it is.

Suppose we want to receive the next batch into the same buffer. Can we
overwrite it before printing the first message? Try adding
`bytes[1] = 90;` just before the print in the success arm. Still can see
that we have another use of `body` coming up. Move the write after the
print and the conflict goes away.

This gives us two reasonable designs. We can finish processing a batch
before refilling the buffer, or we can [copy the bytes we need to
keep](../ownership/intro.md). Returning a view makes this decision the
caller's.

## Could we have missed a bounds check?

Borrow checking caught the write. It wouldn't catch a mistake like
requiring one byte when we need two. The default `wky` checks include the bounds proof. We'll write
`@no_abort` to keep that promise even under `--contracts`.

For this experiment we'll use zero as a fallback whenever we can't
read the first byte of a payload. That loses the distinction between
a missing byte and an actual zero. We'll keep the decoder above for
callers that need to tell them apart.

Save this smaller function as `first.wky`. With Z3 installed, run
`wky check first.wky`.

<!-- reject: slice index may be out of bounds -->
```wky
@no_abort
pub fn u8 first_byte_or_zero([]u8 message) {
    if (message.len < 1 || message[0] == 0) { return 0; }
    return message[1];
}
```

Still finds a way to reach `message[1]` when `message.len` is one.
A header promising a nonempty payload is enough to get past our guard.
It doesn't mean any of the payload has arrived.

```wky
@no_abort
pub fn u8 first_byte_or_zero([]u8 message) {
    if (message.len < 2 || message[0] == 0) { return 0; }
    return message[1];
}
```

With the new guard, if we get as far as reading the header, both
subscripts are in bounds. Still can now prove `@no_abort`. Try
returning `message[0]` on the last line. That passes too. We've told
Still that the function must be safe, but we haven't told it which
byte to return.

[Specify the result of a function](../verification/intro.md) or
[handle the two kinds of short read](../language/errors.md).
