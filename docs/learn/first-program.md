# Which byte did we receive?

[Whisky manual](../README.md) / Getting started

A message arrives as three bytes. Which one contains the first
character? We'll start with this little program in `read.wky`.

<!-- run: 65 -->
```wky
pub fn i32 main() {
    [3]u8 message = {2, 65, 66};
    println("{message[1]}");
    return 0;
}
```

```console
$ wky run read.wky
65
```

Why 65? The first element is `message[0]`. We're treating that byte as a
length. The next two bytes are the message itself. For the moment we'll
print the first of them as a number.

Read `[3]u8 message` from the name outwards. `message` is an array of
three unsigned bytes. Try replacing `u8` with `i32`. That changes how much
storage the array takes up. It doesn't change the number of elements.

`main` is a function. Its result has type `i32`, a signed 32-bit integer.
The shell sees the zero we return as a successful exit. The line you saw
came from `println`, which evaluates the expression between braces.

## Pass the message to a function

It would be odd to require every message to be three bytes long.
A slice, written `[]u8`, lets the same function accept messages of
different lengths.

<!-- reject: slice index may be out of bounds -->
```wky
@no_abort
fn u8 first_byte([]u8 message) {
    return message[1];
}

pub fn i32 main() {
    [3]u8 message = {2, 65, 66};
    println("{first_byte(message)}");
    return 0;
}
```

`@no_abort` says that the function must never trap. This is one
of the checks `wky` already requests, so you can also try leaving
the annotation off.

Here `wky check read.wky` points to `message[1]`. Still has to
show that the slice contains at least two bytes. We passed three,
but the function's parameter type permits even an empty slice.
Still can't infer that bound for this helper.

Try changing the declaration inside `main` to `[1]u8 message = {0};`.
Now we have a perfectly good empty message. What should the function
return when there's no first byte?

## Give the caller a choice

<!-- run: empty -->
```wky
fn option<u8> first_byte([]u8 message) {
    if (message.len < 2 || message[0] == 0) { return none(); }
    return some(message[1]);
}

pub fn i32 main() {
    [1]u8 message = {0};
    match first_byte(message) {
        some(byte) => { println("{byte}"); },
        none => { println("empty"); },
    }
    return 0;
}
```

This time `wky run read.wky` prints `empty`.

Here `none()` constructs a value. In the `match`, `none` is a pattern.
The other pattern gives the byte a name that's only in scope where we
know we have one.

There's a reason the length test comes first. If it succeeds, `||` skips
the expression on its right. Even a slice with no header is safe to pass.

We still have a bug. With `{2, 65}` we'll cheerfully print `65`, even
though the sender promised us another byte. [Let's check the entire
message](decoder.md).
