# Which byte did we receive?

[Whisky manual](../README.md) / Getting started

Save this in `read.wky`. We'll turn it into a small decoder.

<!-- run: 65 -->
```wky
pub fn i32 main() {
    [3]u8 message = {2, 65, 66};
    println("{message[1]}");
    return 0;
}
```

```console
$ still read.wky -o read-message
$ ./read-message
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
Let's give our function a slice, written `[]u8`. Replace the whole file
with this version.

<!-- run: 65 -->
```wky
fn u8 first_byte([]u8 message) {
    return message[1];
}

pub fn i32 main() {
    [3]u8 message = {2, 65, 66};
    println("{first_byte(message)}");
    return 0;
}
```

`still --check read.wky` accepts this. What will happen if the only byte
we receive is `0`?

Try changing the declaration inside `main` to `[1]u8 message = {0};`.
The call still makes sense as far as the types are concerned. When the
program runs, the bounds check stops it at `message[1]`. That's a poor
way to treat a perfectly good empty message.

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

Here `none()` constructs a value. In the `match`, `none` is a pattern.
The other pattern gives the byte a name that's only in scope where we
know we have one.

There's a reason the length test comes first. If it succeeds, `||` skips
the expression on its right. Even a slice with no header is safe to pass.

We still have a bug. With `{2, 65}` we'll cheerfully print `65`, even
though the sender promised us another byte. [Let's check the entire
message](decoder.md).
