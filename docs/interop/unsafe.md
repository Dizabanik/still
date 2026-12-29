# What does unsafe leave to me?

[Whisky manual](../README.md) / [Libraries and native code](../README.md#libraries-and-native-code)

A native API may hand you a `T*`. The pointer by itself has no checked
extent or owner. When dereferencing it in `unsafe`, you are responsible
for its lifetime, alignment and bounds.

<!-- run: 42 -->
```wky
unsafe fn i32 read_raw(i32* address) {
    return address[0];
}

pub fn i32 main() {
    i32 value = 42;
    unsafe { println("{read_raw(&value)}"); }
    return 0;
}
```

Here the address comes from a live local and the call only reads the first
element. A native function that keeps the pointer after returning needs
storage that lives longer. A foreign allocation also needs its matching
deallocator. [C interop](c.md)

## How small can the unsafe block be?

If you're wrapping a C routine that reads one word, take a reference or
a fixed-size array in the public interface. Derive the address inside
the wrapper. Review whether the routine can write through the pointer,
keep it, or call you back before returning. A read-only pointer in your
own declaration says little about what a different binary actually does.

If the caller has to establish a condition you can't check, keep the
function `unsafe fn` and document the condition alongside it. An unsafe
block doesn't make an overflowing integer fit or let you use a moved owner.

For dynamically allocated memory, pair the allocation and its matching
deallocator in the same scope. [An example with malloc](libc.md) shows
the failure path too. [Strict policy](../verification/release.md) can
exclude code that an ordinary build accepts.
