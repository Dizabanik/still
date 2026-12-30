# Calling C and exporting Whisky

[Whisky manual](../README.md) / [Libraries and native code](../README.md#libraries-and-native-code)

Can a C function keep an address after it returns? You won't find
the answer in its prototype. Check the library's lifetime rules as
well as the calling convention. We'll begin with a call that doesn't
need a pointer at all.

## Import a C function

```wky
extern "c" fn i32 triple(i32 value);

fn i32 main() {
    unsafe {
        println("{triple(14)}");
    }
    return 0;
}
```

With the C definition `int triple(int value) { return value * 3; }` in
`triple.c` and the Whisky caller in `app.wky`, the two sources link together as follows.

```sh
wky run --contracts app.wky triple.c
```

The program prints `42`. `wky` compiles the C source into
`.wky-build/` and passes the object to Still. We use `--contracts`
because the compiler has no proof for the external function. If you
already have `triple.o`, pass `--link-object triple.o` in place of
`triple.c`. Use `-L <dir> -l <name>` for a native library. `i128` and `u128` map to
`__int128` and `unsigned __int128` (16-byte size and 16-byte alignment on
AAPCS64 and SysV AMD64) in direct C signatures, `@c_layout` structs, and
generated headers. Supported signatures with
records passed by value use Clang ABI lowering. For a scalar-only import,
`extern "c" @c_abi fn ...;` requests the same adapter path.

For effect checking, an unannotated foreign declaration can perform
all effects. If you've checked that `triple` has no tracked effects,
put `@effects(none)` before its `extern` declaration. This is a trusted
claim and says nothing about overflow in C. [Foreign effect bounds](../language/effects.md#when-still-cannot-see-the-body)
matter even inside `unsafe`.

## Export Whisky to C

In the other direction, `@c_abi` gives a public Whisky function a C
calling convention. A generated header keeps its declaration in sync
with the compiled object.

```wky
@c_abi pub fn i64 whisky_add(i32 left, i32 right) {
    return (i64)left + (i64)right;
}
```

```sh
wky build -c arithmetic.wky -o arithmetic.o --emit-c-header arithmetic.h
clang caller.c arithmetic.o -lm -pthread -o caller
```

The sum of two `i32` values always fits in the widened `i64` result.
Include `arithmetic.h` in the caller and call `whisky_add(20, 22)`.
The generated C header works with C++ and declares C linkage.
To distribute a library instead of an object, use
`--shared -o <path>` or `--static-library -o <path>`.

## C records

| Form | ABI behavior |
| --- | --- |
| `@c_layout struct Point { ... }` | Native C field order and alignment for supported concrete fields. |
| `@c_layout struct Context;` | Opaque type. Use `Context*` without completing the layout. |
| `@c_layout @packed struct Packet { ... }` | Packed layout. Direct reads and writes work when a field is unaligned, while borrowing it by address requires alignment. |
| `@c_layout @c_union struct Word { ... }` | C union. Members overlap at offset zero. Access requires `unsafe` and the caller must track which member is valid. |
| `@align(N)` | Explicit power-of-two record alignment, from 1 to 4096 bytes. |

Layout queries include `sizeof(Type)`, `alignof(Type)` and
`offsetof(Type, field)`. Export public types and fields needed by generated
headers. Keep Whisky's internal slice, owner, reference, enum and result
representations out of native signatures. Pass an explicit pointer and
length or use a native-layout record. Use a matching deallocator for native
resources. A pointer retains its foreign lifetime and bounds obligations
when it crosses into Whisky.

## Generate imports

Use the header importer when the declaration is already maintained in a C
header or when hand-transcribing a record would risk layout drift.

```sh
still-import-header geometry.h --function point_length --record Point -o geometry.wky
```

Import the generated file with `import "geometry.wky";` and link the
native implementation. From a source checkout, use
`python3 scripts/import_c_header.py` with the same arguments. Repeat
`--function`, `--record` and `--enum` to select declarations. Use
`--language c++` for C++ headers with a `.h` extension, and match the native
build's Clang, include paths and defines with `--clang`, `-I` and `-D`.

The importer follows record dependencies and lowers selected C enums
to integer aliases with constants. For bit-fields or field-level
alignment it can emit byte-backed records with generated accessors.
Use the generated accessors to read and write bit-fields. Unsupported
signatures, including flexible array layouts and variadic callback types,
need explicit native wrappers. `--cache-dir <dir>` caches imports using
the options, toolchain and transitive headers. `--metadata <file>` records
the inputs and cache status.

## Callbacks

Use a callback to pass behavior to a native routine with a fixed function
pointer signature.

`callback<R, A, B>` represents a native function pointer returning `R`
and taking `A` and `B`. Use `callback<R>` for no arguments. A supported
`@c_abi` function can initialize one with `&function_name`. Calling it
requires `unsafe`, and a null call traps.

A [lambda](../language/lambdas.md) with an empty capture list can
supply the pointer directly.

<!-- run: 42 -->
```wky
@noalloc
fn i32 convert(@effects(none) callback<i32, i32> f, i32 n) {
    unsafe { return f(n); }
}

pub fn i32 main() {
    i32 value = convert([](i32 x) { return x * 2; }, 21);
    println("{value}");
    return 0;
}
```

Still generates the native entry point. A function pointer has no
place for a saved value such as `[limit]`. Only a read-only lambda
with no captures converts to `callback`. Neither `mutable` nor `once`
is allowed. The effect bound rules out allocation in `convert`'s
indirect call. The `unsafe` block is still required.

Fixed signatures support scalar arguments, pointers and supported complete
C-layout aggregates. Still uses Clang adapters for signatures that need
native coercions. A callback can retain a context pointer, so Still rejects
passing a pointer backed by a local stack slot through a callback. For
asynchronous registration, keep context storage alive until the native
API has stopped invoking the callback.

A parameter such as `@effects(sync) callback<void, i32> on_item`
accepts a callback whose effects are a subset of `sync`. The bound
travels with the callback type. It doesn't change its native calling
convention or authorize retaining a pointer. See [bounded callbacks](../generics/functions.md#a-callback-chosen-at-runtime)
for forwarding and branch selection.

## Link C++ through a C ABI

Expose an `extern "C"` entry point in a small C++ wrapper, then declare
that entry point in Whisky. Keep class layout, exceptions and ownership
inside the native wrapper. Use `--link-c++` when linking an object that
needs the C++ driver and standard library.

The C layout and callback fixtures contain examples with both sides of
the boundary. [C layout](../../scripts/test_c_struct_layout.py) ·
[Callbacks](../../scripts/test_c_callbacks.py) ·
[Review native boundaries](../verification/review.md#review-effects-and-foreign-code)

## If the verifier relies on a native result

```wky
trusted module clib {
    @no_abort
    extern fn i32 abs_c(i32 x)
        requires x != -2147483648
        ensures return == (x < 0 ? -x : x);
}
```

A trusted declaration is an assumption. You still need the native
definition at link time. The excluded integer has no positive `i32`
counterpart. Check both the declaration and implementation before
allowing a verified caller to use that equation. Review
[release policy](../verification/release.md) for trusted dependencies.
