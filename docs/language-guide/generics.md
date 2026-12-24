# Generics

Generic structs declare type parameters in parentheses. Substitute concrete
types in the same position. Still specializes each concrete application
at compile time.

```wky
struct Pair(A, B) {
    A first;
    B second;
}

impl(A, B) Pair(A, B) {
    fn Pair(B, A) swap(self) {
        return Pair(B, A) { first: self.second, second: self.first };
    }
}

fn i32 main() {
    Pair(i32, i64) pair = { first: 7, second: 99 };
    let swapped = pair.swap();
    println("{swapped.first} {swapped.second}");
    return 0;
}
```

A struct may have up to eight type parameters. Type arguments can themselves
be generic structs or tuples. A method can return another concrete instance,
as `swap` does here.

## Generic functions and bounds

Declare a generic free function with `fn generic(T) ReturnType name(...)`.
A bound such as `where T: Readable` requires an explicit conformance.
Still infers the type argument from the call and specializes the function
for that type.

Save this as `sample.wky`.

```wky
interface Readable {
    alias Item;
    fn Readable::Item read(self*);
}

struct Meter { i64 count; }

impl Meter : Readable {
    alias Item = i64;
    fn i64 read(self*) { return self.count; }
}

struct Box(T) { T source; }

impl Box(T) : Readable where T: Readable {
    alias Item = T::Item;
    fn T::Item read(self*) { return self.source.read(); }
}

fn generic(T) T::Item sample(T value) where T: Readable {
    return value.read();
}

pub fn main() -> i32 {
    Box(Meter) wrapped = { source: Meter { count: 42 } };
    println("{sample(wrapped)}");
    return 0;
}
```

```sh
still sample.wky -o sample
./sample
still --check-mir --emit-mir sample.wky
```

The program prints `42`. In this call `T` is `Box(Meter)`. Its
conditional conformance applies because `Meter : Readable`, and
`T::Item` resolves to `i64`. The emitted MIR calls concrete methods.
They go through the ordinary ownership and lifetime checks.

Use `where T: First + Second` to require multiple conformances. Each
conformance must provide its associated types and matching methods.
Check the receiver, parameter labels and access modes, types, and the
interface's safety and effect requirements.
[Review a generic call](../compiler-and-toolchain/reviewing-safety.md#trace-ownership-across-a-call)

## Conditional methods and specialization

An inherent `impl Box(T) where T: Readable` makes its methods available
only when the bound holds. Use `impl Box(T) : Readable where T: Readable`
to declare a conformance under the same condition.

An inherent `specialize where ...` impl can replace an inherent method
when its bounds strictly extend the original bounds. Keep the signature,
access modes, visibility and effects the same. If two applicable
specializations have incomparable bounds and define the same method,
compilation fails.
[Struct and interface tests](../compiler-and-toolchain/struct-readiness.md)
