# Generics

The two entries in a pair may have different types. An operation that
swaps the entries needs to swap their types too. In this example, a
`Pair<i32, i64>` becomes a `Pair<i64, i32>`.

```wky
struct Pair<A, B> {
    A first;
    B second;
}

impl<A, B> Pair<A, B> {
    fn Pair<B, A> swap(self) {
        return Pair<B, A> { first: self.second, second: self.first };
    }
}

pub fn i32 main() {
    Pair<i32, i64> pair = { first: 7, second: 99 };
    auto swapped = pair.swap();
    println("{swapped.first} {swapped.second}");
    return 0;
}
```

Angle brackets introduce type parameters in a declaration and specify
type arguments at a use. A type argument can itself be generic or a
tuple. Still specializes each concrete application so the fields have
their concrete layout and the methods can be called directly.

## Generic functions and bounds

A generic function sometimes needs more information than the type name.
To call `value.read()`, it needs a guarantee that such a method exists.
A `where T: Readable` bound states that guarantee. The interface also
has an associated type, `Item`, because each implementation gets to
decide what it reads.

```wky
interface Readable {
    alias Item;
    fn Readable::Item read(self*);
}

struct Meter { i64 count; }

impl Meter : Readable {
    fn i64 read(self*) { return self.count; }
    alias Item = i64;
}

struct Box<T> { T source; }

impl<T> Box<T> : Readable where T: Readable {
    alias Item = T::Item;
    fn T::Item read(self*) { return self.source.read(); }
}

fn<T> T::Item sample(T value) where T: Readable {
    return value.read();
}

pub fn i32 main() {
    Box<Meter> wrapped = { source: Meter { count: 42 } };
    println("{sample(wrapped)}");
    return 0;
}
```

`sample` infers `T = Box<Meter>`. The box implements `Readable` because
its contents implement it, and `T::Item` resolves to `i64`. The
result printed is `42`. Under `--check-mir --emit-mir`, the call has
a concrete specialization and dispatches to the selected method.

Use `where T: First + Second` to require both conformances. Each must
provide the associated types and matching methods, including receiver and
parameter modes, visibility, labels and effect requirements as applicable.

## Conditional methods and specialization

The box example uses a bound on a conforming impl. An inherent impl can
also be conditional. Its methods then exist only for instances that
meet the bound.

Use an inherent `specialize where ...` impl to provide a more specific
implementation under strictly stronger bounds. Keep its signature and
access, visibility and effect rules compatible with the original. Two
equally applicable methods with incomparable bounds produce an ambiguity.
[Conformance and specialization fixtures](../compiler-and-toolchain/struct-readiness.md)
