# One definition, several types

[Whisky manual](../README.md) / [The language](../README.md#the-language)

Swapping the two fields of a pair sounds easy. But what should the
return type be if one field holds an `i32` and the other an `i64`?

<!-- run: 99 7 -->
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

<!-- run: 42 -->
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

An [effect bound on a method](../language/effects.md#effects-on-interface-methods)
limits every implementation. For a parameter that is itself a
function, [`where F: Fn(T) -> R`](functions.md) lets Still specialize
the caller with the named function and infer its effects. To accept
functions with captures too, use [`where F: lambda<R(T)>`](functions.md#passing-a-lambda).

## Conditional methods and specialization

The box example uses a bound on a conforming impl. An inherent impl can
also be conditional. Its methods then exist only for instances that
meet the bound.

Use an inherent `specialize where ...` impl to provide a more specific
implementation under strictly stronger bounds. Keep its signature and
access, visibility and effect rules compatible with the original. Two
equally applicable methods with incomparable bounds produce an ambiguity.
[Conformance and specialization fixtures](../compiler/structs.md)

## Why bother declaring the bound?

`Meter` happens to have a method called `read`. The generic caller
also needs the type of its answer and the way it borrows its receiver.
Take the `alias Item` out of the implementation and the missing piece
becomes apparent. A method that consumes an owner can't stand in for
one that only borrows it.

[When a length is part of the type](values.md) · [Method selection](../language/records.md)
