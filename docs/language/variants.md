# When a value has several shapes

[Whisky manual](../README.md) / [The language](../README.md#the-language)

A sensor can go missing. Returning zero for a missing reading loses
information if the sensor can actually read zero. Where in this
program do we first lose that distinction?

<!-- run: 42 -->
```wky
enum Reading {
    Value(i32),
    OutOfRange(i32, i32),
    Missing,
}

fn i32 value_or_zero(Reading reading) {
    return match reading {
        Value(number) => number,
        OutOfRange(low, high) => 0,
        Missing => 0,
    };
}

pub fn i32 main() {
    auto reading = Reading.Value(42);
    println("{value_or_zero(reading)}");
    return 0;
}
```

It's `value_or_zero` that makes the choice. A caller that wants to
retry instead can match on `Missing` and still tell it apart from
`Value(0)`. Try adding `Calibrating` to `Reading`. Without a catch-all
arm, the compiler points out the places where you need to decide
what to do with it.

Construct a variant with its type name. A match arm can use the qualified
`Reading.Value` or the unqualified `Value` when the selector determines
the type. Bind as many fields as the active variant declares. Use one arm
per variant or add `else`. Different enum types have distinct identities
even when they share variant names.

For error enums, mark a single-field variant with [`@from`](propagation.md)
to have `try` construct it on failure. Adding a variant can break
exhaustive matches in client code. An [anchor comparison](../verification/compatibility.md#public-enums)
can catch this without compiling the clients.

## Generic enums

A single declaration can describe a choice between two types.
Give the type arguments when constructing the value. In a pattern,
the selector already tells us the arguments, so we can use the base
enum name.

<!-- run: 42 -->
```wky
enum Either<A, B> { Left(A), Right(B) }

pub fn i32 main() {
    Either<i64, bool> e = Either<i64, bool>.Left(42);
    i64 n = match e {
        Either.Left(x) => x,
        Either.Right(flag) => 0,
    };
    println("{n}");
    return 0;
}
```

Here `x` is an `i64` and `flag` is a `bool`. Spelling out the full
`Either<i64, bool>.Left(x)` also works. A variant of a different enum
with the same name would be rejected.

An enum can also refer to itself. For a list, each nonempty node
owns storage for the rest. The type of the tail is `owner<List<T>>`,
so the node itself has a fixed size.

The example below prints the head of the list. Running it with
`wky run --contracts list.wky` allows the allocation in `own`.

<!-- run: 10 -->
```wky
enum List<T> { Nil, Cons(T, owner<List<T>>) }

pub fn i32 main() {
    owner<List<i64>> tail = own(1);
    tail[0] = List<i64>.Nil;
    List<i64> a = List<i64>.Cons(10, take tail);
    i64 n = match move(a) {
        List<i64>.Nil => 0,
        List<i64>.Cons(x, rest) => x,
    };
    println("{n}");
    return 0;
}
```

The match consumes the list. The `Cons` arm takes responsibility
for the tail even though it only returns the head. See [structural
induction](../verification/induction.md) for a proof about all
finite lists.

## Owning variants

An enum can carry an owned buffer as comfortably as an integer, but the
whole enum then becomes move-only, even when the active variant is empty. For a variant
declared as `Data(owner<u8>)`, use `Message.Data(move(bytes))` to move the
buffer into it. Use `match move(message)` to transfer the active payload
to the selected arm. Cleanup visits only the active variant and drops any
payload its arm still owns on exit.

Whisky controls the layout of tagged values. For absence and fallible
operations, use the built-in [option and result types](errors.md).
