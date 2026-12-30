# How long is the result of appending two lists?

[Whisky manual](../README.md) / [Writing safe programs](../README.md#writing-safe-programs)

Appending a list of three items to one of two gives five items.
How can we prove the same law for lists of *any* length? Unfolding
a recursive definition a fixed number of times will always leave
longer lists to consider.

Save this as `append.wky` and run `wky check append.wky`.

```wky
enum List<T> { Nil, Cons(T, owner<List<T>>) }

spec fn<T> i64 list_len(List<T> a) = match a {
    Nil => 0,
    Cons(x, rest) => 1 + list_len(rest)
};

spec fn<T> List<T> list_append(List<T> a, List<T> b) = match a {
    Nil => b,
    Cons(x, rest) => Cons(x, list_append(rest, b))
};

@induction(a)
proof fn<T> void append_length(List<T> a, List<T> b)
    ensures list_len(list_append(a, b)) == list_len(a) + list_len(b)
{}
```

`List<T>` is a [generic enum](../language/variants.md#generic-enums).
The owner holds the tail, so a node has finite size. The two
`spec fn` definitions describe mathematical operations on finite
lists. They don't allocate any nodes in a running program.

## Why an empty proof body works

`@induction(a)` asks Still to prove the `ensures` clause once for
each constructor of `a`.

* **`Nil`.** Appending `b` gives `b`. Its length is `0 + list_len(b)`.
* **`Cons(x, rest)`.** Appending preserves `x` and appends `b` to
  `rest`. We may assume the theorem for `rest`, so the new length is
  `1 + (list_len(rest) + list_len(b))`. The right side of the theorem
  is `(1 + list_len(rest)) + list_len(b)`.

We chose `a` because both definitions inspect that list and recur
on its tail. There's no need to know anything about the elements or
to assume a bound on the length of `b`.

## What mistakes does the check catch?

Replace `list_len(rest)` in the definition by `list_len(a)`. The
recursive call now uses the original argument. Assuming the theorem
there would amount to assuming what we're trying to prove.

The checker expects a `proof fn`, an enum parameter named by
`@induction` and an `ensures` clause. The recursive definitions in
this proof must match their first enum argument, cover every constructor
and recurse on direct recursive fields. The induction hypothesis is
available only for those smaller values. A missing case, unsupported
expression or unresolved solver query leaves the theorem unproved.

The induction checker reasons about lengths as mathematical integers.
A runtime function storing a length in an `i64` still needs its own
overflow proof. Use [`math fn`](../language/math.md) for executable
definitions within the supported fragment.

## Checking the evidence

```sh
wky check --strict append.wky
```

In strict mode cvc5 produces CPC evidence for the constructor cases
and Ethos checks it. Missing [proof tools](modes.md#choose-a-proof-mode)
or a timeout fail the check. The ordinary runtime function inventory
can be empty for this file because its declarations are erased.

[Loops, recursion and lemmas](loops.md) · [Checking certificates](certificates.md)
