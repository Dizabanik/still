# Proofs by induction

[Whisky manual](../README.md) / [Writing safe programs](../README.md#writing-safe-programs)

## How long is the result of appending two lists?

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

For structural induction, name the enum parameter in `@induction`.
It can appear anywhere in the parameter list. A recursive definition
must match the corresponding enum argument, cover every constructor
and recur on direct recursive fields. A missing case, unsupported
expression or unresolved solver query leaves the theorem unproved.

The induction checker reasons about lengths as mathematical integers.
A runtime function storing a length in an `i64` still needs its own
overflow proof. Use [`math fn`](../language/math.md) for executable
definitions within the supported fragment.

## How many times can we halve a number?

Each division by two discards one binary digit. Let's prove that we
can reach zero in at most `n` divisions, starting with a nonnegative
integer `n`. Save this as `bits.wky` and run `wky check bits.wky`.

```wky
spec fn math_int bits(math_int n) =
    if (n == 0) { 0 } else { 1 + bits(n / 2) };

@induction(n)
proof fn void fits(math_int n)
    requires n >= 0
    ensures bits(n) <= n
{}
```

For zero we need no divisions. Otherwise `n / 2` is smaller than `n`.
Using the claim for that smaller value gives a bound of `1 + n / 2`,
which is at most `n`. Still recognizes this form of recursion.

Try dropping `requires n >= 0`. Induction starting at zero wouldn't
tell us anything about negative numbers. For a signed integer or
`math_int` the premise must imply nonnegativity. An unsigned parameter
already has that property.

## When one predecessor isn't enough

How many ways can we climb `n` steps if we take one or two at a time?
There is one way to finish when we're already at the top. With one
step left there's also one way. With two or more, we can choose.

```wky
spec fn math_int ways(math_int n) =
    if (n <= 1) { 1 } else { ways(n - 1) + ways(n - 2) };

@induction(strong n)
proof fn void can_finish(math_int n)
    requires n >= 0
    ensures ways(n) >= 1
{}
```

`@induction(strong n)` makes the claim available for smaller
nonnegative arguments satisfying its premises. Here we can use it
for **both** `n - 1` and `n - 2`. Try changing the second call to
`ways(n - 3)`. At `n = 2` that argument falls outside the domain.

## What if two functions call one another?

The checker can also follow mutually recursive specifications.
For example, `is_even(n)` can call `is_odd(n - 1)` and vice versa,
with opposite answers at zero. Proving `is_even(n) != is_odd(n)`
together gives exactly the relation needed at the preceding step.

## What if one argument can grow?

For two nonnegative integer parameters, `@induction(a, b)` orders
pairs lexicographically. A smaller `a` allows a fresh `b`. With `a`
unchanged, `b` must decrease. For instance, `(2, 99)` is smaller
than `(3, 0)`. The pair `(3, 4)` is smaller than `(3, 5)`.
Name two distinct parameters in the attribute.
See the [induction fixtures](../../scripts/test_contract_soundness.py)
for mutually recursive predicates and a two-argument proof.

## Checking the evidence

```sh
wky check --strict append.wky
```

In strict mode cvc5 produces CPC evidence for the constructor cases
and Ethos checks it. Missing [proof tools](modes.md#choose-a-proof-mode)
or a timeout fail the check. For `append.wky` the runtime inventory
can be empty because its declarations are erased. Look for an error
from the induction check itself when testing a false statement.

[Loops, recursion and lemmas](loops.md) · [Checking certificates](certificates.md)
