# Proofs by induction

[Whisky manual](../README.md) / [Writing safe programs](../README.md#writing-safe-programs)

## How long is the result of appending two lists?

Appending a list of three items to one of two gives five items.
How can we prove the same law for lists of *any* length? Unfolding
a recursive definition a fixed number of times will always leave
longer lists to consider.

The proof checked by `wky check append.wky` has two cases,
regardless of how many elements the lists contain.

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
integer `n`.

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

Without `requires n >= 0`, `wky check bits.wky` rejects the proof.
Induction starting at zero tells us nothing about negative numbers.
For a signed integer or `math_int` the premise must imply
nonnegativity. An unsigned parameter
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

Imagine a scanner with three counters. Finishing a row resets the
number of cells left. Finishing a page resets both rows and cells.
How can the scanner make progress when two counters just went up?

`@induction(pages, rows, cells)` compares the counters from left to
right. The **first difference** decides which triple is smaller.

| Before | After | Why the new triple is smaller |
| --- | --- | --- |
| `(2, 4, 3)` | `(2, 4, 2)` | One cell finished. |
| `(2, 4, 0)` | `(2, 3, 80)` | One row finished. The cell count can reset. |
| `(2, 0, 0)` | `(1, 60, 80)` | One page finished. Both other counts can reset. |

This is **lexicographic induction**. The list can have two, three or
more distinct integer parameters. Each must be nonnegative. For
`math_int` or a signed type, the premises must establish that bound.

For example, consider three queues with lengths `a`, `b` and `c`.
Suppose it costs `n` steps to remove an item from a queue of length
`n`. Here we prove that the total cost of emptying all three queues
is nonnegative.

```wky
spec fn math_int total(math_int n) =
    if (n == 0) { 0 } else { n + total(n - 1) };

@induction(a, b, c)
proof fn void nonnegative_cost(math_int a, math_int b, math_int c)
    requires a >= 0 && b >= 0 && c >= 0
    ensures total(a) + total(b) + total(c) >= 0
{}
```

For a nonempty first queue we can use the claim for `(a - 1, b, c)`.
Unfolding `total(a)` adds `a` to that cost. If the first queue is
empty, we can reduce the second instead, and so on. With three
empty queues the cost is zero.

If the list reads `@induction(a, b, b)`, `wky check sizes.wky`
points out the repeated parameter.

## When does Lean enter the proof?

Suppose a recursive specification contains `f(f(n + 11))`. The next
argument depends on the answer to another recursive call. The usual
check for a smaller argument can't handle this pattern.

By default, `wky check` routes supported cases of nested recursion
to Lean. An ordinary induction proof such as `append_length` uses the
built-in checker. The [Lean fallback example](lean-model.md#when-still-asks-for-a-proof)
shows which files Still looks for and how it names the theorem.

## Checking the evidence

For the original list theorem, the strict check is

```sh
wky check --strict append.wky
```

In strict mode cvc5 produces CPC evidence for the constructor cases
and Ethos checks it. Missing [proof tools](modes.md#choose-a-proof-mode)
or a timeout fail the check. For `append.wky` the runtime inventory
can be empty because its declarations are erased. Look for an error
from the induction check itself when testing a false statement.

[Loops, recursion and lemmas](loops.md) · [Checking certificates](certificates.md)
