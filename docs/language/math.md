# A function you can run and use in a contract

[Whisky manual](../README.md) / [The language](../README.md#the-language)

An order has seven lots left and a request arrives for eight. This
time we allow a partial fill. The simulator needs to know how many
lots will trade. The matching engine updates the order in place.
How do we check that they agree?

Write the rule once as a `math fn`. The simulator can call `allowed`.
The contract of `execute` can call it too.

<!-- run: 7 0 -->
```wky
math fn u64 allowed(u64 left, u64 requested) =
    if (requested <= left) { requested } else { left };

pub fn u64 execute(mut u64 left, u64 requested)
    ensures result == allowed(old(left), requested)
    ensures left == old(left) - result
{
    if (requested <= left) {
        left -= requested;
        return requested;
    }
    u64 filled = left;
    left = 0;
    return filled;
}

pub fn i32 main() {
    u64 left = 7;
    u64 filled = execute(mut left, 8);
    println("{filled} {left}");
    return 0;
}
```

Running `wky run orders.wky` prints `7 0`. Seven lots trade and
none remain. What if the matching engine updates the balance but
reports that nothing traded?

With `return 0;` in place of the final `return filled;`,
`wky check orders.wky` rejects the first postcondition. The arithmetic
still fits, but the result disagrees with `allowed`. Keeping the
original return and removing `left = 0;` breaks the second promise.

The contract reads `old(left)` because we want the quantity available
**before** the trade. A bare `left` in the postcondition names the
quantity remaining [on exit](../verification/state.md).

## Which function should I write?

| Declaration | What it gives the caller |
| --- | --- |
| `fn` | Executable code, checked against its contracts. It can change state and have effects. |
| `pure fn` | An executable function with [restricted effects](effects.md). It can allocate private storage. |
| `math fn` | An executable, deterministic computation whose checked definition can be used in supported contracts. |
| `spec fn` | An erased definition for specifications, including [mathematical sequences](../verification/loops.md#sequences-and-quantifiers). |
| `proof fn` | A lemma to prove and use in verification. It produces no runtime value. |

The `= expression;` form supplies the answer directly. In a block the
last expression gives the value. An `if` used as an expression needs
a value on both branches. A `match` can choose a rule by variant.

```wky
enum Policy { Partial, AllOrNothing }

math fn u64 allowed(Policy policy, u64 left, u64 requested) =
    match policy {
        Partial => if (requested <= left) { requested } else { left },
        AllOrNothing => if (requested <= left) { requested } else { 0 },
    };
```

The result uses the same machine integers in a contract and in executable
code. `math fn` doesn't turn a `u64` into an unbounded integer.
Use [`math_int`](../verification/intro.md#a-difference-that-can-be-negative)
in a specification when you need mathematical arithmetic.

## Can a specification divide by zero?

The body below handles a zero divisor. The postcondition still asks
for a quotient when the divisor is zero.

<!-- reject: math fn domain precondition may not hold -->
```wky
math fn u64 divide(u64 x, u64 y) requires y != 0 = x / y;

pub fn u64 quotient_or_zero(u64 x, u64 y)
    ensures result == divide(x, y)
{
    if (y == 0) { return 0; }
    return x / y;
}
```

Replace the clause with
`ensures result == (y == 0 ? 0 : divide(x, y))`.
Now the call occurs only where its precondition holds. A short-circuit
condition such as `y != 0 && divide(x, y) < 10` works for the same
reason. Still checks the domain before using the definition in the proof.

## Updating a value

`Point { ...p, x: p.x + 1 }` starts with the fields of `p` and gives
the new point a different `x`. The old point keeps its coordinates.

<!-- run: 3 7 -->
```wky
struct Point { u32 x; u32 y; }

math fn Point right(Point p)
    requires p.x < 1000
    = Point { ...p, x: p.x + 1 };

pub fn i32 main() {
    Point q = right(Point { x: 2, y: 7 });
    println("{q.x} {q.y}");
    return 0;
}
```

## What can the definition depend on?

Still checks termination, trap freedom on the declared domain and
absence of allocation and effects. Parameters are read-only. Use
scalars, value records and enums, arrays, read-only slices or references,
and supported `option` and `result` values. Their contents must also
be admissible. A vector, an owner, a tensor or a closure can't be
part of this interface.

Other user-defined calls must go to `math fn` definitions. Still
rejects cycles between them, mutable globals, foreign and indirect
calls, `unsafe` and synchronization. A [fused pipeline](../sequences/pipelines.md)
can use inline read-only lambdas. The verifier still has to understand
the operations used in a contract. For example, accepting a floating-point
type does not give the solver real-number arithmetic.

Changing a definition used by a contract can change the proof of its
caller. Still includes those dependencies in its proof cache. Keep a
few known answers for the rule itself, too. Agreement with the simulator
can't tell us whether we chose the right trading policy.

[Inferred contracts](../verification/inference.md) ·
[Proofs by induction](../verification/induction.md)
