# A first contract

[Whisky manual](../README.md) / [Writing safe programs](../README.md#writing-safe-programs)

We want to add one to a counter. Could this function ever abort?
`wky check` asks that question about every ordinary function.
Writing `@no_abort` makes it an explicit promise in the source,
even when a caller chooses [`--contracts`](modes.md).

<!-- reject: overflow -->
```wky
@no_abort
pub fn i32 inc(i32 x) {
    return x + 1;
}
```

Save that in `increment.wky`. With Z3 on your path, try

```sh
wky check increment.wky
```

We've asked for a function that can never abort, and Still can find an
input that makes it abort. There's no `i32` after `2147483647`. Remove
`@no_abort` and `wky check` still finds the overflow. With the
annotation removed, `wky check --contracts increment.wky` accepts
the function. The checked addition could then trap at runtime.

We could return an error at the limit. We could stay at the limit.
We could decide that callers of this particular helper will always
have room for one more. Which choice is right depends on what we're
counting. Let's try the last one and see what it costs the caller.

## Check a function contract

```wky
@boundary
pub fn i32 inc(i32 x)
    requires x < 2147483647
    ensures result == x + 1
{
    return x + 1;
}

@no_abort
pub fn i32 increment_or_keep(i32 x) {
    if (x == 2147483647) { return x; }
    return inc(x);
}
```

Read `requires` as an obligation on the caller. Inside `inc` we get to
assume it. Read `ensures` in the opposite direction. At each return we
have to establish the equation. At a call we get to use it.

`@boundary` marks an interface we want to protect. Among other things,
it asks for trap freedom and, by default, termination. It also brings
in effect, allocation and rollback rules. Start with a narrower promise
like `@no_abort` if that's all you want to check. [Which safety rule do I need?](rules.md)

## Take out the guard

Delete the `if` in `increment_or_keep` and check again. Now the failure
is at the call. Here's the important part of the diagnostic.

```text
replayed counterexample: increment_or_keep(2147483647) overflows
```

We haven't changed `inc` at all. The guard was the reason its
precondition held. Adding the same precondition to `increment_or_keep`
would also make the proof go through. It would leave us without any
function a caller could use for an arbitrary `i32`.

Put the guard back and **keep this file**. We'll change the contract in
[what happens to existing callers?](compatibility.md).

## How much have we proved?

Change the body of `increment_or_keep` to `return 0;`. It still can't
abort. If the result matters to us, we should say so.

```wky
@no_abort
pub fn i32 increment_or_keep(i32 x)
    ensures result == (x == 2147483647 ? x : x + 1)
{
    if (x == 2147483647) { return x; }
    return x + 1;
}
```

Now the constant implementation fails. That's a useful way to review
a contract. Think of one wrong implementation you really want to rule
out, then try it.

## Casts in contracts

A network sequence number arrives in two 32-bit words. Its value is
the high word multiplied by 2³² plus the low word. We'd like to
implement the final addition with a bitwise OR. Do the two agree?

```wky
@no_abort
pub fn u64 pack(u32 high, u32 low)
    ensures result == ((u64)high << 32) + (u64)low
{
    return ((u64)high << 32) | (u64)low;
}
```

They do. The shift leaves the bottom 32 bits clear, so adding `low`
cannot carry into the top half. Both the specification and the body
widen `high` **before** shifting. A shift by 32 on the original `u32`
would be out of range.

The contract parser recognizes signed and unsigned integers of
8, 16, 32, 64 and 128 bits, `isize` and `usize` (both modeled as 64 bits),
`bool` and `math_int`. The bit-vector model extends a signed operand
with its sign bit and an unsigned operand with zeros. Narrowing selects
the low bits. In executable code a [checked conversion](../language/numbers.md#overflow-and-conversion)
can still trap, so establish the range before narrowing. A cast to
`bool` tests for a nonzero value. In the other direction, false and
true correspond to zero and one.

## A difference that can be negative

Two samples fit in unsigned bytes. Their difference can range from
−255 to 255. In the contract we can state the subtraction using
mathematical integers and let the implementation choose a width.

```wky
@no_abort
pub fn i16 difference(u8 end, u8 start)
    ensures (math_int)result == (math_int)end - (math_int)start
{
    return (i16)end - (i16)start;
}
```

If `end` is 2 and `start` is 5, the contract says the result is −3.
Cast each operand *before* subtracting. In the body, `i16` gives
the subtraction enough room. In the contract, `math_int` lets us
compare the signed result with the difference of two unsigned inputs.
The [solver query](../tools/diagnostics.md#integer-casts-in-a-solver-query)
keeps track of the signedness of each conversion.

[Contracts on lambdas](../language/lambdas.md#a-contract-on-a-lambda) · [Mutable arguments and errors](state.md) · [Loops and lemmas](loops.md) · [Proof modes](modes.md)
