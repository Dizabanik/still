# A first contract

[Whisky manual](../README.md) / [Writing safe programs](../README.md#writing-safe-programs)

We want to add one to a counter. Could this function ever abort?
The `@no_abort` annotation asks Still to check.

<!-- reject: overflow -->
```wky
@no_abort
pub fn i32 inc(i32 x) {
    return x + 1;
}
```

Save that in `increment.wky`. With Z3 on your path, try

```sh
still --verify-contracts --check increment.wky
```

We've asked for a function that can never abort, and Still can find an
input that makes it abort. There's no `i32` after `2147483647`. Without
`@no_abort` the ordinary checked addition could trap at run time.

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

[Mutable arguments and errors](state.md) · [Loops and lemmas](loops.md) · [Proof modes](modes.md)
