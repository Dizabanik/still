# How does Still know a helper is safe?

[Whisky manual](../README.md) / [Writing safe programs](../README.md#writing-safe-programs)

An order has seven lots left. Filling five leaves two. A request
for eight should leave the order alone. We check the quantity in
`fill` and do the subtraction in a private helper.

How much can Still infer about `debit` from just one subtraction?

<!-- run: true 2 -->
```wky
fn void debit(mut u64 remaining, u64 qty) {
    remaining -= qty;
}

pub fn bool fill(mut u64 remaining, u64 qty) {
    if (qty > remaining) { return false; }
    debit(mut remaining, qty);
    return true;
}

pub fn i32 main() {
    u64 left = 7;
    bool filled = fill(mut left, 5);
    println("{filled} {left}");
    return 0;
}
```

On its own, `debit` looks dangerous. Both arguments are unsigned,
so subtracting eight from seven would trap. Where does the proof
come from?

## Read the inferred contract

The report from `wky verify fill.wky` includes these lines for `debit`.

```text
contract: debit                    status=proved callers=1/1 guards=elided
  domain       (qty) <= (remaining) (verified)
  may write    mut remaining
  returns      remaining == ((old(remaining))) - (qty)
```

Still first works out what the subtraction needs. It checks the
helper under that condition, then checks the condition at the call.
By the time `fill` calls `debit` the branch for `qty > remaining`
has already returned. That leaves exactly the inputs the helper needs.

`callers=1/1` counts the call sites discharged. The check for
underflow can go. The branch that refuses an order is part of the
program's behavior and stays. Running `wky run fill.wky` prints `true 2`.

## Why does the second call fail?

Put a second `debit(mut remaining, qty);` immediately after the first.
Neither argument has changed its name. Why does `wky verify fill.wky`
now reject the call?

| Point in `fill` | Lots left | What we need |
| --- | ---: | --- |
| First call | 7 | `5 <= 7` |
| Second call | 2 | `5 <= 2` |

The `may write` line tells us why we can't reuse the earlier comparison.
The `returns` line tells us how much is left. In the general case the
second call needs `qty <= old(remaining) - qty`. Look for the call
chain and the failing line in the diagnostic. A caller that fails
verification can leave several call sites unconfirmed.

Sometimes Still knows a helper can write to a location without knowing
the new value. For example, a helper taking a writable slice can change
an index stored in the caller's array. Check the index **after** the
call. The same applies to a [mutable capture](../language/lambdas.md#whose-counter-changes).

## What should I still write?

Restore the single call. Now change the helper to `remaining = 0;`.
There's no underflow left to prove. The matching engine is still wrong.
Put the intended behavior on the public function.

```wky
fn void debit(mut u64 remaining, u64 qty) {
    remaining -= qty;
}

pub fn bool fill(mut u64 remaining, u64 qty)
    ensures result == (qty <= old(remaining))
    ensures remaining == (result ? old(remaining) - qty : old(remaining))
{
    if (qty > remaining) { return false; }
    debit(mut remaining, qty);
    return true;
}
```

These clauses say when an order succeeds and what happens to the
balance on either outcome. Try the incorrect helper again. This time
Still rejects the implementation of `fill`.

## Where inference stops

Still looks for conditions on eligible private helpers, including
chains of direct calls. It can infer simple scalar requirements,
return values and changes to mutable slots. A candidate must hold for
some inputs and the body must verify under it. A helper with no
callers doesn't get a proof by default just because nobody uses it.

Public functions, C entry points, address-taken functions, recursive
groups, unsafe code, `@boundary` functions and helpers with an
explicit `requires` stay outside this inference. Publishing `debit`
would let another module call it with any pair of quantities. Write
`requires qty <= remaining` on the public helper or handle a request
that's too large.

A retained guard can still trap. To inspect just the inferred conditions
and their call sites, use `wky check --explain-contracts fill.wky`.
Add `--diag-json` for the `explain_contracts` record. For a build
comparison see [reinstating checks](modes.md#follow-facts-into-code-generation).

[Mutable state](state.md) · [Reading the inventory](review.md#read-the-inventory) ·
[An executable specification](../language/math.md)
