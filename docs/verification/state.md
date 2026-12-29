# What changed when we returned?

[Whisky manual](../README.md) / [Writing safe programs](../README.md#writing-safe-programs)

If `advance` returns `void`, what could we possibly put in its
postcondition?

## State what changes on success or failure

For an in-place increment the result of interest is the value in the
caller's slot. The postcondition below relates the value on exit to the
entry value named by `old(count)`. A bare `ensures` clause uses the
mutable name for its exit value. In the older attribute form,
`@ensures(...)` uses `post(count)` for that value unless
`@contract_v2` enables the newer interpretation.

```wky
@no_abort
pub fn void advance(mut i32 count)
    requires count < 2147483647
    ensures count == old(count) + 1
{
    count += 1;
}
```

`still --migrate-contracts old.wky` prints the attribute form with
`@contract_v2` and the updated expressions.

Use `@ensures_ok` and `@ensures_err` for obligations that apply only to
one outcome. A success fact from a fallible call is available only on a
path where the success is established. Use `@strong_fault_rollback` if
the caller depends on modeled mutable state being restored on error.
An `errdefer` can undo a tentative write.

```wky
struct Counter { u32 value; }

@strong_fault_rollback
pub fn i32 update(mut Counter counter, bool commit) {
    u32 saved = counter.value;
    errdefer { counter.value = saved; }
    counter.value = 42;
    if (!commit) { return err(1); }
    return 0;
}
```

When `commit` is false, this function returns a nonzero integer fault.
The `errdefer` restores the old field on that exit. Without the restore,
the checker can reach an error return with a different value in the
caller's record.

## Make the two outcomes explicit

If you can validate a change before making it, you often don't need
an undo step at all. Here's a withdrawal from a counter. The integer
status convention is useful when interfacing with an existing library.

```wky
struct Account { u64 balance; }

@no_abort
pub fn i32 withdraw(mut Account a, u64 amount)
    ok => return == 0 && a.balance + amount == old(a.balance)
    err => return == 1 && a.balance == old(a.balance)
{
    if (amount > a.balance) { return err(1); }
    a.balance -= amount;
    return 0;
}
```

The error clause promises the same balance. Try charging a fee on
the error path and watch that clause fail. Think separately about
external effects. Printing a receipt, writing a file and sending a
message aren't undone by restoring a field.

## Put a rule on the record

```wky
@inv(len <= 4)
struct Window { u64 len; }

@no_abort
pub fn void clear(mut Window w) {
    w.len = 0;
}
```

Replace the zero with five. A postcondition on `clear` would affect
only `clear`. The invariant also matters when constructing a `Window`
and passing it across a checked call. A temporary violation inside an
update must be repaired before the value is observed at a checked
boundary. For one scalar use a [refinement](../language/numbers.md#refinement-types).

For slices, a direct element write can be tracked precisely in supported
proofs. A bulk write or a mutable subslice can force the verifier to
forget old element facts. [What the verifier remembers](../sequences/reference.md)
explains why an equivalent rewrite can change the proof.
