# A quote handler in integer ticks

[Whisky manual](../README.md) / [Low-latency systems and HFT](../README.md#low-latency-systems-and-hft)

A feed sends a bid of 100 ticks and an ask of 103. We want their midpoint
in whole ticks, rounding down. The answer is 101. Let's start with the obvious formula.

```wky
fn u64 midpoint(u64 bid, u64 ask) {
    return (bid + ask) / 2;
}
```

Try two equal prices of `18446744073709551615`. The answer fits in a
`u64`. The sum doesn't. Switching to wrapping addition would give us a
plausible price that's off by half the range.

## Ask Still to find the bad input

Here's another way to do the arithmetic. Save it as `quote.wky` and
run `wky check quote.wky` with Z3 available.

<!-- reject: underflow -->
```wky
@no_abort
pub fn u64 midpoint(u64 bid, u64 ask) {
    return bid + (ask - bid) / 2;
}
```

Still objects to **subtraction**. A crossed
quote such as `103, 100` makes the difference negative. We meant to
use this formula only for ordered prices, but we've promised that it
works for every pair of unsigned integers.

## Separate feed policy from arithmetic

Let's keep crossed quotes out of this particular calculation. We can
still accept them at the feed boundary. The receiver can count, quarantine
or otherwise handle them. Here's a complete program.

<!-- run: 101\ncrossed -->
```wky
@noalloc, no_abort, no_blocking, no_syscall
fn u64 midpoint(u64 bid, u64 ask)
    requires bid <= ask
    ensures result >= bid && result <= ask
{
    return bid + (ask - bid) / 2;
}

fn option<u64> on_quote(u64 bid, u64 ask) {
    if (bid > ask) { return none(); }
    return some(midpoint(bid, ask));
}

pub fn i32 main() {
    match on_quote(100, 103) {
        some(price) => { println("{price}"); },
        none => { return 1; },
    }
    match on_quote(103, 100) {
        some(_) => { return 1; },
        none => { println("crossed"); },
    }
    return 0;
}
```

Save this version as `quote.wky`. Run `wky check quote.wky`, then
`wky run -O0 quote.wky`. At higher optimization levels the object
gate can report that `midpoint` is missing after optimization.
Using `-O0` keeps it available for inspection in this example.

The difference fits because the prices are ordered. Half the difference
is no larger than the difference, so adding it back to the bid can't
overshoot the ask. That's enough to prove the range in `ensures`.

Now replace the entire body of `midpoint` with `return bid;` and check
again. It passes. The bid is in range too. To specify the rounding rule,
add an exact condition, for example
`ensures result == bid + (ask - bid) / 2` in place of the range.
Keep the odd-spread test. An even spread won't distinguish rounding up
from rounding down. See [checking specifications](../verification/compatibility.md).

## What belongs on the hot path?

The four attributes apply to `midpoint`. They let a later change break
the build if it introduces a modeled allocation, a possible abort,
a blocking call or a system call there. The prints in `main` are a test
harness. If you also depend on these properties in a caller, put the
requirements on that caller and verify it too.

For a signed position times an unsigned quantity, decide which signs
are legal before choosing a representation. For the product of two
`u64` values, widening **both operands before multiplying** suffices.

<!-- run: 36893488147419103230 -->
```wky
pub fn i32 main() {
    u64 units = 18446744073709551615;
    u64 ticks = 2;
    u128 amount = (u128)units * (u128)ticks;
    println("{amount}");
    return 0;
}
```

The same width can be stated in a [contract](../verification/intro.md#casts-in-contracts).

```wky
@no_abort
pub fn u128 amount(u64 price, u64 size)
    ensures result == (u128)price * (u128)size
{
    return (u128)price * (u128)size;
}
```

You can still overflow a running sum of such products. State a bound on
the accumulated quantity, or handle overflow at each addition.

[Pass a function to a replay loop](../generics/functions.md) · [Read a quote over UDP](feed.md) · [Hand the result to another thread](queue.md) · [Measure the native build](measurement.md)
