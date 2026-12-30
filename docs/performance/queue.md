# When the consumer falls behind

[Whisky manual](../README.md) / [Low-latency systems and HFT](../README.md#low-latency-systems-and-hft)

We can compute [a midpoint](quotes.md) without ever having to wait for
another thread. Does that mean we can deliver every update without
waiting? Try pushing three values into a queue with two slots.

With `wky run --contracts queue.wky` the producer reaches a full
queue before the consumer removes anything. Which value will it
get back when the last push fails?

<!-- run: full 103\noldest 101 -->
```wky
import std.concurrent;

pub fn i32 main() {
    auto made = spsc_ring<u64>.new((u64)2);
    match move(made) {
        none => { return 1; },
        some(q) => {
            for (p in 101..104) {
                match q.try_push((u64)p) {
                    ok(_) => {},
                    err(price) => { println("full {price}"); },
                }
            }
            match q.try_pop() {
                some(first) => { println("oldest {first}"); },
                none => { return 2; },
            }
        },
    }
    return 0;
}
```

That `103` came back in the error. The queue hasn't silently overwritten
`101`. The distinction matters even more if you replace a price with an
owned packet. On failure you get the packet back and have to decide what
to do with it.

## From this test to two threads

Construct the ring before starting the feed. Its constructor rounds the
requested capacity up to a power of two and can fail. The producer
calls `try_push`, the consumer calls `try_pop`. Keep exactly **one of
each**. Put both calls to your worker functions inside [parallel](../concurrency/intro.md)
and let them finish before the ring goes out of scope.
The [two-worker test](../../scripts/test_atomics_and_lockfree.py) checks
the order of a stream of sequence numbers.

## Did we miss the price?

Let's publish one price and give the other worker just one chance
to read it. Can this program print nothing? Can it print twice?

<!-- run: 101 -->
```wky
import std.concurrent;

fn void publish(spsc_ring<u64> q) {
    match q.try_push((u64)101) {
        ok(_) => {},
        err(_) => { println("full"); },
    }
}

fn void read_once(spsc_ring<u64> q) {
    match q.try_pop() {
        some(price) => { println("{price}"); },
        none => {},
    }
}

pub fn i32 main() {
    auto made = spsc_ring<u64>.new((u64)2);
    match move(made) {
        none => { return 1; },
        some(q) => {
            parallel {
                publish(q);
                read_once(q);
            }
            read_once(q);
        },
    }
    return 0;
}
```

Either worker can run first. If `read_once` finds the ring empty,
the parent will find `101` there after the join. If the worker got
the price, it also removed it, so the parent has nothing to print.
In both cases we print exactly once. The parent takes over as the
consumer only **after** the first consumer has finished.

## What to do with a gap

A snapshot consumer might tolerate a newer snapshot replacing a pending
one. A book built from incremental deltas can become meaningless after a
single gap. Record the missing sequence number and arrange to resynchronize
before using that book again. Blindly retrying a failed push until it
succeeds can make a bounded operation part of an unbounded loop.

## Measure the part you care about

Feed recorded bursts through the producer. Count rejected pushes as well
as delivered updates. Record arrival and completion times using the same
monotonic clock, then compute the distribution after the run. Include the
time spent queued when reporting end-to-end delay. A fast median says
little about what happens at the end of a burst.

Use [progress checks](../concurrency/checks.md) to review synchronization,
and [measurements](measurement.md) to check latency on your hardware.
Neither a step bound nor a modeled cache result gives a wall-clock deadline.
