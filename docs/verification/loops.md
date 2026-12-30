# How does Still know a loop will finish?

[Whisky manual](../README.md) / [Writing safe programs](../README.md#writing-safe-programs)

What stops the last addition from overflowing when `n` is 255?
The facts reported by `wky verify --explain-facts count.wky`
explain why the answer holds for every byte.

```wky
@total
pub fn u8 count(u8 n)
    ensures result == n
{
    u8 i = 0;
    while (i < n) { i += 1; }
    return i;
}
```

At the top of the loop, `i <= n`. Initially that's true because `i` is
zero. If we enter the loop we know something stronger, `i < n`. So we
can add one without overflowing, even when `n` is 255, and recover
`i <= n`. The distance `n - i` gets smaller every time.

When we leave through the guard, `i >= n`. Combine that with the
invariant and we're done. What if we leave another way?

<!-- reject: postcondition -->
```wky
@total
pub fn u8 count(u8 n)
    ensures result == n
{
    u8 i = 0;
    while (i < n) {
        if (i == 1) { break; }
        i += 1;
    }
    return i;
}
```

For `n = 2` we return one. The loop still terminates. The invariant is
still true. We've lost the right to assume the guard was false at exit.

## Helping inference

For a supported counted `while`, Still can propose bounds on the index
and a decreasing measure from the loop guard and update. It can also
propose `0 <= lo && lo <= hi && hi <= limit` and `hi - lo` for a
binary-search interval. The contract checker can retry an array fill or
copy with a quantified invariant over the prefix already written. For
a supported binary search on a slice, it can also propose that the
elements before `lo` and from `hi` onward already fall on the correct
sides of the key. State that the input is sorted in a precondition and
specify the partition you want at the returned index.

For example, the checker can use the pairwise precondition
`forall(i in 0..items.len) forall(j in i..items.len) items[i] <= items[j]`
to relate an element at the midpoint to an element anywhere in the
discarded half of the slice.

`--explain-facts` shows the proposed expressions. Verification checks
them at entry and on every back edge. An early `break` reaches the exit
with its own path condition, so an inferred bound alone cannot establish
that the loop reached its limit. Vir checks scalar candidates using its
own obligations and certificate path.

Use `@invariant(i <= n)` and `@decreases(n - i)` before a loop when
you need to state these explicitly. Recursive calls can use a tuple
such as `@decreases(m, n)`. A call may reset `n` if it decreases `m`.
When `m` is unchanged it must decrease `n`. A `@partial` declaration
allows divergence under applicable policy. Safety and promised results
on return still matter.

## Writing every byte of a slice

```wky
@no_abort
pub fn void clear(mut []u8 buf) {
    for (i in 0..buf.len) {
        buf[i] = 0;
    }
}
```

A write changes an element of `buf`. It leaves `buf.len` alone.
Still uses that distinction to keep the upper bound throughout this
loop, including when the input is empty. The same proof works with
`for (i in 0..buf.len step 1)`. The explicit step here is the literal
`1`. A runtime step introduces other obligations, including ruling
out zero.

Still can recognize counted loops over a slice, array or stride,
including supported comparisons between an unsigned index and a
length. Keeping the length doesn't imply keeping old facts about the
elements. For a claim about every byte after the loop, see
[prefix invariants](#helping-inference). For a loop that writes
sixteen pixels at a time, see [grayscale conversion](../performance/vectors.md#processing-whole-blocks).

## Writing from the other end

The previous function was safe to run. How do we tell a caller
that every element is now zero? Here's a version that starts with
the last byte.

```wky
pub fn void clear(mut []u8 buf)
    ensures forall(i in 0..buf.len) buf[i] == 0
{
    u64 n = buf.len;
    for (u64 i = 0; i < n; i += 1) {
        buf[n - 1 - i] = 0;
    }
}
```

The first `i` writes clear the **suffix** starting at `n - i`.
The guard gives `i < n` whenever we evaluate `n - 1 - i`.
For an empty slice we never subtract. On exit the suffix starts
at zero, which gives the quantified postcondition.

Still recognizes several such patterns, including signed indices,
simple linear expressions in the index, and copying in reverse.
The same promise can be proved with `buf.fill(0);`. A caller can
then use the postcondition at a particular in-bounds index without
seeing the loop. For a partial fill or a copy, say which positions
must keep their old values. An equal-length copy `dst[..] = src;`
also needs the fact `dst.len == src.len`.

## Naming a fact

```wky
spec fn math_int twice(u32 x) = x + x;

proof fn void small(u32 x)
    requires x < 100
    ensures x < 101
{
}

@no_abort
pub fn u32 double_small(u32 x)
    requires x < 100
    ensures result == twice(x)
{
    ghost small(x);
    return x + x;
}
```

The empty lemma body still has to meet its postcondition. A `ghost` call
checks the lemma's precondition and makes its conclusion available to
the proof. Here it's redundant. Delete it and the result is still easy
to prove. Larger developments can share lemmas through `@proof_only`
modules and `@lemma_version("1.0.0")`. Runtime code can't call erased
proof functions to obtain a value.

## Summing a bounded slice

How much can a single sample add to a running sum? In the output
of `wky verify --explain-facts samples.wky`, the bound depends on
both the sample type and the number of additions.

```wky
pub fn u64 sum_squares([]u16 xs) {
    if (xs.len > 1000000) { return 0; }
    u64 sum = 0;
    for (x in xs) {
        u64 y = (u64)x;
        sum += y * y;
    }
    return sum;
}
```

One square is at most 65,535². The guard gives Still a bound on
the number of additions. Together those bounds let it prove the
accumulator fits, without a handwritten invariant. Remove the guard
or change `u16` to `u32` and check again. The same argument appears
as an explicit invariant in [a pipeline](../sequences/pipelines.md).

For a proof about all finite values of an enum or all nonnegative
integers, see [proofs by induction](induction.md).

## Sequences and quantifiers

```wky
spec fn seq<i32> append_one(seq<i32> s, i32 x) = s ++ [x];

@no_abort
pub fn u64 unchanged(u64 x)
    ensures append_one([], 7).len == 1
    ensures append_one([], 7)[0] == 7
    ensures result == x
{
    return x;
}
```

`seq<T>` models a sequence in a specification. Use `s[..i]` for a prefix.
A recursive spec can give a measure such as `decreases s.len` and a
bounded unfolding allowance with `@fuel(4)`. A bounded quantifier
`forall(i in 0..a.len) a[i] == 0` states a property of all elements.
For a signed subscript `j`, prove both `0 <= j` and `j < a.len`.

To look for a counterexample to a universal claim, negate it.
`!(forall(i in 0..a.len) a[i] == 0)` says that some element differs
from zero. On an empty range the universal claim is true and the
existential claim is false. Still also handles negated `exists`.

See the [predicate and lemma examples](../../scripts/test_phase2_foundations.py),
[range obligations](../../scripts/test_quantifiers_and_diag.py) and
[refinement and loop examples](../../scripts/test_phase3_dx.py).
