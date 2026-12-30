# Passing a function without losing its effects

[Whisky manual](../README.md) / [The language](../README.md#the-language)

A feed replay tool visits every price. One caller prints the prices.
Another allocates a fresh buffer per price. Can we reuse the same loop and still
promise that the printing path won't allocate?

## A function known at compile time

<!-- run: 100\n103 -->
```wky
fn<T, F> void visit([]T items, F consume)
    where F: Fn(T)
{
    for (item in items) { consume(item); }
}

fn void print_tick(u64 ticks) { println("{ticks}"); }

@noalloc
pub fn void replay([]u64 prices) {
    visit(prices, print_tick);
}

pub fn i32 main() {
    [2]u64 prices = {100, 103};
    replay(prices[..]);
    return 0;
}
```

`F: Fn(T)` means we can call `consume` with a `T` and it returns
`void`. At the call to `visit`, Still knows the function is `print_tick`.
It specializes the loop for that function, replaces `consume(item)`
with a direct call and removes the function argument from the runtime
parameter list. The function needs no C calling convention.

That's why the `@noalloc` check can follow this particular call all the
way to the print. Now use exactly the same loop with a different function.

<!-- reject: calls save_tick -->
```wky
fn<T, F> void visit([]T items, F consume)
    where F: Fn(T)
{
    for (item in items) { consume(item); }
}

fn void save_tick(u64 ticks) {
    owner<u64> copy = own(1);
    *copy = ticks;
}

@noalloc
pub fn void replay([]u64 prices) {
    visit(prices, save_tick);
}
```

The error traces the allocation from `replay` through a specialization
of `visit` to `save_tick` and finally `own`. The earlier specialization
can still be used by a caller that forbids allocation. This dependence
of the loop's effects on its function argument is **effect polymorphism**.

## Return types and access modes

<!-- run: 42 -->
```wky
fn i64 widen(i32 n) { return (i64)n; }
fn void bump(mut i64 n) {
    if (n < 9223372036854775807) { n += 1; }
}

fn<T, R, F> R map_one(T value, F f) where F: Fn(T) -> R {
    return f(value);
}

fn<T, F> void edit(mut T value, F f) where F: Fn(mut T) {
    f(mut value);
}

pub fn i32 main() {
    auto n = map_one(41, widen);
    edit(mut n, bump);
    println("{n}");
    return 0;
}
```

Neither argument to `map_one` is declared with type `R`. Still infers
`R = i64` from the return type of `widen` in the `Fn` bound. In `edit` the
bound says that the function may update the caller's slot. The call
must supply `mut` too.

| Bound | What the supplied function does |
| --- | --- |
| `Fn()` | Takes no arguments and returns `void` |
| `Fn(T) -> R` | Takes one value and returns an `R` |
| `Fn(T, T) -> bool` | Compares or tests two values |
| `Fn(mut T)` | Takes writable access to a value |
| `Fn(take T)` | Consumes a value passed with `take` |

For example, `finish` forwards the caller's ownership to `dispose`.
Here `wky check --contracts finish.wky` checks the transfer
even though `own(1)` can trap on allocation failure.

```wky
fn void dispose(take owner<i32> item) {}

fn<T, F> void finish(take T item, F f) where F: Fn(take T) {
    f(take item);
}

pub fn i32 main() {
    owner<i32> item = own(1);
    finish(take item, dispose);
    return 0;
}
```

`dispose` has an empty body because ordinary scope cleanup releases
the owner. Trying to read `item` again in `main` would be a use after
a move.

The parameter modes and types must match. A bound can name up to 16
arguments. Still can pass a statically known function through another
generic helper before specializing the inner call. Use a named function
for this form.

## Passing a lambda

Suppose we want to count the prices that fall within a customer's
limit. Neither the limit nor the count belongs in `visit`. How can we
get both into the body of the loop?

<!-- run: 2 -->
```wky
fn<T, F> void visit([]T items, F consume)
    where F: lambda<void(T)> mut
{
    for (item in items) { consume(item); }
}

@noalloc
fn i64 count_bids([]i32 prices, i32 limit) {
    i64 count = 0;
    visit(prices, [limit, mut count](i32 price) {
        if (price <= limit) { count = sat_add(count, 1); }
    });
    return count;
}

pub fn i32 main() {
    [3]i32 prices = {98, 105, 100};
    println("{count_bids(prices[..], 100)}");
    return 0;
}
```

The [lambda](../language/lambdas.md) carries a copy of `limit` and
borrows `count`. Still specializes `visit` for this lambda. Each
iteration calls its body directly, with access to those two captures.
There's no heap allocation for the captures. If we add an allocation
inside the lambda, the `@noalloc` check on `count_bids` follows the
call through `visit` and finds it.

Read `lambda<void(T)> mut` from the inside out. The function takes
a `T` and returns `void`. The final `mut` lets the function change
its state between calls. It says nothing about changing the item.
Write `lambda<void(mut T)>` for a function that takes a writable item.
The signature can have up to 16 parameters, with `mut`, `take` or
`out` where needed.

As with `Fn`, Still can infer the result from the supplied function.
Here's `map_one` again. Both calls infer `R = i64`. Only the first
needs to pass a captured value.

<!-- run: 42 41 -->
```wky
fn<T, R, F> R map_one(T value, F f) where F: lambda<R(T)> {
    return f(value);
}

fn i64 widen(i32 n) { return (i64)n; }

pub fn i32 main() {
    i32 offset = 1;
    auto adjusted = map_one(41, [offset](i32 n) { return (i64)n + offset; });
    auto plain = map_one(41, widen);
    println("{adjusted} {plain}");
    return 0;
}
```

## How often can we call it?

| Bound on `F` | What the helper can do | What the caller can supply |
| --- | --- | --- |
| `lambda<R(A)>` | Call repeatedly with read access to the closure | A named function or a read-only lambda |
| `lambda<R(A)> mut` | Call repeatedly with exclusive access | Either of the above, or a lambda with `mutable` or a `mut` capture |
| `lambda<R(A)> once` | Consume the function in one call | Any of the above, or a `once` lambda |

A loop might run twice, so `visit` can't take a `once` lambda.
In the other direction, a helper can promise to call a function at
most once even when the caller could have used it repeatedly.

<!-- run: 42 -->
```wky
fn<F> i32 run(take F job) where F: lambda<i32()> once {
    return job();
}

pub fn i32 main() {
    u8 n = 41;
    println("{run([n]() { return (i32)n + 1; })}");
    return 0;
}
```

A second `job()` inside `run` would be a use after a move, even for
this read-only argument. `take F` transfers ownership into `run`.
The `once` bound governs how `run` can use it.

## Limiting the supplied function

Sometimes a library needs a guarantee from *every* caller. Put the
effect limit on the bound itself.

<!-- reject: undeclared effects (stdout) -->
```wky
fn<F> bool test(F rule) where F: @effects(none) lambda<bool(i32)> {
    return rule(105);
}

pub fn bool noisy() {
    return test([](i32 price) {
        println("{price}");
        return price > 0;
    });
}
```

Still infers `stdout` from the print, even though the lambda has
no annotation. Removing the print makes the call legal. A read-only
lambda can still perform I/O. Its call mode only describes access to
the closure.

## Passing a named function

The same bounds apply when the argument is a named function. If
`run` calls `job()` twice, even passing a named function or a lambda
with an empty capture list can't make the second call legal. Passing
the job on to another consuming helper also uses it up.

For `test`, try moving the printing predicate into a named function.
Still follows the named function's calls to infer its effects. Leaving
off its effect annotation can't hide the print.

## A callback chosen at runtime

A native API can supply a function pointer. Here we want to accept
only pointers with an empty [effect budget](../language/effects.md).
Here `wky run --contracts callback.wky` prints `42`. An effect bound alone
doesn't prove that doubling an arbitrary `i32` is safe.

<!-- run: 42 -->
```wky
@c_abi
pub fn i32 twice(i32 x) { return x * 2; }

@effects(none)
fn i32 apply(@effects(none) callback<i32, i32> f, i32 x) {
    unsafe { return f(x); }
}

pub fn i32 main() {
    println("{apply(twice, 21)}");
    return 0;
}
```

The annotation before `callback` bounds the function pointer. The one
above `apply` bounds the whole wrapper. Still checks the supplied
function's effects against the parameter's limit. A function with fewer
effects can be passed where more are allowed. The call remains
[unsafe](../interop/c.md#callbacks).

What if a helper has already accepted an arbitrary callback?

<!-- reject: callback expects @effects(none) -->
```wky
@effects(none)
fn i32 apply(@effects(none) callback<i32, i32> f, i32 x) {
    unsafe { return f(x); }
}

pub fn i32 forward(callback<i32, i32> f) {
    return apply(f, 21);
}
```

The signature of `forward` admits functions that allocate, block or
print. It cannot promise `apply` that none of those will happen. Give
the parameter of `forward` the same bound to preserve the promise.
Passing a bounded pointer to an unbounded parameter is allowed.

For a local pointer initialized from a known function, Still can track
the target even when the local declaration omits a bound. If a branch
chooses between two targets, **both** must fit the receiving parameter.
An unknown incoming pointer is treated as `all` for this compatibility
check.

[Storing functions with `box_lambda`](boxes.md) · [Generic interfaces](intro.md) · [Interface method effects](../language/effects.md#effects-on-interface-methods) · [C callbacks](../interop/c.md#callbacks)
