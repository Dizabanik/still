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
fn void bump(mut i64 n) { n += 1; }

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
for this form. A function pointer chosen at runtime needs a different
representation.

## A callback chosen at runtime

A native API can supply a function pointer. Here we want to accept
only pointers with an empty [effect budget](../language/effects.md).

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

[Generic interfaces](intro.md) · [Interface method effects](../language/effects.md#effects-on-interface-methods) · [C callbacks](../interop/c.md#callbacks)
