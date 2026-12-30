# Keeping different functions in one vector

[Whisky manual](../README.md) / [The language](../README.md#the-language)

A customer sets a maximum price. Our exchange also requires every
price to be positive. We'd like to keep both tests in a list and run
them on each order.

The tests take the same argument and return the same result. Only
one needs to remember a limit. What type should the elements have?

Try `wky run --contracts rules.wky`. The vector can trap when it
needs more memory. We'll [look at the allocations](#which-part-allocates)
after we've seen how to store the tests.

<!-- run: false true -->
```wky
fn box_lambda<bool(i32)> at_most(i32 limit) {
    return [limit](i32 price) { return price <= limit; };
}

pub fn i32 main() {
    vec<box_lambda<bool(i32)>> rules = vec_new();
    vec_push(rules, at_most(100));
    vec_push(rules, [](i32 price) { return price > 0; });
    println("{rules[0](105)} {rules[1](105)}");
    return 0;
}
```

The first rule rejects 105. The second accepts it. Each
[lambda](../language/lambdas.md) has its own type, but we can put
both in a `box_lambda<bool(i32)>`. The box hides the concrete type
and keeps enough information to call the function and clean up its
captures. This is called **type erasure**.

A box can also hold a named function. Use the same type for a
local variable, a field or a return value. The conversion happens
where Whisky expects a box. With `auto` and a lambda literal, you
keep the concrete type instead.

## Can the function outlive its creator?

`at_most` copies `limit`, so it's fine to call the function long after
`at_most` returns. Consider a version that borrows a local instead.

<!-- reject: returned view borrows from local -->
```wky
fn box_lambda<bool(i32)> default_rule() {
    i32 limit = 100;
    return [&limit](i32 price) { return price <= limit; };
}
```

The box would contain a reference to a variable that disappears on
return. A [borrow](../ownership/views.md) inside a box still has to
end before the variable goes away. Use `[limit]` here. For an owned, move-only value, `[take value]`
can transfer ownership into the function.

## Who owns the captures?

A box is move-only, even for an empty capture list. Use `move(rule)`
to transfer an existing box to another local. Replacing a box drops
its previous contents. Dropping it releases any captures it still owns.

The [call modes](functions.md#how-often-can-we-call-it) apply to
boxes too. A counter needs `mut`, since each call changes its state.

<!-- run: 1 2 -->
```wky
pub fn i32 main() {
    box_lambda<i32()> mut next = [n = 0]() mutable {
        n += 1;
        return n;
    };
    i32 a = next();
    i32 b = next();
    println("{a} {b}");
    return 0;
}
```

For a job that gives up its resources when it runs, use
`box_lambda<void()> once`. Calling it consumes the box. If the job
is cancelled before it runs, dropping the uncalled box still cleans
up its resources.

## Which part allocates?

We can build a price rule during setup and forbid allocation when
an order arrives.

<!-- run: false -->
```wky
@noalloc
pub fn bool accepts(@effects(none) box_lambda<bool(i32)> rule, i32 price) {
    return rule(price);
}

pub fn i32 main() {
    i32 limit = 100;
    @effects(none) box_lambda<bool(i32)> rule =
        [limit](i32 price) { return price <= limit; };
    println("{accepts(rule, 105)}");
    return 0;
}
```

* **Creating the box** allocates storage for `limit`. Move that
  construction into `accepts` and `@noalloc` fails. A named function
  or a lambda with no captures needs no heap storage for its environment.
* **Calling the box** uses the effect bound on its type. Remove
  `@effects(none)` from the parameter and `accepts` can receive an
  allocating function. Still then rejects the call under `@noalloc`.

An effect bound can't prove that the function returns a particular
answer, terminates or avoids a trap. Still rejects indirect box calls
under `@no_abort` and `@total`. A capturing box also introduces an
allocation that can fail. If the caller needs a proof, keep the target
visible with a [generic lambda bound](functions.md#passing-a-lambda).

[Effects and purity](../language/effects.md) ·
[Measuring dispatch](../performance/measurement.md#which-function-runs-next) ·
[Native callbacks](../interop/c.md#callbacks)
