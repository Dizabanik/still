# Where should this error go?

[Whisky manual](../README.md) / [The language](../README.md#the-language)

Suppose a feed handler has two jobs. It has to read a price from a
packet and check whether that price is legal. An empty packet is a
framing error. A price of zero is a perfectly good byte, but our feed
doesn't accept it as a price.

We'd like each helper to know about just its own errors. What should
the function that calls both of them return?

## One error type for the caller

<!-- run: zero -->
```wky
enum FrameError { Empty }
enum PriceError { Zero }
enum FeedError {
    @from Frame(FrameError),
    @from Price(PriceError),
}

fn result<u8, FrameError> first([]u8 bytes) {
    if (bytes.len == 0) { return err(FrameError.Empty); }
    return ok(bytes[0]);
}

fn result<u8, PriceError> price(u8 ticks) {
    if (ticks == 0) { return err(PriceError.Zero); }
    return ok(ticks);
}

fn result<u8, FeedError> decode([]u8 bytes) {
    auto ticks = try(first(bytes));
    auto value = try(price(ticks));
    return ok(value);
}

pub fn i32 main() {
    [1]u8 packet = {0};
    match decode(packet) {
        ok(n) => { println("{n}"); },
        err(e) => {
            match e {
                Frame(_) => { println("missing"); },
                Price(_) => { println("zero"); },
            }
        },
    }
    return 0;
}
```

`decode` has two ways to fail. The first `try` can return a
`FeedError.Frame`, the second a `FeedError.Price`. The two `@from`
declarations tell Still how to wrap each error. The caller can still
inspect the original payload.

The example prints `zero`. Pass `packet[0..0]` to `decode` and it prints
`missing`. The call to `price` never happens on that path.

The rules for `try(expr)` are deliberately local.

* Still evaluates `expr` once. On success the expression yields the
  payload. On failure it returns from the enclosing function.
* When the two error types agree, the error passes through unchanged.
  Otherwise the destination error enum needs one `@from` variant whose
  single field has the source type. Aliases for the same type still count
  as one type. Two such variants are ambiguous and rejected.
* There is no search through intermediate enums. Given conversions from
  `A` to `B` and from `B` to `C`, a function returning `result<T, C>`
  still needs a direct conversion from `A` or explicit handling.
* `try` takes parentheses. For `option`, failure propagates as `none()`
  to a function returning an option. [A fixed prefix](../sequences/intro.md#borrowing-a-fixed-prefix)
  is one example.

## When the call site matters

A quote has a bid and an ask. We use the same price checker for both,
but the caller needs to know **which side** failed. No rule based
solely on `BadPrice` can decide that.

<!-- run: bad ask -->
```wky
enum BadPrice { Zero }
enum QuoteError { Bid(BadPrice), Ask(BadPrice) }

fn result<u8, BadPrice> price(u8 ticks) {
    if (ticks == 0) { return err(BadPrice.Zero); }
    return ok(ticks);
}

fn result<u8, QuoteError> spread(u8 bid, u8 ask) {
    auto low = price(bid) else (e) { return err(QuoteError.Bid(e)); };
    auto high = price(ask) else (e) { return err(QuoteError.Ask(e)); };
    return ok(high -| low);
}

pub fn i32 main() {
    match spread(20, 0) {
        ok(n) => { println("{n}"); },
        err(e) => {
            match e {
                Bid(_) => { println("bad bid"); },
                Ask(_) => { println("bad ask"); },
            }
        },
    }
    return 0;
}
```

Putting `@from` on both variants would make the conversion ambiguous.

<!-- reject: duplicate @from -->
```wky
enum BadPrice { Zero }
enum QuoteError { @from Bid(BadPrice), @from Ask(BadPrice) }
```

Instead, `else (e)` gives the error a local name. Each call chooses its
own variant. For this example the spread saturates at zero if the
prices cross. [A quote handler](../performance/quotes.md) shows a
different policy for crossed prices.

On success the binding gets the value inside `ok`. On failure the
block must leave the current path. A `return` does that. Inside a
loop, `break` and `continue` work too. Omit the binding when the error
itself is irrelevant.

## Skipping a missing reading

An `option` has no error payload to name. Use `else` without `(e)`.

<!-- run: 42 -->
```wky
fn option<i32> sample(i32 n) {
    if (n < 0) { return none(); }
    return some(n);
}

pub fn i32 main() {
    [3]i32 readings = {20, -1, 22};
    i32 sum = 0;
    for (n in readings) {
        auto value = sample(n) else { continue; };
        sum += value;
    }
    println("{sum}");
    return 0;
}
```

Why can't we just log the missing reading and carry on?

<!-- reject: block must diverge -->
```wky
fn option<i32> read() { return none(); }

pub fn i32 main() {
    auto n = read() else { println("empty"); };
    return n;
}
```

If the block could fall through, what would `n` be? Even an `if` in
the block has to leave on every path. To supply an alternative value
and keep going, use a [value-producing match](control.md#matching-a-value).

## Who drops an error?

The following record owns its cleanup. We can count how many times it
runs by printing the offending line number.

<!-- run: drop 7 -->
```wky
struct BadRow { u64 line; }

impl BadRow {
    @destroy
    fn void destroy(self*) { println("drop {self.line}"); }
}

enum LoadError { @from Invalid(BadRow) }

fn result<i32, BadRow> read_row() {
    return err(BadRow { line: 7 });
}

fn result<i32, LoadError> load() {
    auto n = try(read_row());
    return ok(n);
}

pub fn i32 main() {
    auto outcome = load();
    _ = outcome;
    return 0;
}
```

The conversion transfers the payload into `LoadError.Invalid`. It gets
dropped once, when we discard the final result. If we handle the
failure with `else (e)` instead, `return err(LoadError.Invalid(take e));`
hands the owned error to the new variant. For a named owning result
or option, unwrap `move(outcome)` to make the transfer explicit.

`@from` belongs on an enum variant. The unrelated
[`from(input)` clause](../ownership/views.md) tells callers which
storage a returned view borrows.

[Typed results](errors.md) · [Rollback on failure](../verification/state.md) ·
[Changing a public error enum](../verification/compatibility.md#public-enums)
