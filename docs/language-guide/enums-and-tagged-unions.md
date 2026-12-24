# Enums and tagged unions

An enum names the alternatives a value can hold. A variant can contain no
data or carry one or more typed fields. Construct a value with the type and
variant name, then read the payload with `match`.

```wky
enum Reading {
    Value(i32),
    OutOfRange(i32, i32),
    Missing,
}

fn i32 value_or_zero(Reading reading) {
    return match reading {
        Value(number) => number,
        OutOfRange(low, high) => 0,
        Missing => 0,
    };
}

fn i32 main() {
    let reading = Reading.Value(42);
    println("{value_or_zero(reading)}");
    return 0;
}
```

Arms can name variants as `Reading.Value` or simply `Value` when the selector
type identifies the enum. Bind the expected number of fields and cover every
variant, or add an `else` arm. Distinct enum types keep their own identity.

## Owned payloads

If any variant can hold an owning value, the enum is move-only. For example,
`Message.Data(move(bytes))` transfers a buffer into a `Data(owner<u8>)`
variant. `match move(message)` transfers the active payload into the arm.
When the arm leaves scope, it cleans up any owning binding still live there.
Cleanup only visits the payload selected by the tag.

Tagged values use inline payload storage. Their layout is internal to Whisky.
[Options and results](typed-errors.md) use the same style of matching.
