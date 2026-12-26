# Enums and tagged unions

Consider a sensor that can return a reading, a pair of out-of-range
values, or no reading at all. The available data depends on which
alternative occurred. An enum gives each alternative its own name and
fields, and a match reads those fields only in the arm where they exist.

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

pub fn i32 main() {
    auto reading = Reading.Value(42);
    println("{value_or_zero(reading)}");
    return 0;
}
```

Construct a variant with its type name. A match arm can use the qualified
`Reading.Value` or the unqualified `Value` when the selector determines
the type. Bind as many fields as the active variant declares. Use one arm
per variant or add `else`. Different enum types have distinct identities
even when they share variant names.

## Owning variants

An enum can carry an owned buffer as comfortably as an integer, but the
whole enum then becomes move-only, even when the active variant is empty. For a variant
declared as `Data(owner<u8>)`, use `Message.Data(move(bytes))` to move the
buffer into it. Use `match move(message)` to transfer the active payload
to the selected arm. Cleanup visits only the active variant and drops any
payload its arm still owns on exit.

Whisky controls the layout of tagged values. For absence and fallible
operations, use the built-in [option and result types](typed-errors.md).
