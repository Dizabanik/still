# Records and methods

[Whisky manual](../README.md) / [The language](../README.md#the-language)

After `counter.advance()` returns, why is the count still two? Look for
the difference between the two receivers in this example.

<!-- run: 2 -->
```wky
struct Counter {
    i32 count = 0;
    i32 step = 1;
}

impl Counter {
    const START = 0;

    fn Counter start(i32 step) {
        return Counter { count: Counter.START, step: step };
    }

    fn void advance(self*) {
        self.count = sat_add(self.count, self.step);
    }

    fn i32 value(self) {
        return self.count;
    }
}

pub fn i32 main() {
    auto counter = Counter.start(2);
    counter.advance();
    println("{counter.value()}");
    return 0;
}
```

`Counter counter = {};` uses both defaults. A positional initializer
follows field order. The [spread](math.md#updating-a-value)
`Counter { ...counter, step: 5 }` copies the count and replaces the
step. Duplicate fields, excess initializers and incompatible spread
types are errors.

## Receivers

| Receiver | Use |
| --- | --- |
| `self` | Pass the value. Transfer ownership explicitly for a move-only receiver. |
| `self*` | Borrow mutable storage for a safe method such as `counter.advance()`. |
| `ref<Counter> self` | Borrow one value read-only. Add `mut` for write access. |
| None | Call on the type, as in `Counter.start(2)`. |

`advance` modifies the original counter through its `self*` receiver.
Here `sat_add` keeps the count at the nearest `i32` limit if the
next step would overflow. The method can use the address during
the call, and Still checks it for conflicts with other arguments. The address cannot escape a safe method. In an unsafe method,
`self*` has raw pointer semantics. Use `@borrow self*` or
`@borrow Counter* other` when an unsafe declaration needs a checked
call-scoped pointer borrow. Across imports, mark the type and the members
callers need as `pub`.

## Embedding

`struct Employee { Person; i32 badge; }` embeds `Person` so clients can
reach its visible members as `employee.name`. A direct member wins, then
the nearest visible embedding. Use the full path such as
`employee.Person.name` when paths are equally close. Declare
`Person person;` if you want clients to use an explicit subrecord.

## Lifecycle

A record can own a resource such as a file or a library handle. Its
`@destroy` method is where the corresponding cleanup belongs. Adding
a destructor makes the record move-only. The destructor runs before
field cleanup on scope exit, replacement or release. A move transfers that
responsibility to the recipient. `@construct` marks an associated
function that returns the enclosing type. Call it explicitly.

```wky
i32 last_closed;

struct Ticket { i32 id; }

impl Ticket {
    @construct fn Ticket open(i32 id) { return Ticket { id: id }; }
    @destroy fn void finish(self*) { last_closed = self.id; }
}
```

## Static interfaces

Several record types may offer the same operations to a generic caller.
An `interface` declares the signatures they must provide, and
`impl Type : Interface` declares a particular conformance. A generic bound then selects a concrete method, which Still
checks and lowers as a direct call. Use an enum when runtime alternatives
are part of the data model. [Generic bounds and associated types](../generics/intro.md#generic-functions-and-bounds)

Try changing `advance` to take `self`. Even if you update the local
copy, the caller hasn't given you access to its count. The star on
`self*` is what lets this method update the original record. For a
relationship between fields that every update has to preserve, put
[an invariant](../verification/state.md) on the record.
