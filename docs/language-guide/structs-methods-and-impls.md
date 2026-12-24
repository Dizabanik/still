# Structs and methods

A struct gives names and types to fields. Use a typed literal, or omit the
type when the surrounding declaration provides it. Fields can have defaults.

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
        self.count += self.step;
    }

    fn i32 value(self) {
        return self.count;
    }
}

fn i32 main() {
    let counter = Counter.start(2);
    counter.advance();
    println("{counter.value()}");
    return 0;
}
```

`Counter counter = {};` uses the field defaults. A positional literal
initializes fields in declaration order. A spread such as
`Counter { ..counter, step: 5 }` starts from another value and overrides
explicitly named fields. The compiler rejects duplicate field names,
excess initializers and incompatible spread types.

## Receivers

| First parameter | How to call and what it receives |
| --- | --- |
| `self` | `counter.value()` receives the value. Transfer ownership explicitly when the receiver is move-only. |
| `self*` | `counter.advance()` borrows one value by address for the duration of the call. It can modify the receiver. |
| `ref<Counter> self` | Accepts a read-only reference to one value. Use `mut ref<Counter> self` when the method needs to write. |
| No receiver | Call the associated function on the type, as in `Counter.start(2)`. |

A plain `self*` on a safe method is a call-scoped borrow. You can access
fields directly, and the borrowed address cannot escape through a return or
a retaining call. MIR checks the receiver against accesses in the same call that could
invalidate it. A mutating
receiver requires mutable inline storage. A plain `self*` on an unsafe
method has raw-pointer semantics. Write `@borrow self*` to keep the borrow
contract there, or `@borrow Counter* other` for a named pointer parameter.

A type may have several `impl` blocks. Still resolves overloads using the
receiver and argument types. Across an import boundary, mark the type and
each member that callers need as `pub`.

## Embedding

`struct Employee { Person; i32 badge; }` embeds a `Person` and promotes its
visible fields and methods, so `employee.name` can resolve to
`employee.Person.name`. A direct member wins over a promoted one. Otherwise,
the nearest visible embedding wins. When two paths are equally close,
write the full path. A named field such as `Person person;` requires
`employee.person.name`.

## Lifecycle

`@construct` marks an associated function that returns its enclosing
struct. Call it explicitly. `@destroy` marks the single destructor,
whose signature is `fn void name(self*)`.

```wky
i32 closed;

struct Ticket { i32 id; }

impl Ticket {
    @construct fn Ticket open(i32 id) { return Ticket { id: id }; }
    @destroy fn void finish(self*) { closed += self.id; }
}
```

A struct with a destructor is move-only. The destructor runs before field
cleanup on scope exit, replacement or explicit release. Moving the value
transfers cleanup to its new owner. MIR also tracks owning fields and
container elements when checking moves and inserting cleanup.

## Static interfaces

An `interface` declares the methods and associated types that a type must
supply. Write `impl Counter : Readable` to declare conformance. Generic
`where` bounds can then refer to that conformance. Still checks the
implementation's signature and access modes, specializes the caller and
lowers the selected method as a direct call in MIR.

Across imports, expose the interface, concrete type and methods needed
by the caller with `pub`. For a finite set of runtime alternatives, use an
enum and `match`. A typed `callback<...>` can carry a native function
pointer with a fixed signature. The old `dyn<I>` and `view<I>` interface
types are retired.
[Runnable example with bounds and associated types](generics.md#generic-functions-and-bounds)
