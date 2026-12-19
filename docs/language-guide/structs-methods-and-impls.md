# Structs, methods, and impl blocks

Whisky provides struct declarations for defining data layouts, with methods and associated functions declared in separate `impl` blocks.

See the [readiness audit](../compiler-and-toolchain/struct-readiness.md) for
executable contracts and remaining language/ABI work. The compiler checks
visibility, declaration collisions, finite layouts, and ambiguous promotion.

## Struct declarations and field initialization

Structs declare named fields with explicit types:

```wky
import stdc;

struct ServerConfig {
    str host;
    i32 port;
    i32 max_connections;
}

fn i32 main() {
    let cfg = ServerConfig {
        host: "127.0.0.1",
        port: 8080,
        max_connections: 1000,
    };

    println("Listening on {cfg.host}:{cfg.port} (max {cfg.max_connections})");
    return 0;
}
```

Fields are laid out contiguously according to their natural data alignment.

## Methods and receiver semantics

Methods are defined inside an `impl StructName` block. The first parameter specifies how the instance is passed:

* `self`: Passed by value. Copyable structs can be copied; owning structs
  require an explicit move. Used for small, read-only instances.
* `self*`: Borrows one live value by address for the duration of the call. Used
  to mutate a receiver in place or avoid a large copy. Ordinary field access
  needs no unsafe block. The borrowed address cannot escape. An explicitly
  unsafe method retains a raw pointer contract.

```wky
import stdc;

struct Point {
    f64 x;
    f64 y;
}

impl Point {
    fn f64 distance_squared(self) {
        return self.x * self.x + self.y * self.y;
    }

    fn void translate(self*, f64 dx, f64 dy) {
        self.x += dx;
        self.y += dy;
    }
}

fn i32 main() {
    let pt = Point { x: 3.0, y: 4.0 };
    println("dist_sq = {pt.distance_squared():.1f}");

    pt.translate(2.0, 1.0);
    println("translated = ({pt.x:.1f}, {pt.y:.1f})");
    return 0;
}
```

Output:
```
dist_sq = 25.0
translated = (5.0, 5.0)
```

An explicit `ref<Point>` receiver permits checked mutation through a bounded
reference. Both `view.change(...)` and `Point.change(view, ...)` dispatch to it:

```wky
struct Point { i32 value; }
impl Point {
    fn void change(ref<Point> self, i32 value) {
        self[0].value = value;
    }
}
fn main() {
    owner<Point> points = own(1);
    ref<Point> view = ref_of(points);
    view.change(11);
    println("{points[0].value}");
    return 0;
}
```

For a `self*` method on checked storage, use `points[0].translate(...)`. The
receiver is evaluated once, checked, and protected during potentially
invalidating calls. A scalar leaf method proven to preserve storage avoids
pinning. Returning a checked reference to an owned field is permitted; returning
the borrowed receiver address is not. Use a checked reference for a receiver
that must survive coroutine suspension.

## Associated functions and constructors

Functions declared in an `impl` block without a `self` parameter are associated functions. They are invoked using the type name:

```wky
import stdc;

struct Matrix2 {
    f64 m00;
    f64 m01;
    f64 m10;
    f64 m11;
}

impl Matrix2 {
    fn Matrix2 identity() {
        return Matrix2 {
            m00: 1.0, m01: 0.0,
            m10: 0.0, m11: 1.0,
        };
    }
}

fn i32 main() {
    let mat = Matrix2.identity();
    println("m00={mat.m00:.1f} m11={mat.m11:.1f}");
    return 0;
}
```

## Associated constants

Constants associated with a struct are declared inside the `impl` block and accessed via `StructName.CONSTANT_NAME`:

```wky
import stdc;

struct Mat4 {
    [16]f32 data;
}

impl Mat4 {
    const DIM = 4;
    const TOTAL_ELEMENTS = 16;
}

fn i32 main() {
    println("Dimension: {Mat4.DIM}x{Mat4.DIM}, Elements: {Mat4.TOTAL_ELEMENTS}");
    return 0;
}
```

## Struct embedding and promotion

Whisky supports struct composition through embedding. Placing an unadorned struct type as a field embeds that struct directly into the outer layout, promoting its fields and methods to the outer struct:

```wky
import stdc;

struct Person {
    str name;
    u32 age;
}

impl Person {
    fn u32 get_age(self) {
        return self.age;
    }

    fn void have_birthday(self*) {
        self.age += 1;
    }
}

struct Employee {
    Person;
    u32 badge;
}

fn i32 main() {
    Employee emp = Employee {
        Person: Person { name: "Alice", age: 30 },
        badge: 1042,
    };

    println("Name: {emp.name}, Age: {emp.age}, Badge: {emp.badge}");
    println("Method promotion: age={emp.get_age()}");

    emp.have_birthday();
    println("After birthday: age={emp.age}");

    emp.Person.age = 25;
    println("Explicit access: age={emp.Person.age}");
    return 0;
}
```

### Collision rules

Direct fields and methods on the outer struct shadow promoted fields or methods with the same name. Promoted members from the embedded struct remain accessible by qualifying through the embedded type name (for example, `emp.Person.age`).

Otherwise the shallowest applicable member wins. Two candidates at the same
depth are an error; qualify the intended path explicitly. Only an unadorned
`Person;` promotes members. `Person person;` is an ordinary named field and
requires `emp.person.age`. Every promoted hop and the final member must be
visible to the caller.

## Declaration order and overloads

Methods may be declared after their callers, and impl blocks may precede
their structs. A type can have multiple impl blocks. Duplicate signatures
are errors. Overloads are selected by the
complete receiver and argument types, including named arguments. Return type
alone does not distinguish overloads. Fields, methods, and associated constants
are private to their source module unless declared `pub`.

Index syntax dispatches to `self_index` for reads and `self_index_set` for
writes. The setter takes a pointer receiver and returns `void`. For
`grid[index] += value`, the receiver and index are evaluated once, then the
compiler calls the getter and setter. A checked receiver stays live during
potentially invalidating calls, including index and right-hand-side evaluation.

## Generic structs and impls

```wky
struct Box(T) { T value; }
impl Box(T) {
    const LIMIT = 16;
    fn T get(self) { return self.value; }
    fn void set(self*, T value) { self.value = value; }
}
fn main() {
    Box(i32) box = {value: 7};
    box.set(11);
    println("{box.get()} {Box(i32).LIMIT}");
    return 0;
}
```

Multiple parameters use `struct Pair(A, B)` and `impl(A, B) Pair(A, B)`.
Fields, field defaults, and method signatures can use nested applications such
as `Box(T)`, tuples such as `(T, i32)`, and reordered arguments such as
`Pair(B, A)`. Each concrete application has its own nominal type and layout.
A symbolic field can refer to a generic struct declared later. Declare the
template before spelling a concrete application in a declaration.

## Interfaces and conditional impls

Declare required methods in an `interface`. An associated type gives each
implementation a place to specify a type used by its methods.

```wky
interface Readable {
    alias Item;
    fn Readable::Item read(self*);
}

struct Counter { i64 count; }
impl Counter : Readable {
    alias Item = i64;
    fn i64 read(self*) { return self.count; }
}

struct Box(T) { T value; }
impl Box(T) : Readable where T: Readable {
    alias Item = T::Item;
    fn T::Item read(self*) { return self.value.read(); }
}

fn main() {
    Box(Counter) box = {value: Counter{count: 42}};
    Box(Counter)::Item count = box.read();
    println("{count}");
    return 0;
}
```

`impl Box(T) where T: Readable` can also add ordinary methods when the
constraint holds. Only a declared conformance satisfies a constraint. Method
signatures must agree on argument types and labels, receiver shape, and
return type, and preserve the interface's safety and effect guarantees.
A concrete type may conform to multiple interfaces. An associated type name
must resolve unambiguously on the receiver. Within an impl header, declare an
associated type binding before using it in a method signature. If a function
signature projects from a concrete conformance, declare that conformance first.

Whisky resolves constraints and dispatch at compile time. Conditional impls
become available when the compiler needs methods, constants, or interface
bindings for a concrete type. Identical conformance declarations and overlapping
applicable conformances are errors.
Use `pub interface` and public methods for an interface used across imports.

## Resource ownership

A `resource` field lets a struct own an external pointer and its cleanup
callback. The struct participates in the same move, replacement, and scope
cleanup rules as other owning values. See [memory and errors](memory-and-errors.md#external-resources)
for the unsafe adoption boundary and callback requirements.

## Multiple bounds and specialization

Use `where T: Readable + Named` to require both interfaces. Free functions
use the same constraints and infer type arguments from their arguments,
including nested generic structs and tuples.

```wky
fn generic(T) T::Item read_value(T source) where T: Readable {
    return source.read();
}
```

Add `specialize` before `where` to replace an inherent method when all the
new bounds hold. The replacing declaration must have a strict superset of
the original bounds and preserve its signature, labels, visibility, and
effects. Competing applicable methods with incomparable bounds produce a
duplicate-signature error.

## Dynamic interface values

`box_interface(Read, value)` consumes a concrete value with the declared
conformance and returns an owning `dyn<Read>`. Different implementations
fit in the same variable, array, or struct field. A call through the box
uses a dispatch table and a checked loan of the payload.

```wky
interface Read { fn i32 get(self*); }
struct Cell { i32 number; }
impl Cell : Read {
    fn i32 get(self*) { return self.number; }
}
fn main() {
    dyn<Read> reader = box_interface(Read, Cell{number:42});
    println("{reader.get()}");
    return 0;
}
```

Dynamic interfaces require safe, non-coroutine `self*` methods. Overloads
select a table slot using the argument types and labels. For an interface
with associated types, list them in declaration order, as in
`dyn<Read, i64>`. Associated types may appear in method parameters and
returns, and type aliases inside dynamic interface arguments resolve to
their concrete types for equality, overload resolution, and generic
specialization. The constructor infers the associated types from the
concrete implementation. Moving a box transfers its payload. Dropping it
releases the payload, including any lifecycle hooks.

`const dyn<Read>` freezes the owned box binding itself and rejects method
calls. `const view<Read>` freezes only the view binding (like `ref<T>`),
so calling a `self*` method through a `const view<Read>` may still mutate
the borrowed referent. Mutable aliases across multiple views or direct
access to the underlying binding are allowed and carry no inferred LLVM
`noalias`.

`borrow_interface(Read, target)` produces a copyable `view<Read>` from:

* an `owner<Cell>` binding, a `ref<Cell>`, or a `ref_slice(cells, start, end)`;
* a managed element or subobject such as `cells[i]` or `cells[i].inner`;
* a mutable struct binding (local, parameter, global, `match`, `dregs`, or
  `select` binding), including owner-bearing and lifecycle-bearing structs;
* a mutable subobject of a struct or fixed-array binding, such as
  `outer.inner`, promoted embedded fields, or `items[i]`.

`const` inline bindings, `orbit` bindings, rvalue temporaries, slices, raw
pointers (`T*`, `self*`, `->`), custom index results, and aligned borrows
of packed fields are rejected. For managed storage the view shares the
allocation's descriptor and generation, narrowed to the target element or
subobject range. Construction checks that a complete receiver is present.

```wky
owner<Cell> cells = own(1);
cells[0].number = 42;
view<Read> reader = borrow_interface(Read, cells);
println("{reader.get()}");
release(cells);
```

Calling through the view pins the receiver descriptor during argument
evaluation and the method body. If argument evaluation fails via `try` or
`press`, already-evaluated owning arguments are cleaned up and the pin is
released. Releasing or resizing a managed allocation invalidates its
outstanding views. A stack view uses a pooled root descriptor (and
deduplicated child descriptors for subobjects) without counting as a heap
allocation:

* **Invalidates the view**: direct replacement, `move`, or `release` of the
  root binding (invalidates root and all subobject views); direct
  replacement, `move`, or `release` of a subobject (invalidates views
  contained in that subobject while leaving disjoint siblings and enclosing
  views valid); indirect replacement, `move`, or clear of a lifecycle- or
  owner-bearing value (including through `self*` or `@borrow`, using layout
  identity so replacing a single-field wrapper's inner field does not
  invalidate a view of the wrapper); and leaving the binding's scope
  (fallthrough, `return`, `break`, `continue`, `press`, `try` failure, or
  loop reentry), which invalidates all derived views before any destructor
  runs. Attempting to invalidate a pinned view traps with
  `invalidation during stable access`.
* **Keeps the view valid**: mutating scalar or non-replacing fields inside
  the borrowed struct (directly or through the view or an alias), replacing
  a disjoint sibling subobject, or copying the view handle.

Any later call through an invalidated view traps with a stale-reference
error. Ordinary `self*` methods and `@borrow` pointer parameters stay
unwrapped on the stack with no descriptor allocation.

## Struct lifecycle

`@construct` marks a named associated function that returns its enclosing
struct. Call it explicitly as `File.open(...)`. A struct may also have one
`@destroy fn void finish(self*)` method. A destructor-bearing value is
affine. Its hook runs before its fields are cleaned up on scope exit, early
typed error, replacement, or release. A move transfers that responsibility.

```wky
i32 closed;
struct File { i32 id; }
impl File {
    @construct fn File open(i32 id) { return File{id:id}; }
    @destroy fn void finish(self*) { closed += self.id; }
}
```

Fixed arrays, nested structs, tagged payloads, and managed allocations carry
the lifecycle of their initialized elements. Zeroed managed storage has
no active hook until a value is stored there. Shrinking a managed allocation
runs the removed elements' hooks in reverse index order. Growing preserves
the retained values and leaves newly added slots inactive.
Call `release` for early cleanup.

## C layouts

`@c_layout` gives a concrete record the target's natural C layout for its
supported scalar, raw pointer, array, and record fields. Add `@packed` for byte-packed
layout. Use `sizeof(Type)`, `alignof(Type)`, and `offsetof(Type, field)`
to inspect it. Packed-field reads and writes work directly. A field that
needs stronger alignment cannot be borrowed by address through a packed
record.

Pass `@c_layout` records by pointer or by value across fixed-signature
`extern "c"` declarations. Mark an exported function `@c_abi pub` to
generate its C entry point. Native imports can be called in an
`unsafe` block.

```wky
@c_layout pub struct Point { pub f64 x; pub f64 y; }
extern "c" fn Point c_translate(Point point, f64 dx);

@c_abi pub fn Point whisky_scale(Point point, f64 scale) {
    return Point{x: point.x * scale, y: point.y * scale};
}
```

Use `--emit-c-header point.h` to generate declarations for `@c_abi` exports.
The header works from C and C++. Still uses Clang to lower the native signature and
includes the adapter in its object and bitcode. Use `still -c` to emit
an object for another build, or `--link-object file.o` to link a native
object into a Whisky executable. `--shared -o` builds a shared library and
`--static-library -o` builds a static archive. A scalar-only import can request the
same ABI lowering with `extern "c" @c_abi fn`.

Generate bindings for selected declarations with the installed
`still-import-header` tool. From a source checkout, run
`python3 scripts/import_c_header.py` with the same arguments.

```sh
still-import-header point.h --function c_translate -o point.wky
```

Use `import "point.wky";` to load those declarations. The tool follows
record dependencies and handles C headers and global `extern "C"`
functions in C++ headers with plain data records. Use `--record` for
standalone records, `--language c++` for C++ code in a `.h` file, and
`-I` and `-D` for the include paths and macros used by the native build.
Bit-fields, custom alignment and variadic adapter calls require a handwritten
C wrapper. See [C++ class bindings](../design/c-cpp-interop.md#c-classes) for
constructor and method imports.
