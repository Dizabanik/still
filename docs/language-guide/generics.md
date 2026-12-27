# Generics

The two entries in a pair may have different types. An operation that
swaps the entries needs to swap their types too. In this example, a
`Pair<i32, i64>` becomes a `Pair<i64, i32>`.

```wky
struct Pair<A, B> {
    A first;
    B second;
}

impl<A, B> Pair<A, B> {
    fn Pair<B, A> swap(self) {
        return Pair<B, A> { first: self.second, second: self.first };
    }
}

pub fn i32 main() {
    Pair<i32, i64> pair = { first: 7, second: 99 };
    auto swapped = pair.swap();
    println("{swapped.first} {swapped.second}");
    return 0;
}
```

Angle brackets introduce type parameters in a declaration and specify
type arguments at a use. A type argument can itself be generic or a
tuple. Still specializes each concrete application so the fields have
their concrete layout and the methods can be called directly.

## Generic functions and bounds

A generic function sometimes needs more information than the type name.
To call `value.read()`, it needs a guarantee that such a method exists.
A `where T: Readable` bound states that guarantee. The interface also
has an associated type, `Item`, because each implementation gets to
decide what it reads.

```wky
interface Readable {
    alias Item;
    fn Readable::Item read(self*);
}

struct Meter { i64 count; }

impl Meter : Readable {
    fn i64 read(self*) { return self.count; }
    alias Item = i64;
}

struct Box<T> { T source; }

impl<T> Box<T> : Readable where T: Readable {
    alias Item = T::Item;
    fn T::Item read(self*) { return self.source.read(); }
}

fn<T> T::Item sample(T value) where T: Readable {
    return value.read();
}

pub fn i32 main() {
    Box<Meter> wrapped = { source: Meter { count: 42 } };
    println("{sample(wrapped)}");
    return 0;
}
```

`sample` infers `T = Box<Meter>`. The box implements `Readable` because
its contents implement it, and `T::Item` resolves to `i64`. The
result printed is `42`. Under `--check-mir --emit-mir`, the call has
a concrete specialization and dispatches to the selected method.

Use `where T: First + Second` to require both conformances. Each must
provide the associated types and matching methods, including receiver and
parameter modes, visibility, labels and effect requirements as applicable.

## Conditional methods and specialization

The box example uses a bound on a conforming impl. An inherent impl can
also be conditional. Its methods then exist only for instances that
meet the bound.

Use an inherent `specialize where ...` impl to provide a more specific
implementation under strictly stronger bounds. Keep its signature and
access, visibility and effect rules compatible with the original. Two
equally applicable methods with incomparable bounds produce an ambiguity.
[Conformance and specialization fixtures](../compiler-and-toolchain/struct-readiness.md)

## Compile-time values

Use a \`u64\` parameter when a value determines a storage layout or a function
signature. In \`[N]T\`, the length is part of the type. The following
function gets \`N\` from its arguments. The two arrays must agree on both
their length and element type.

~~~wky
fn<T, u64 N> T dot([N]T left, [N]T right)
    where N > 0
{
    T total = 0;
    for (i in 0..N) { total += left[i] * right[i]; }
    return total;
}
~~~

Call \`dot(a, b)\` when the argument types determine all parameters, or use
\`dot<i32, 4>(a, b)\` to supply them explicitly. A size expression such as
\`[R*C]T\` can use parameters already inferred elsewhere in the signature.
The compiler evaluates the expression with checked arithmetic before
building the instance. For nested storage, \`[R][C]T\` keeps each coordinate
and its extent visible to the bounds checker. Still stops an expanding
chain of function specializations at 64 nested instances.

A \`where\` clause on value parameters specifies which instances exist.
Check runtime arguments with \`requires\`. For example, \`where N > 0\`
rejects \`N = 0\` when the caller compiles, while \`requires index < N\`
applies to each call. Combine interface bounds and value conditions with
commas. Use \`comptime if (N == 4) { ... } else { ... }\` when the instances
need different code. Only the chosen block is compiled.

~~~wky
@align(A)
struct buffer<T, u64 N, u64 A>
    where N > 0, is_pow2(A), A >= alignof(T), A <= 4096
{
    [N]T data;
}
~~~

\`simd<f32, 4>\` and \`f32x4\` denote the same vector type. Use
\`simd<T, L>\` to take the lane count from a compile-time value. The
existing \`xN\` spelling still selects the native target width.

An interface can require a \`const u64 SIZE;\` member. The implementation
supplies a concrete integer constant. An interface signature can use
\`[Record::SIZE]u8\`, and its implementation can use \`[Concrete::SIZE]u8\`.

## Proof coverage and compatibility

\`--verify-inventory\` shows generic templates separately from their concrete
instances. On a scalar value-only template with a single return expression
and simple comparisons in \`where\`, \`@verify_generic\` asks Still to prove the
body for symbolic value arguments under the declared domain. An instance
proof applies to the named instance. A public project generic needs a
symbolic proof to pass \`--release\`.

An anchor check compares the admitted value arguments of public functions.
To change \`where N > 0\` to \`where N == 4\`, declare that the previously
admitted sizes other than 4 are removed.

~~~text
function: dot;
drop_instances: |N| N != 4;
~~~
