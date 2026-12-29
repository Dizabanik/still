# What if the two lengths disagree?

[Whisky manual](../README.md) / [The language](../README.md#the-language)

A dot product with a fixed number of coordinates is a good place to
catch a mistake at the call. If you have a point in three dimensions
and weights in four, there isn't a sensible missing coordinate for
the compiler to invent.

## Compile-time values

Use a `u64` parameter when a value determines a storage layout or a function
signature. In `[N]T`, the length is part of the type. The following
function gets `N` from its arguments. The two arrays must agree on both
their length and element type.

```wky
fn<T, u64 N> T dot([N]T left, [N]T right)
    where N > 0
{
    T total = 0;
    for (i in 0..N) { total += left[i] * right[i]; }
    return total;
}
```

Call `dot(a, b)` when the argument types determine all parameters, or use
`dot<i32, 4>(a, b)` to supply them explicitly. A size expression such as
`[R*C]T` can use parameters already inferred elsewhere in the signature.
The compiler evaluates the expression with checked arithmetic before
building the instance. For nested storage, `[R][C]T` keeps each coordinate
and its extent visible to the bounds checker. Still stops an expanding
chain of function specializations at 64 nested instances.

A `where` clause on value parameters specifies which instances exist.
Check runtime arguments with `requires`. For example, `where N > 0`
rejects `N = 0` when the caller compiles, while `requires index < N`
applies to each call. Combine interface bounds and value conditions with
commas. Use `comptime if (N == 4) { ... } else { ... }` when the instances
need different code. Only the chosen block is compiled.

```wky
@align(A)
struct buffer<T, u64 N, u64 A>
    where N > 0, is_pow2(A), A >= alignof(T), A <= 4096
{
    [N]T data;
}
```

`simd<f32, 4>` and `f32x4` denote the same vector type. Use
`simd<T, L>` to take the lane count from a compile-time value. The
existing `xN` spelling still selects the native target width.

An interface can require a `const u64 SIZE;` member. The implementation
supplies a concrete integer constant. An interface signature can use
`[Record::SIZE]u8`, and its implementation can use `[Concrete::SIZE]u8`.

## Proof coverage and compatibility

`--verify-inventory` shows generic templates separately from their concrete
instances. On a scalar value-only template with a single return expression
and simple comparisons in `where`, `@verify_generic` asks Still to prove the
body for symbolic value arguments under the declared domain. An instance
proof applies to the named instance. A public project generic needs a
symbolic proof to pass `--release`.

An anchor check compares the admitted value arguments of public functions.
To change `where N > 0` to `where N == 4`, declare that the previously
admitted sizes other than 4 are removed.

```text
function: dot;
drop_instances: |N| N != 4;
```

## Proving a family of functions

```wky
@verify_generic
pub fn<u64 N> u64 add(u64 value) where N <= 20
    requires value <= 10
    ensures result == N + value
{
    return N + value;
}
```

`add<21>(0)` asks for an instance outside the family. `add<2>(11)`
uses a valid instance but violates its precondition. The former is a
specialization error. For the latter, check the call in a verified
caller. [Compare changes to the domain](../verification/compatibility.md).
