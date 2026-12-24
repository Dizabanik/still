# Functions and operators

Put the return type before the function name and each parameter type before
its name. `fn difference(i32 left, i32 right) -> i32` is also valid.
Use `void` for a function that returns no value.

```wky
fn i32 difference(i32 left, i32 right) {
    return left - right;
}

fn i32 main() {
    println("{difference(right: 3, left: 10)}");
    return 0;
}
```

Call arguments can use parameter names as labels. Still evaluates arguments in
the order written and binds them to the selected signature. Argument types
distinguish supported overloads. A return type alone cannot distinguish
two overloads. For several return values, use a
[tuple](tuples-and-destructuring.md).

## Compile-time evaluation

Use `comptime` to evaluate a supported pure call with constant inputs
during compilation.

```wky
pure fn i64 square(i64 value) {
    return value * value;
}

const AREA = comptime square(12);
```

The evaluator applies numeric range and conversion checks to parameters
and return values. An invalid constant computation fails the build.

## Effects and unsafe operations

`pure fn` allows local mutation and reads through arguments. Still rejects
external writes, mutable global reads and calls without verified effects
where they violate purity. A pure function that reads via a reference can
still depend on the pointed-to value.

An `unsafe fn` (or a function marked `@unsafe`) requires the caller to
establish its raw-access preconditions. Call it from an unsafe context.
A regular function can use `unsafe { ... }` around operations whose
preconditions it establishes itself. See [raw pointers](memory-and-errors.md#raw-pointers).

## Attributes

| Attribute | Use |
| --- | --- |
| `@test`, `@ignore` | Include or skip a function in the executable built by `still --test`. |
| `@unsafe` | Declare an unsafe function. |
| `@noalloc`, `@nocapture` | Request checks on allocation effects and escaping pointer arguments, respectively. Unknown callees can prevent verification. |
| `@fp_contract` | Allow floating-point contraction. |
| `@fp_reassoc` | Allow floating-point reassociation. |
| `@fp_finite` | Allow finite-only floating-point assumptions. |
| `@construct`, `@destroy` | Mark [struct lifecycle methods](structs-methods-and-impls.md#lifecycle). |
| `@c_abi` | Request [native ABI lowering](../design/c-cpp-interop.md). |

Write attributes before the declaration. You can place several on one line.
Use `@requires(...)` when callers must establish an input condition and
`@ensures(...)` for a result callers can rely on.
[Write a contract](../compiler-and-toolchain/verification.md#check-a-function-contract) ·
[Review a contract change](../compiler-and-toolchain/reviewing-safety.md#read-a-contract-diff-before-reading-the-proof)

## Operator methods

To define how a type responds to an operator, declare the matching method
in its `impl`. The operator keeps its usual precedence.

| Operators | Method names in order |
| --- | --- |
| Binary `+ - * / %` | `self_add`, `self_sub`, `self_mul`, `self_div`, `self_mod` (or `self_rem`) |
| Binary `& \| ^ << >>` | `self_bitand`, `self_bitor`, `self_bitxor`, `self_shl`, `self_shr` |
| Unary `- ~ !` | `self_neg`, `self_bitnot`, `self_not` |
| Comparisons `== != < <= > >=` | `self_eq`, `self_ne`, `self_lt`, `self_le`, `self_gt`, `self_ge` |
| `value[index]` | `self_index` |
| `value[index] = item` | `self_index_set` with a pointer receiver and a `void` return |

```wky
struct Offset { i32 x; }

impl Offset {
    fn Offset self_add(self, Offset other) {
        return Offset { x: self.x + other.x };
    }
}
```

For an indexed compound assignment such as `grid[i] += amount`, Still
evaluates the receiver and index once, calls the getter, adds the value,
and calls the setter. The same receiver is used for both calls.
