# Functions and operators

A Whisky declaration can put the return type between `fn` and the
function name, as in `fn i32 difference(...)`. Parameter declarations
also put the type before the name, as in `i32 left`.

```wky
fn i32 difference(i32 left, i32 right) {
    return left - right;
}

pub fn i32 main() {
    println("{difference(right: 3, left: 10)}");
    return 0;
}
```

`fn difference(i32 left, i32 right) -> i32` declares the same function
using the arrow form. The examples here use the type-first form.
A function that returns no value uses `fn void name(...)`.
Every path that returns from a non-void function must supply a value.

The call prints `7`. Even though `right` is written first, it is the
second parameter. Labels determine where arguments go. Their expressions
still run in the order written, which matters if a call mutates a value
or writes output.

Still can distinguish overloads by their arguments. A different return
type alone cannot distinguish them. A function can return several values
together in a [tuple](tuples-and-destructuring.md).

## Compile-time evaluation

A constant may be easier to read as a calculation. Here `AREA` uses the
same function an ordinary caller could use. The `comptime` call asks Still
to evaluate it during compilation.

```wky
pure fn i64 square(i64 value) {
    return value * value;
}

const AREA = comptime square(12);
```

The evaluator checks numeric conversions and arithmetic. A `pure fn`
can update local values and read borrowed inputs. External writes,
mutable global reads and calls with incompatible effects violate purity.
A pure function can still depend on the contents of its arguments.

An `unsafe fn` puts raw-access preconditions on the caller. A function
that can establish those preconditions itself can confine the operation
to an `unsafe { ... }` block. [Raw pointers](memory-and-errors.md#raw-pointers)

## Attributes

Write attributes before declarations. Several attributes can precede
the same function.

| Attribute | Use |
| --- | --- |
| `@test`, `@ignore` | Select or skip functions in the `still --test` runner. |
| `@unsafe` | Declare an unsafe function. |
| `@noalloc`, `@nocapture` | Check allocation effects or whether pointer arguments escape. Unknown calls can prevent verification. |
| `@fp_contract` | Permit floating-point contraction. |
| `@fp_reassoc` | Permit reassociation, which may change the result of rounding. |
| `@fp_finite` | Permit finite-only floating-point assumptions. |
| `@construct`, `@destroy` | Identify [lifecycle methods](structs-methods-and-impls.md#lifecycle). |
| `@c_abi` | Request [C ABI lowering](../design/c-cpp-interop.md). |

For [function contracts](../compiler-and-toolchain/verification.md#check-a-function-contract),
write `requires` and `ensures` after the signature.

## Operator methods

If two offsets can be added, `left + right` can call a method on `Offset`.
Ordinary operator precedence still applies to an expression containing
that call.

```wky
struct Offset { i32 x; }

impl Offset {
    fn Offset self_add(self, Offset other) {
        return Offset { x: self.x + other.x };
    }
}
```

| Operators | Method names in order |
| --- | --- |
| `+ - * / %` | `self_add`, `self_sub`, `self_mul`, `self_div`, `self_mod` (or `self_rem`) |
| `& \| ^ << >>` | `self_bitand`, `self_bitor`, `self_bitxor`, `self_shl`, `self_shr` |
| Unary `- ~ !` | `self_neg`, `self_bitnot`, `self_not` |
| `== != < <= > >=` | `self_eq`, `self_ne`, `self_lt`, `self_le`, `self_gt`, `self_ge` |
| `value[index]` | `self_index` |
| `value[index] = item` | `self_index_set` with a pointer receiver and a `void` result |

For `grid[i] += amount`, the compiler evaluates the receiver and index
once, calls the getter, adds the value, and calls the setter on the same
receiver.
