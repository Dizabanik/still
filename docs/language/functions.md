# Functions and operators

[Whisky manual](../README.md) / [The language](../README.md#the-language)

What does this print? Read the argument labels before you subtract.

<!-- run: 7 -->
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
Call it as a statement. A `void` call can't initialize an `i32`,
even if it changes an integer through a mutable argument.
Every path that returns from a non-void function must supply a value.

The call prints `7`. Even though `right` is written first, it is the
second parameter. Labels determine where arguments go. Their expressions
still run in the order written, which matters if a call mutates a value
or writes output.

Still can distinguish overloads by their arguments. A different return
type alone cannot distinguish them. A function can return several values
together in a [tuple](tuples.md).

A parameter like `i32 left` gives a name to a local value. To change
the caller's integer use `mut i32 left` and call with `mut n`.
[Access modes](../ownership/reference.md) also let a function consume an
owner or initialize an output.

## Which operation happens first?

The groups below go from tightest to loosest. Use parentheses around
bit tests, particularly when mixing `|` with comparisons.

| Group | Operators |
| --- | --- |
| Postfix | Call, field, method, subscript |
| Unary | `!`, `~`, `-`, address `&`, dereference `*`, cast |
| Product | `*`, `/`, `%`, `*%`, `*\|`, tensor `@` |
| Sum | `+`, `-`, `+%`, `-%`, `+\|`, `-\|` |
| Shift | `<<`, `>>` |
| Bit intersection | `&` |
| Exclusive or | `^` |
| Compare | `==`, `!=`, `<`, `<=`, `>`, `>=`, `in` |
| Bit union | `\|` |
| Conjunction and ranges | `&&`, `..`, `..=`, `..+` |
| Disjunction | `\|\|` |
| Choice and unwrapping | `condition ? yes : no`, [`expr else (e) { ... }`](propagation.md#when-the-call-site-matters) |

Binary arithmetic groups to the left. A nested conditional groups to
the right. Write `lo <= i && i < hi` to test two bounds. In an
assignment you can combine an update with arithmetic (`+=`, `-=`,
`*=`, `/=`, `%=`), bitwise operations (`&=`, `|=`, `^=`) or shifts
(`<<=`, `>>=`).

## Compile-time evaluation

A constant may be easier to read as a calculation. Here `AREA` uses the
same function an ordinary caller could use. The `comptime` call asks Still
to evaluate it during compilation. The precondition gives the range
of side lengths we accept. Every square in that range fits in `i64`.

```wky
pure fn i64 square(i64 value) requires 0 <= value && value <= 100 {
    return value * value;
}

const AREA = comptime square(12);
```

The evaluator checks numeric conversions and arithmetic. A `pure fn`
can update local values and read borrowed inputs. External writes,
mutable global reads and calls with incompatible effects violate purity.
A pure function can still depend on the contents of its arguments
and use private heap storage. [Effects and purity](effects.md) explains
why `@effects(none)` also forbids that allocation.

To share one definition between executable code and a contract,
use a [`math fn`](math.md).

A [lambda](lambdas.md) can remember local values between calls.
To pass a function to a generic helper, use [`Fn` for a named function
or `lambda` for a function that may capture values](../generics/functions.md).
To store different functions together, use [`box_lambda`](../generics/boxes.md).
A [`callback`](../interop/c.md#callbacks) holds a native function pointer.

An `unsafe fn` puts raw-access preconditions on the caller. A function
that can establish those preconditions itself can confine the operation
to an `unsafe { ... }` block. [Raw pointers](../interop/unsafe.md)

## Attributes

Write attributes before declarations. Several attributes can precede
the same function, either on separate lines/`@` tags or in a single
comma-separated list such as `@inline, noalloc, requires(x > 0), nocapture`.

| Attribute | Use |
| --- | --- |
| `@test`, `@ignore` | Select or skip functions in the `wky test` runner. |
| `@unsafe` | Declare an unsafe function. |
| `@effects(...)` | Limit the effects inferred from the body and its callees. See [effect names](effects.md#effect-names). |
| `@noalloc`, `@nocapture` | Check allocation effects or whether pointer arguments escape. Unknown calls can prevent verification. |
| `@inline` | Force inlining at eligible direct calls, even at `-O0`. |
| `@cold` | Mark a function as rarely executed (`cold` + `noinline`) so slow or error paths stay out of hot loops. |
| `@fp_contract` | Permit floating-point contraction. |
| `@fp_reassoc` | Permit reassociation, which may change the result of rounding. |
| `@fp_finite` | Permit finite-only floating-point assumptions. |
| `@construct`, `@destroy` | Identify [lifecycle methods](records.md#lifecycle). |
| `@c_abi` | Request [C ABI lowering](../interop/c.md). |

For [function contracts](../verification/intro.md#check-a-function-contract),
write `requires` and `ensures` after the signature.

### `@inline` and `@cold`

At `-O2` and above, Still suggests small, non-recursive functions
for inlining. LLVM decides which calls to inline. If a profile shows
a costly call remaining in a hot loop, try `@inline` and measure again.
Still emits LLVM's `alwaysinline` attribute and runs the `always-inline`
pass even at `-O0`. Forcing a large helper into many callers can increase
code size enough to hurt instruction-cache locality.

`@inline` cannot be combined with `@cold`, `@secret`, `@boundary`, `@c_abi`,
`@test`, `main`, `spec`/`proof` functions, interface
method declarations, or direct self-recursion. It also cannot force inlining
across `extern` calls, indirect function-pointer calls, or mutual recursion
cycles.

`@cold` marks a function as unlikely to execute (`cold` and `noinline`) so
LLVM keeps slow paths and error handlers out of line and optimizes callers for
the hot path. It cannot be applied to `spec`/`proof` functions or interface
method declarations, and cannot be combined with `@inline`.

## Operator methods

If two offsets can be added, `left + right` can call a method on `Offset`.
Ordinary operator precedence still applies to an expression containing
that call. Here we choose saturating addition, so an offset that would
exceed the largest `i32` stops at that value.

```wky
struct Offset { i32 x; }

impl Offset {
    fn Offset self_add(self, Offset other) {
        return Offset { x: sat_add(self.x, other.x) };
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

[Full attribute index](attributes.md) · [Generic functions](../generics/intro.md)
