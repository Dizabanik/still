# Build and inspect MIR

Still compiles Whisky through typed MIR by default. MIR instructions make
calls, branches and accesses to parts of a value explicit. The verifier
uses that information to track owners and the storage behind borrowed views.
The regular native build lowers verified MIR to LLVM. The direct
`wky-vcc` emitter consumes a smaller scalar subset.

## Check and build a program

Save this as `sum.wky`.

```wky
pub fn main() -> i32 {
    vec(i32) numbers = vec_new();
    vec_push(numbers, 20);
    vec_push(numbers, 22);
    return numbers[0] + numbers[1];
}
```

```sh
still --check sum.wky
still -O2 sum.wky -o sum
./sum
echo $?
```

The last command prints `42`. Still computes cleanup for every scope exit,
including the vector's drop on return. A normal build runs the MIR verifier
and checks applicable source contracts before emitting native code.
[Contract checking](verification.md)

## Inspect a stage of compilation

| Command | Result |
| --- | --- |
| `still --check sum.wky` | Check the normal build through lowering without writing normal build outputs or linking. |
| `still --check-mir sum.wky` | Verify MIR ownership, origins and structural rules without LLVM emission. |
| `still --check-mir --emit-mir sum.wky` | Print MIR and its module digest, and run the MIR verifier. |
| `still --emit-mir-ir sum.ll sum.wky` | Verify MIR and emit LLVM IR without linking. |
| `still --emit-mir-obj sum.o sum.wky` | Verify MIR and write a native object without linking. |
| `still --verify-contracts --check sum.wky` | Explicitly request source-contract checking alongside the normal build checks. |

`--build-mir` is a compatibility spelling for requesting a MIR build.
`--emit-mir` alone prints before solver checks and drop elaboration.
Pair it with `--check-mir` when reviewing ownership and lifetimes. Add
`--verify-contracts` to explicit MIR artifact commands when you want the
source contracts checked as well. Formatting and symbol queries stop at
the frontend. Proof and object checks on existing artifacts have their own
entry points. [Command-line reference](cli-reference.md) · [Artifact checks](verification.md#check-existing-artifacts)

## Choose parameter access

| Declaration | When to use it |
| --- | --- |
| `[]u8 bytes`, `ref<Item> item` | Inspect existing storage. Views are read-only by default and read-only borrows may alias. |
| `mut i32 count`, `mut []u8 bytes` | Update the caller's value or buffer. Call with `mut` and keep conflicting accesses disjoint. |
| `take owner<u8> bytes` | Transfer cleanup responsibility to the callee. Call with `take bytes` or an explicit move where required. |
| `out i32 count` | Initialize a caller slot. The callee must write it on every normal return. A fault return may leave it uninitialized. |

Use `with (mut value as borrowed) { ... }` when you need a scoped
mutable reborrow. The original access is suspended inside that scope.
Use `with (mut array.pair(i, j) as pair) { ... }` for the supported
two-element borrow. A proof of absence of traps for that operation needs
evidence that the indices differ.

## Declare where a view comes from

A view's origin is the backing storage it depends on. A returned view
can borrow from an input, and Still can infer the source when it has one
eligible input. Write `from(...)` when several inputs are eligible.

```wky
fn first([]u8 left, []u8 right) -> []u8 from(left) {
    return left;
}
```

Write `holds` when an output can retain a borrow after the call. A
`view struct` can hold read-only views alongside copyable data.

```wky
view struct TokenView {
    []u8 text;
}

fn collect([]u8 source, mut vec(TokenView) output holds(source)) -> void {
    vec_push(output, TokenView{text: read_view(source)});
}
```

The equivalent clause after the return type is
`holds(output <- source)`. Keep `source` live through the last use of
the retained token. The check follows the token through the vector and
across calls. Moving or releasing its backing owner while the borrow is
live is an error. [Ownership and storage](../language-guide/memory-and-errors.md)

## Follow an interface call in MIR

The frontend resolves `impl Type : Interface` and specializes bounded
generics with concrete types and associated types. MIR sees direct calls
to concrete methods. Use `--check-mir --emit-mir` on the bounded generic
example to follow the call from the specialized function to its
implementation. Parameter access, borrow origins and cleanup are checked
on that path just as they are for inherent methods.
[Static interface example](../language-guide/generics.md#generic-functions-and-bounds)

## Choose an output for further review

Emit LLVM IR to inspect the lowering and checks for a native build.
Emit an object and run `--asm-gate` when you need instruction-level
evidence, such as a stack budget or a scan for traps. Use
`--vcc-obj` with `--vcc-emit-lean` for a translation certificate on the
direct emitter's supported subset.
[Review safety and proof evidence](reviewing-safety.md)
