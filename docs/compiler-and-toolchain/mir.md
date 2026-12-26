# Ownership in MIR

MIR describes calls and accesses to storage after types and generic
instances have been resolved. This is where Still checks a move on one
branch against a use after the branches join, or follows a borrow through
a call into a field. The drop pass subsequently inserts cleanup on scope
exits before LLVM lowers the code.

## Choose parameter access

The type in a parameter tells you what the value contains. Its access
mode tells you what the function may do with the caller's storage.

| Declaration | What happens at a call |
| --- | --- |
| `[]u8 bytes`, `ref<Item> item` | Borrow for reading. Read-only borrows may alias. |
| `mut i32 count`, `mut []u8 bytes` | Borrow for writing. The caller passes `mut` and conflicting accesses must be disjoint. |
| `take owner<u8> bytes` | Transfer ownership. The caller passes `take bytes` or an explicit move. |
| `out i32 count` | Provide a slot the function initializes on normal return. A fault may leave it uninitialized. |

`with (mut value as borrowed) { ... }` reborrows the value for a block.
The original access is suspended while the reborrow is active. For two
array elements, `with (mut array.pair(i, j) as pair) { ... }` can borrow
the pair. A proof that the operation cannot trap must account for both
bounds and the possibility that `i == j`.

## Declare where a view comes from

A result view may refer to a parameter after the function has returned.
The origin in `from(left)` tells the caller which of two inputs to keep
alive.

```wky
fn []u8 first([]u8 left, []u8 right) from(left) {
    return left;
}
```

Returning the same view in a record is also possible. Suppose records
are appended to an output vector each time a parser finds a token.

```wky
view struct TokenView {
    []u8 text;
}

fn void collect([]u8 source, mut vec<TokenView> output holds(source)) {
    vec_push(output, TokenView{text: read_view(source)});
}
```

`holds(output <- source)` after the parameter list is another spelling of
the same dependency. A caller that reads the stored text needs the
original source alive at that read. Growing or dropping an owner can
invalidate a live borrow, including one nested in an aggregate. MIR checks
these interactions even if the storage and its last use are in different
functions.

## Reading MIR

`still --check-mir --emit-mir source.wky` prints the representation used
for the ownership check. For a bounded generic call, the file can show
which concrete specialization was chosen. For a borrow failure, look
for the projected storage path and the call or move that affects it.
The printed digest identifies the module.

| Command | Stage |
| --- | --- |
| `still --emit-mir source.wky` | Print canonical MIR before solver checks and drop elaboration. |
| `still --check-mir source.wky` | Check MIR without LLVM emission. |
| `still --check source.wky` | Run regular checks, applicable contracts and lowering without linking. |
| `still --emit-mir-ir program.ll source.wky` | Emit LLVM IR from verified MIR. |
| `still --emit-mir-obj program.o source.wky` | Emit a native object without linking. |

Use `--verify-contracts` with the explicit artifact commands when
examining how a source proof affects code generation.
[Contract facts in lowering](verification.md#follow-facts-into-code-generation)
