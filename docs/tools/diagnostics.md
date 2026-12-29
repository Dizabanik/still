# Reading a diagnostic

[Whisky manual](../README.md) / [Building and shipping a program](../README.md#building-and-shipping-a-program)

If a later use of a buffer makes an earlier assignment illegal, the
compiler will usually point to the assignment. Look for the related
location that introduced the borrow, then find its last use. Try the
[two versions of this program](../ownership/intro.md) with `still --check`.

A diagnostic points to the source that triggered it, which may be an
imported file. In text output it can show a span, related locations and
a suggestion. A code such as `E0002` names the category.
`still --explain E0002` describes it independently of the source file.
Use `--color=never` when capturing text for logs.

| Code | Where to investigate |
| --- | --- |
| `E0001` | Syntax, including missing or unexpected tokens |
| `E0002` | A declaration missing or unavailable in scope |
| `E0003` | Mismatched types or an invalid type operation |
| `E0004`, `E0005` | Incorrect argument count or invalid arguments |
| `E0006` | A declaration or control transfer in an invalid context |
| `E0007` | A semantic constraint such as escaping local storage |
| `E0008` | A missing struct field |
| `E0009` | An effect contract such as `@noalloc` or `@nocapture` |
| `E0010` | A consumed owner, possibly moved on another control-flow path |
| `W0011`, `W0012` | Unreachable statement or unused binding |

## Follow an effect through calls

A helper can change the behavior of a function several calls away.
The diagnostic names the effects outside the declared bound and shows
a path to an operation that contributes one of them. For the
[printing example](../language/effects.md) it leads from `next`
through `trace` to the printing helper. A diagnostic may show several
effects but only one path. Check again after addressing it.

`none` means an empty set. `all` often points to an unannotated
foreign declaration or a callback whose target is unknown. A generic
function in the trace can appear under its specialized name.
A name such as `$$lambda_1__call` refers to a [lambda body](../language/lambdas.md).
Follow the source lines to see which [function argument](../generics/functions.md)
was passed. These checks can appear as MIR errors even if there's no
`E0009` diagnostic.

## Read a contract failure

A verifier diagnostic may report a particular input, such as the largest
`i32` reaching a call that requires room to add one. The reported span
points to the obligation that failed. Reading the caller's branch
conditions explains how that input reached it. For a
loop, establish what must still hold after each step. An unsupported
operation or unknown solver result calls for checking coverage or changing
the proof structure. [Worked counterexample](../verification/intro.md#check-a-function-contract)

## Integrate diagnostics with tools

```sh
still --check --diagnostic-format=json program.wky
still --diagnostic-format=json --explain E0002
```

Conventional JSON diagnostics are newline-delimited on stderr and carry
`type`, `level`, `code`, `message`, `location`, `notes` and `help`.
`location.column` is a byte column. The span length and source line may
also be available. The explanation command writes to stdout.

MIR and solver failures can use a separate record format, with
`category`, `location.col` and optional counterexample or hint fields
for contract failures. Driver and external tool messages can still arrive
as text. Use process status to determine success, and parse each stderr
line according to its format.

## When a proof fails

A counterexample describes a path in the model. Check the inputs, the
failed expression and any replay result before changing a contract.
If the diagnostic says `unsupported_semantics`, simplify the operation
or supply a missing invariant. An unknown solver answer or a timeout
leaves the question open. [Examples with loops](../verification/loops.md)
show how to inspect facts with `--explain-facts`.

## Integer casts in a solver query

In the [sample difference](../verification/intro.md#a-difference-that-can-be-negative),
the same bits can have different signed and unsigned values. In a
[dumped query](../verification/modes.md#inspect-proof-evidence),
`ubv_to_int` interprets the bits as unsigned and `sbv_to_int` as
signed. A cast back to a fixed width can appear as `int2bv`.
Still selects `(set-logic ALL)` for these mixed formulas. If a cast
appears to give the wrong answer, first check whether the arithmetic
took place before or after the conversion.
