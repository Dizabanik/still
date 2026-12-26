# Diagnostics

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

## Read a contract failure

A verifier diagnostic may report a particular input, such as the largest
`i32` reaching a call that requires room to add one. The reported span
points to the obligation that failed. Reading the caller's branch
conditions explains how that input reached it. For a
loop, establish what must still hold after each step. An unsupported
operation or unknown solver result calls for checking coverage or changing
the proof structure. [Worked counterexample](verification.md#check-a-function-contract)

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
