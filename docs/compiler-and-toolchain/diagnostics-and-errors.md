# Diagnostics

Start with the source location and the message. Text diagnostics can show
a caret span, notes and a suggestion based on nearby names. A diagnostic
from an imported file points to that file. `--color=never` disables ANSI
color for captured logs.

```sh
still --check --diagnostic-format=json program.wky
still --explain E0002
still --diagnostic-format=json --explain E0002
```

## Stable codes on the default path

| Code | Where to look |
| --- | --- |
| `E0001` | Syntax, including a missing or unexpected token |
| `E0002` | A name is unavailable in scope |
| `E0003` | A type mismatch or invalid type operation |
| `E0004` | Incorrect number of arguments |
| `E0005` | Invalid arguments, such as duplicate labels |
| `E0006` | A declaration or control transfer is invalid here |
| `E0007` | A semantic constraint, such as escaping local storage |
| `E0008` | A missing struct field |
| `E0009` | An effect contract such as `@noalloc` or `@nocapture` |
| `E0010` | A consumed owner or a possible move on another control-flow path |
| `W0011` | Unreachable statement |
| `W0012` | Unused binding |

## Integrate diagnostics with tools

Conventional JSON diagnostics are newline-delimited objects on stderr.
They contain `type`, `level`, `code`, `message`, `location`, `notes` and
`help`. `location.column` is a byte column. The location carries the
span length and the source line when available. `--explain` prints its
answer to stdout.

MIR checks can emit `MIR error [number]` in text. Contract failures can
emit a separate JSON record with a `category` and `location.col`, and
may include a counterexample and hint. Driver errors, external tool
output and runtime traps can still be plain text. When reading stderr in
a tool, account for non-JSON lines and use the exit status to detect failure.
