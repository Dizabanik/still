# Build your first Whisky program

Save this program as `answer.wky`.

```wky
fn twice(i32 value) -> i32 {
    return value * 2;
}

pub fn main() -> i32 {
    return twice(21);
}
```

In `twice`, the parameter type comes before its name and the return type
comes after `->`. The return value of `main` becomes the process exit status.

## Check, inspect, and build

```sh
still --check answer.wky
still --check-mir --emit-mir answer.wky
still answer.wky -o answer
./answer
echo $?
```

`--check` runs the normal compilation checks without linking. The
second invocation prints the intermediate representation and its
digest, and verifies MIR. A regular build also verifies MIR, emits a
native object through LLVM and links the executable. The last command
prints `42`.

You can also evaluate `twice` without linking a native program.

```sh
still --interp-func twice --interp-args 21 answer.wky
```

This prints `interp: 42`. Use the [MIR guide](../compiler-and-toolchain/mir.md)
to build a program with owned storage and views, or
[verify a function contract](../compiler-and-toolchain/verification.md#check-a-function-contract).

## Format source

```sh
still --format answer.wky
still --format-check answer.wky
```

`--format` prints canonical source to stdout. `--format-check` returns
status 1 when the source needs formatting. Both commands stop at the
frontend. Use `--check` when you also want ownership and origin checks.
