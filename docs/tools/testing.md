# Testing a Whisky program

[Whisky manual](../README.md) / [Building and shipping a program](../README.md#building-and-shipping-a-program)

What happens after 255? The test in `counts.wky` deliberately starts
at the largest byte.

```wky
@test fn void rollover() {
    u8 n = 255;
    u8 next = n +% (u8)1;
    println("{next}");
}
```

```sh
wky test counts.wky
```

The zero in the output tells us the counter wrapped.
Change `+%` to `+`. The default proof fails before the test runs.
The cast keeps both operands at byte width.

With no file argument, `wky test` first looks for `@test` in the
manifest entry. If it finds none, it looks for files with `@test`
directly in `tests/` and runs each separately. Use `@ignore` to
skip a test. For a file using `test "name" { ... }`, pass its path
explicitly. Discovery looks for the literal `@test` near the start
of each file.

Printing alone won't fail a test on an unexpected answer.
For automated output comparisons see the [fixture format](../../tests/README.md).
To build a runner for later use, `still --test counts.wky -o counts-tests`
leaves execution to you.

## Test the failure path

Use [core.testing](../api/core.testing.md) for a seeded sequence of
inputs, a scripted failure on a selected call and shrinking a failing
integer. [Allocator adapters](../library/allocators.md) let you check
what happens after an allocation fails. Test whether the caller can
still use its original value.

When fixing a rejected program, keep the old version around as a
negative test. Match the diagnostic as well as the exit status. A
missing import would otherwise make a test for a dangling view pass.

## Checking this manual

With Still and Z3 installed, `python3 scripts/test_docs.py` checks
the manual from the repository root. It follows local links, checks
that every page is reachable and tests the examples. Supply
`--still path/to/still` for another build and `--torch` to include
LibTorch. Plain Whisky blocks go through `--check`. HTML comments
before a block select `run: expected output`, `reject: diagnostic substring`
or `fragment`. In an output expectation write `\n` between lines.

The manual tests invoke Still directly. An example can pass these
tests and still fail the broader checks in `wky run` or `wky check`. A test-enabled
build also has dedicated suites for the CLI, proofs and lambdas.

```sh
ctest --test-dir build-cmake --output-on-failure -R '^(wky-cli|math-fn-and-infer|lambdas)$'
```

With `lean` on the path, the [Lean model](../verification/lean-model.md)
suite compares selected evaluations with native programs and checks
that invalid loans are rejected.

```sh
ctest --test-dir build-cmake --output-on-failure -R '^lean-model$'
```

To exercise the compiler's error and effect checks directly, use
`ctest --test-dir build-cmake -R '^errors-and-effects$' --output-on-failure`
in a test-enabled build. The [suite](../../scripts/test_errors_and_effects.py)
also checks destructor counts and compatibility diagnostics.

`python3 scripts/docs_api.py --check` compares published signatures
with the library. Without `--check` it refreshes the
[declaration index](../api/README.md).
