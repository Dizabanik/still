# Testing a Whisky program

[Whisky manual](../README.md) / [Building and shipping a program](../README.md#building-and-shipping-a-program)

Put this in `counts.wky`. The test deliberately uses the largest byte.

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

The command builds and runs the test. Expect a zero in the output.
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

Run `python3 scripts/test_docs.py` from the checkout with Still and Z3
installed. It follows local links from the contents, checks that every
manual page is reachable and tests the examples. Supply
`--still path/to/still` for another build and `--torch` to include
LibTorch. Plain Whisky blocks go through `--check`. HTML comments
before a block select `run: expected output`, `reject: diagnostic substring`
or `fragment`. In an output expectation write `\n` between lines.

The manual tests invoke Still directly. To exercise the `wky` defaults,
try an example with `wky run` or `wky check` as well. A test-enabled
build also has dedicated suites for the CLI, proofs and lambdas.

```sh
ctest --test-dir build-cmake --output-on-failure -R '^(wky-cli|math-fn-and-infer|lambdas)$'
```

To check the [Lean model](../verification/lean-model.md), put `lean`
on your path and run the following suite. It compares selected model
evaluations with native programs and checks that invalid loans are
rejected.

```sh
ctest --test-dir build-cmake --output-on-failure -R '^lean-model$'
```

To exercise the compiler's error and effect checks directly, use
`ctest --test-dir build-cmake -R '^errors-and-effects$' --output-on-failure`
in a test-enabled build. The [suite](../../scripts/test_errors_and_effects.py)
also checks destructor counts and compatibility diagnostics.

Run `python3 scripts/docs_api.py --check` to check signatures and
`python3 scripts/docs_api.py` to refresh the [declaration index](../api/README.md).
