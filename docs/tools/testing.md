# Testing a Whisky program

[Whisky manual](../README.md) / [Building and shipping a program](../README.md#building-and-shipping-a-program)

Put this in `counts.wky`. The test deliberately uses the largest byte.
Changing the wrapping addition to ordinary addition makes the program
trap before it can print.

```wky
test "byte rollover" {
    u8 n = 255;
    println("{n +% 1}");
}
```

```sh
still --test counts.wky -o counts-tests
./counts-tests
```

The first command **builds** the test runner. The second runs it.
Expect a zero in the output. `@test` marks a test function and `@ignore`
skips one. Printing alone won't fail a test on an unexpected answer.
For automated output comparisons see the [fixture format](../../tests/README.md).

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

To exercise the compiler's error and effect checks directly, use
`ctest --test-dir build-cmake -R '^errors-and-effects$' --output-on-failure`
in a test-enabled build. The [suite](../../scripts/test_errors_and_effects.py)
also checks destructor counts and compatibility diagnostics.

Run `python3 scripts/docs_api.py --check` to check signatures and
`python3 scripts/docs_api.py` to refresh the [declaration index](../api/README.md).
