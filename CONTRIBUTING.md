# Contribute to Whisky

Use [the installation guide](INSTALL.md) to set up LLVM 21 and build
`build-cmake/still`. To find the compiler stage that owns a feature, use
[the source map](docs/compiler-and-toolchain/source-architecture.md).
Follow [the code conventions](CODE_STYLE.md) when editing C or Whisky.

## Verify a change

```sh
cmake --build build-cmake --parallel
ctest --test-dir build-cmake --output-on-failure --parallel 2
```

For a focused check, pass a path filter to the test runner.

```sh
python3 scripts/test.py --still build-cmake/still --strict --filter ownership/
```

`cmake --build build-cmake --target still_debug` builds the debug compiler.
Use [the harness guide](tests/README.md) to add a test with an independent
expected result. For a checked failure, assert the diagnostic or trap
and its status. Preserve existing byte-exact fixtures unless the behavior
is changing intentionally. Update the relevant user guide when syntax,
runtime behavior or driver options change.

For a performance change, start with a correctness run for the affected
workload. Report the workload, flags, platform, toolchain and sample
statistics from a dedicated run. The benchmark guide records which
fixtures still need migration to MIR. [Benchmark guide](bench/README.md)

## Send a change for review

Describe the behavior that changes and the test that covers it. For
verification work, include the compiler revision, check options and
external tools used. CI uploads reports from the Linux and macOS jobs.
[Review safety and proof evidence](docs/compiler-and-toolchain/reviewing-safety.md)
[Maintainer workflow](.github/REPOSITORY_SETUP.md)

Contributions submitted for inclusion are provided under
[Apache 2.0](LICENSE). Preserve existing attribution and the
[separate timbr license](third_party/timbr.LICENSE).
