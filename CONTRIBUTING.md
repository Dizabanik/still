# Contribute to Whisky

Compiler changes often reach more than one representation. For example,
changing when an argument moves may affect the parser, MIR verification,
and cleanup. The [source map](docs/compiler-and-toolchain/source-architecture.md)
points to those stages. The [installation guide](INSTALL.md) covers the
local LLVM build, and the [code conventions](CODE_STYLE.md) describe
names and example syntax.

## Check a change

```sh
cmake --build build-cmake --parallel
ctest --test-dir build-cmake --output-on-failure --parallel 2
```

For one group of fixtures, use the test runner's path filter.

```sh
python3 scripts/test.py --still build-cmake/still --strict --filter ownership/
```

Use the [test harness guide](tests/README.md) to choose the fixture style.
Derive expected output independently. For a compile-time rejection, assert
the diagnostic. For a trap, assert the relevant runtime behavior and exit
status. Preserve byte-exact fixtures unless the behavior changes.
`cmake --build build-cmake --target still_debug` builds the debug compiler.

When changing syntax, a runtime API or a driver flag, update the part of
the guide a user would reach when trying that operation. For a performance
change, verify the workload output first, then record the flags, machine,
toolchain and sample statistics. [Benchmark guide](bench/README.md)

## Send a change for review

State the behavior you changed and the evidence that covers it. For
verification work, include the command, compiler revision, external tool
versions and the artifacts examined.
[Review safety evidence](docs/compiler-and-toolchain/reviewing-safety.md) · [Maintainer workflow](.github/REPOSITORY_SETUP.md)

Contributions submitted for inclusion are provided under [Apache 2.0](LICENSE).
Preserve existing attribution and the [timbr license](third_party/timbr.LICENSE).
