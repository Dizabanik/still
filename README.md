# Whisky

Whisky is an experimental systems language with native compilation, explicit
ownership and typed errors. Its compiler, `still`, uses MIR by default.
MIR tracks ownership and the storage behind borrowed views before native
code generation. Save this example as `answer.wky`.

```wky
pub fn main() -> i32 {
    return 20 + 22;
}
```

```sh
still answer.wky -o answer
./answer
echo $?
```

The program returns status 42. Use `still --check answer.wky` to check
the build without linking. Generic functions can require static interface
conformance, and source contracts can specify input ranges, results and
effects. [Current implementation](IMPLEMENTATION.md)

- [Install still](INSTALL.md) from source or a release archive.
- [Write your first MIR program](docs/getting-started/hello-world.md).
- [Use MIR ownership and views](docs/compiler-and-toolchain/mir.md).
- [Write and verify contracts](docs/compiler-and-toolchain/verification.md).
- [Review safety and proof evidence](docs/compiler-and-toolchain/reviewing-safety.md).
- [Read the language and toolchain guides](docs/README.md).
- [Contribute to the compiler](CONTRIBUTING.md) and find [the test harness](tests/README.md).

Whisky uses the [Apache 2.0 license](LICENSE). See [NOTICE](NOTICE) for
attribution and [the timbr license](third_party/timbr.LICENSE) for the
diagnostic library.
