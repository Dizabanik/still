# Running Whisky

[Whisky manual](../README.md) / Getting started

Whisky files end in `.wky`. Use `wky` to check, build, test and run
them. It calls Still, the Whisky compiler. `wky version` prints both
versions and the path to the compiler.

## Which tools do I need?

[Install the tools](../../INSTALL.md), including LLVM 21, a native
linker and Z3 for proofs. If you're working in a checkout, put the
build directory on your path for this shell. From the repository root, run

```sh
export PATH="$PWD/build-cmake:$PATH"
wky version
```

Try the [example that ships with the compiler](../../examples/hello.wky).

```console
$ wky run examples/hello.wky
42
```

`wky run` checks the program, builds it and runs it. To keep a named
executable, use `wky build examples/hello.wky -o hello` and run `./hello`.

If the build fails, try `wky check examples/hello.wky`. That runs
the source checks without linking. If it succeeds, use `wky build -v
examples/hello.wky` to inspect the compiler invocation and look for
an object check or linker diagnostic. A missing LLVM shared library
at startup is a different problem. Build against the LLVM 21 installation
you'll use to run Still.

You can start without Lean or certificate checkers. For [tensors](../ml/tensors.md)
you'll need a build with LibTorch. `wky still --torch-ldflags` lets you
check that separately.

[Your first program](first-program.md) · [Working with `wky`](../tools/wky.md) ·
[Using Still directly](../tools/commands.md)
