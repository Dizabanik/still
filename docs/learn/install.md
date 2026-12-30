# Running Whisky

[Whisky manual](../README.md) / Getting started

Whisky files end in `.wky`. Use `wky` to check, build, test and run
them. It calls Still, the Whisky compiler. `wky version` prints both
versions and the path to the compiler.

## Which tools do I need?

[Install the tools](../../INSTALL.md), including LLVM 21, a native
linker and Z3 for proofs. In a source checkout, the following commands
select the local build for the current shell and show its version.

```sh
export PATH="$PWD/build-cmake:$PATH"
wky version
```

The [example that ships with the compiler](../../examples/hello.wky) prints one number.

```console
$ wky run examples/hello.wky
42
```

`wky run` checks, builds and executes the program. With
`wky build examples/hello.wky -o hello`, the executable stays
in the current directory as `./hello`.

If `wky check examples/hello.wky` succeeds but the build fails,
the source checks have passed. The verbose output of
`wky build -v examples/hello.wky` shows the compiler invocation
and any object or linker diagnostics. A missing LLVM shared library
at startup usually means the local LLVM installation differs from
the one used to build Still.

You can start without Lean or certificate checkers. For [tensors](../ml/tensors.md)
you'll need a build with LibTorch. `wky still --torch-ldflags` lets you
check that separately.

[Your first program](first-program.md) · [Working with `wky`](../tools/wky.md) ·
[Using Still directly](../tools/commands.md)
