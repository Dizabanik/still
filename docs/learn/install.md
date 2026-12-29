# Getting Still

[Whisky manual](../README.md) / Getting started

Whisky source files end in `.wky`. The program that reads them is called
Still. If `still --version` works in your shell, you can go straight to
[your first program](first-program.md).

## Which tools do I need?

For the first few examples you need Still, LLVM 21 and a working native
linker. [Install a release or build from source](../../INSTALL.md).
If you're working in a checkout, you can put the build directory on your
path for this shell. From the repository root, run

```sh
export PATH="$PWD/build-cmake:$PATH"
still --version
```

Try the [example that ships with the compiler](../../examples/hello.wky).

```console
$ still examples/hello.wky -o hello
$ ./hello
42
```

If Still starts but linking fails, try `still --check examples/hello.wky`.
If that succeeds, check the host toolchain and the linker command. A missing
LLVM shared library on startup is a different problem. Build Still against
the LLVM 21 installation you'll use to run it.

Install **Z3** before you reach the [first proof](../verification/intro.md).
You can write and run ordinary programs without setting up Lean or certificate
checkers. For [tensors](../ml/tensors.md) you'll need a build with LibTorch.
`still --torch-ldflags` lets you check that separately.
