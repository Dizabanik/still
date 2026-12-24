# Install the compiler

`still` is the command that compiles Whisky source files. Follow the
[installation instructions](../../INSTALL.md) for your platform. You can
build from source or use a matching release archive.

From a source checkout, the instructions produce `build-cmake/still`.
To follow the examples with the uninstalled compiler, run them from the
checkout and add the build directory to your path.

```sh
export PATH="$PWD/build-cmake:$PATH"
still --version
```

Continue with [your first MIR program](hello-world.md).
