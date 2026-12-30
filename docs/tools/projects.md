# Splitting a program into files

[Whisky manual](../README.md) / [Building and shipping a program](../README.md#building-and-shipping-a-program)

Suppose `main.wky` calls a function in `lib/counter.wky`. Where
does Still look for the file? And which of the two names belongs
on the command line?

## Import a Whisky file

An import brings public declarations of a source file into scope. A
quoted path is relative to the file that contains the import, even several
levels down the import graph. If two paths reach the same file, Still
loads that canonical path once and keeps its source locations.

<!-- fragment -->
```wky
import "lib/counter.wky";

pub fn i32 main() {
    return counter_value();
}
```

The entire contents of `lib/counter.wky` can be one line,
`pub fn i32 counter_value() { return 42; }`. The command
`wky build main.wky -o counter` follows the import. Running
`./counter` returns status `42` without printing anything.

Mark only the declarations that other files need as `pub`. Use a
distinct name or overload signature when imports would otherwise collide.
Dotted built-in modules such as `std.vec` are loaded by name.
[Library map](../library/README.md)

## Project manifests

For a program with several modules, the entry source is often the same
for every build. A package manifest records that choice. For example,
the source tree with `main.wky` above can use this package description
in its root `wky.toml`.

```toml
[package]
name = "counter"
version = "0.1.0"
kind = "bin"
entry = "main.wky"
```

From a subdirectory, `wky build` finds the enclosing project.
At the root, `wky build .` and `wky build --manifest wky.toml`
select the same package.
The four package fields are required. `entry` points inside the manifest directory. The
`kind` is one of `bin`, `lib`, `spec` and `impl`. For a new project,
`wky init counter` creates a binary package. `wky init --lib prices`
creates a library with `src/lib.wky`. There `wky build` produces
`libprices.a`. A `spec` build checks the specification.
`wky still --validate-package wky.toml` validates the manifest and prints a digest.

A specification and its implementation can live in sibling directories.

```sh
wky init --spec rate-spec
wky init --impl rate-impl
wky check rate-impl
```

The link between them is the line `spec = "../rate-spec/wky.toml"`
in `rate-impl/wky.toml`. If you prefer a shorter
directory name, `wky init --impl rate` creates `rate/` with the same
package name (`rate-impl`) and the same link to the specification.

If `wky check` reports a malformed manifest, start with the line it
names. A missing closing quote on `entry` stops the build before
Still reads any Whisky source.

For a separate spec, name its package with a `-spec` suffix. Name the
implementation with `-impl` and set
`spec = "../counter-spec/wky.toml"` in its package table. The driver
checks the linked specification's MIR. Use `--spec-bind` to compare
implementation boundaries to the spec. The manifest's `[dependencies]`
table records named paths. Quoted Whisky imports control source loading.
[Public specification checks](../verification/compatibility.md#compare-public-specifications)

## Isolate artifacts

A build tool may compile two sources concurrently in one working
directory. Explicit output paths keep their objects and dependency files
from colliding.

```sh
mkdir -p build
wky build -c main.wky -o build/main.o \
  --emit-deps build/main.d --emit-interface build/main.json
```

The depfile contains the full quoted import graph and can be consumed
by Make or CMake's Ninja `DEPFILE` field. The JSON summary describes
public declarations, dependencies and the target. Native linking still
needs the object or library plus a compatible declaration.

## Link separately compiled modules

Use native ABI signatures between separately compiled modules. Generate
the header with `--emit-c-header`. For I/O runtime code, the default
`--runtime-mode=embed` lets LLVM optimize the runtime into the module.
If several objects share one runtime, build with `--runtime-mode=external`
and link the installed `libwky_runtime.a`. Other library modules may have
their own native archive dependencies.
[C exports](../interop/c.md#export-whisky-to-c) · [Library linking](../library/README.md#source-imports-and-native-libraries)
