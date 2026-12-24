# Imports, manifests, and separate compilation

## Import a Whisky file

Paths in quoted imports resolve from the file containing the import. Still
expands transitive imports once per canonical path. Declarations remember
their source files, which the compiler uses for visibility and diagnostics.

```wky
import "lib/counter.wky";

fn i32 main() {
    return counter_value();
}
```

Define `counter_value` as `pub fn i32 counter_value()` in `lib/counter.wky`
to make it callable from the entry file. Imports bring public names into
scope. Give declarations distinct names or overload signatures when
combining modules.

## Project manifests

Pass a project directory to load its `wky.toml`, or select a manifest with
`--manifest <file>`. Use `still --manifest wky.toml -o counter` with
the manifest below. Directory, manifest and single-file builds all
use MIR.

```toml
[package]
name = "counter"
version = "0.1.0"
kind = "bin"
entry = "main.wky"
```

The manifest reader accepts quoted string values and requires `name`,
`version`, `kind` and `entry`. `entry` is a path under the manifest directory.
`kind` can be `bin`, `lib`, `spec` or `impl`. Use the usual compiler flags
to select a library output. `--validate-package <file>` prints JSON
including the manifest's hash.

For a specification package, use a name ending in `-spec`. An implementation
package has a `-impl` name and `spec = "../counter-spec/wky.toml"` pointing
at its specification manifest. The driver validates and verifies the linked
specification's MIR. To compare it with implementation boundaries, use
[`--spec-bind`](verification.md#check-a-change-to-a-public-specification).
`[dependencies]` records named paths in the manifest. Source loading follows
quoted Whisky imports.

## Isolate artifacts

```sh
mkdir -p build
still -c main.wky --emit-obj build/main.o \
  --emit-deps build/main.d --emit-interface build/main.json
```

The depfile lists the entry file and its transitive quoted imports. It works
with Make or as a CMake custom command's `DEPFILE` with Ninja.
The interface summary contains source and target information, dependencies
and public declarations. It is metadata for tools. To consume compiled
native code, link its object or library and import compatible declarations.

A linking invocation in explicit artifact mode uses a temporary object
when no object path is supplied. Name outputs per target when several
builds share a working directory.

## Link separately compiled modules

The default `--runtime-mode=embed` can optimize runtime code within
one compiled module. To share the I/O runtime across several objects,
build them with `--runtime-mode=external` and link the installed
`libwky_runtime.a`. Use a native ABI signature for boundaries between
separately built modules. `--emit-c-header` generates declarations for
supported exports. [Native callers](../design/c-cpp-interop.md)
