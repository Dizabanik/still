# Install Whisky

Install both `wky`, the default command for Whisky projects, and
`still`, the compiler it calls. Put Z3 on `PATH` for the proofs
requested by `wky`. `wky version` identifies both executables.

Still links against LLVM 21 and uses its Clang toolchain to build Whisky
programs. A release binary needs a compatible LLVM shared library and a
host linker. A source build also needs CMake 3.28 or newer, Python 3.9 or
newer, and a C11/C++ toolchain. The release workflow targets Ubuntu 24.04
on x86-64 and macOS 15 on ARM64.

## Build from source

On macOS, install the Xcode Command Line Tools and Homebrew LLVM. Use the
Apple C compiler for the host build and LLVM 21 tools for Whisky output.

```sh
xcode-select --install
brew install llvm@21 cmake ninja z3
export PATH="$(brew --prefix llvm@21)/bin:$PATH"
export CC=/usr/bin/clang
```

On Ubuntu 24.04, install `z3` and use the LLVM 21 packages for Noble. The project CI configures
the signed LLVM package source and installs the compiler, headers, tools,
sanitizer runtime, and linker. [CI toolchain setup](scripts/ci/setup_toolchain.sh)

Confirm `llvm-config --version` starts with `21.`. CMake uses its bin
directory to find Clang. Keep the host linker tools on `PATH` for native
Whisky builds.

```sh
git clone --recurse-submodules https://github.com/Dizabanik/whisky.git still
cd still
cmake -S . -B build-cmake -G Ninja -DCMAKE_BUILD_TYPE=Release
cmake --build build-cmake --parallel
./build-cmake/wky version
cmake --install build-cmake --prefix "$HOME/.local"
export PATH="$HOME/.local/bin:$PATH"
wky run examples/hello.wky
```

In an existing checkout, `git submodule update --init --recursive`
restores missing vendored dependencies. Set `-DBUILD_TESTING=OFF` for a
compiler-only build. Local builds specialize the compiler and embedded
runtimes for the host CPU by default. Set `-DSTILL_NATIVE_CPU=OFF` when
building a distributable compiler.

CMake looks for LibTorch by default, including the installation advertised
by the selected Python interpreter's `torch` package. Set
`-DSTILL_WITH_TORCH=OFF` to skip it. [Tensor setup](docs/ml/tensors.md#enable-libtorch)

## Install a release

Download the archive for your platform and its checksum from
[GitHub Releases](https://github.com/Dizabanik/whisky/releases). Use
`sha256sum --check <file>.sha256` on Linux or
`shasum -a 256 --check <file>.sha256` on macOS. Unpack the archive and
add its `bin/` directory to `PATH`. `BUILD.json` records the software
and source revisions used for the build.

The output of `wky version` identifies the installed pair. For an
older archive containing only `still`, the source build above
provides both executables.

If the binary cannot load its LLVM 21 shared library, build Still against
your local LLVM installation. Linking Whisky programs also needs the host
linker toolchain.

## Tests and verification tools

Put LLVM `FileCheck` and Z3 on `PATH` to run the compiler suites.

```sh
ctest --test-dir build-cmake --output-on-failure --parallel 2
```

A plain program can build without Lean. Contract proofs, certificate
checking, and Lean workflows have different tool requirements.
[Verification tools](docs/verification/modes.md#choose-a-proof-mode)

[Build your first program](docs/learn/first-program.md).
