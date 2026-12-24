# Install still

The source build requires LLVM and Clang 21, CMake 3.28 or newer, Python 3.9
or newer, and a C11 compiler. The release matrix covers Ubuntu 24.04 on
x86-64 and macOS 15 on ARM64. The normal compiler targets the host.

## Set up the toolchain

On macOS, install the Xcode Command Line Tools and put Homebrew LLVM first
on your path. Build the compiler and sanitized test binaries with Apple Clang.

```sh
xcode-select --install
brew install llvm@21 cmake ninja
export PATH="$(brew --prefix llvm@21)/bin:$PATH"
export CC=/usr/bin/clang
```

On Ubuntu 24.04, configure the LLVM 21 APT source for Noble, then install
the toolchain. These commands follow the repository and signing-key
configuration in [the CI setup script](scripts/ci/setup_toolchain.sh).

```sh
sudo apt-get update
sudo apt-get install ca-certificates curl gnupg cmake ninja-build python3
llvm_setup_dir="$(mktemp -d)"
curl --fail --location https://apt.llvm.org/llvm-snapshot.gpg.key -o "$llvm_setup_dir/llvm.key"
gpg --batch --dearmor -o "$llvm_setup_dir/llvm.gpg" "$llvm_setup_dir/llvm.key"
sudo install -m 644 "$llvm_setup_dir/llvm.gpg" /usr/share/keyrings/still-llvm.gpg
printf '%s\n' 'deb [signed-by=/usr/share/keyrings/still-llvm.gpg] https://apt.llvm.org/noble/ llvm-toolchain-noble-21 main' \
  | sudo tee /etc/apt/sources.list.d/still-llvm.list
sudo apt-get update
sudo apt-get install clang-21 llvm-21-dev llvm-21-tools libclang-rt-21-dev lld-21
export PATH="/usr/lib/llvm-21/bin:$PATH"
export CC=clang
```

Check that `llvm-config --version` starts with `21.`. The build looks for
Clang in the bin directory reported by `llvm-config`. The installed
compiler also uses tools on `PATH` to link native programs.

## Build and install

```sh
git clone --recurse-submodules https://github.com/Dizabanik/still.git still
cd still
cmake -S . -B build-cmake -G Ninja -DCMAKE_BUILD_TYPE=Release
cmake --build build-cmake --parallel
./build-cmake/still --version
cmake --install build-cmake --prefix "$HOME/.local"
export PATH="$HOME/.local/bin:$PATH"
```

Run `git submodule update --init --recursive` if an existing checkout is
missing `timbr/timbr.c`. The attached release source archive includes timbr.

Set `-DBUILD_TESTING=OFF` to build without the test targets. Local builds
default to `-DSTILL_NATIVE_CPU=ON`. Set it to `OFF` if you are distributing
the compiler to other CPUs of the same architecture. For a local Make build,
`make all` uses `LLVM_CONFIG` to find LLVM and writes `./still`.

## Use a release archive

Get the archive for your platform and its checksum from
[GitHub Releases](https://github.com/Dizabanik/still/releases). Verify the
checksum from the download directory with `sha256sum --check <file>.sha256`
on Linux or `shasum -a 256 --check <file>.sha256` on macOS. Extract the archive
and add its `bin/` directory to `PATH`. `BUILD.json` records the build host,
toolchain and source revisions.

Binary releases require a compatible LLVM 21 shared library and a host
linker toolchain. The installed compiler records the LLVM library directory
from its build. If the archive cannot find that library on your machine,
build from source against your LLVM installation.

## Tests and verification tools

You can build Still and compile a program with `still program.wky`
without installing Lean. Contract checks and artifact checks have their own
[tool requirements](docs/compiler-and-toolchain/verification.md).
For the test suite, put LLVM `FileCheck` and Z3 on `PATH`. Rust is used by comparison
benchmarks. Some verification suites use additional tools listed in
[the verification tool manifest](scripts/verify_tools.lock).

```sh
ctest --test-dir build-cmake --output-on-failure --parallel 2
```

[Write your first MIR program](docs/getting-started/hello-world.md).
