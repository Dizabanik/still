#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# LLVM's major version is part of the compiler ABI and embedded bitcode format.
set -euo pipefail

run_root() {
  if [[ $(id -u) == 0 ]]; then "$@"; else sudo "$@"; fi
}

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

install_archive() {
  local url=$1 digest=$2 dest=$3
  curl -fsSL --retry 3 "$url" -o "$work/archive.zip"
  echo "$digest  $work/archive.zip" | shasum -a 256 -c -
  unzip -qo "$work/archive.zip" -d "$dest"
}

case "${RUNNER_OS:-}" in
  Linux)
    # The workflow pins Ubuntu 24.04 rather than silently changing apt suites.
    run_root apt-get update
    run_root apt-get install -y --no-install-recommends ca-certificates curl gnupg cmake ninja-build python3 unzip
    curl --fail --silent --show-error --location --retry 3 \
      https://apt.llvm.org/llvm-snapshot.gpg.key --output "$work/llvm.key"
    gpg --batch --dearmor --output "$work/llvm.gpg" "$work/llvm.key"
    run_root install -m 644 "$work/llvm.gpg" /usr/share/keyrings/still-llvm.gpg
    printf '%s\n' 'deb [signed-by=/usr/share/keyrings/still-llvm.gpg] https://apt.llvm.org/noble/ llvm-toolchain-noble-21 main' > "$work/llvm.list"
    run_root install -m 644 "$work/llvm.list" /etc/apt/sources.list.d/still-llvm.list
    run_root apt-get update
    run_root apt-get install -y --no-install-recommends clang-21 llvm-21-dev llvm-21-tools libclang-rt-21-dev lld-21
    llvm_bin=/usr/lib/llvm-21/bin
    platform=Linux-x86_64
    z3_dist=z3-4.15.4-x64-glibc-2.39
    z3_sha=a41b690e89c343931471506cdc6d957b6044a200fd2d240cc017432afdff7d3e
    cvc5_sha=1627d6a1debbb64d1f7ae3659233d8e14e1ac53db22c1f4e5663da8972ddd6a6
    ethos_sha=b275223b2823b30117c9ad8a8080470634d48920c13d5b807f338c919242dcf8
    ;;
  macOS)
    brew install cmake ninja llvm@21
    platform=macOS-arm64
    z3_dist=z3-4.15.4-arm64-osx-13.7.6
    z3_sha=8bb3439772cafd75240d61abf255e89122850bab93563d1283b048359ab4e88f
    cvc5_sha=6958a0816f2dffda05ba1fa576e4614fceeaf58651132c5e5100860f304694de
    ethos_sha=676c89c4fefb9ae9d70ca21794c9e2e9f3eaa17548092c6c53f4262280f6cc18
    llvm_bin="$(brew --prefix llvm@21)/bin"
    ;;
  *)
    printf 'Unsupported runner: %s\n' "${RUNNER_OS:-unset}" >&2
    exit 1
    ;;
esac

# Use the same SMT-LIB dialect on both runners. Ubuntu 24.04 ships Z3 4.8.
install_archive "https://github.com/Z3Prover/z3/releases/download/z3-4.15.4/$z3_dist.zip" "$z3_sha" "$RUNNER_TEMP"
install_archive "https://github.com/cvc5/cvc5/releases/download/cvc5-1.5.0/cvc5-$platform-static.zip" "$cvc5_sha" third_party/cvc5-bin
install_archive "https://github.com/cvc5/ethos/releases/download/ethos-0.3.0/ethos-$platform.zip" "$ethos_sha" third_party/ethos-bin
chmod +x third_party/ethos-bin/ethos

z3_bin="$RUNNER_TEMP/$z3_dist/bin"
cvc5_bin="$PWD/third_party/cvc5-bin/cvc5-$platform-static/bin"
ethos_bin="$PWD/third_party/ethos-bin"
printf '%s\n' "$llvm_bin" "$z3_bin" "$cvc5_bin" "$ethos_bin" >> "$GITHUB_PATH"
echo "WKY_ETHOS_CPC_SIG=$PWD/third_party/cvc5/proofs/eo/cpc/Cpc.eo" >> "$GITHUB_ENV"
export PATH="$llvm_bin:$z3_bin:$cvc5_bin:$ethos_bin:$PATH"
cvc5 --version
[[ $(llvm-config --version) == 21.* ]]
clang --version
llvm-config --version
FileCheck --version
rustc --version
python3 --version
cmake --version
z3 --version
