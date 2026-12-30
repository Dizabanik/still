#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Linux-only checkers for the PR and merge gates. Run after verify_pins.py.
set -euo pipefail

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
curl -fsSL --retry 3 https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-unknown-linux-gnu.tar.gz -o "$work/elan.tar.gz"
echo "797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4  $work/elan.tar.gz" | sha256sum -c -
tar -C "$work" -xzf "$work/elan.tar.gz"
"$work/elan-init" -y --no-modify-path --default-toolchain "$(cat lean/lean-toolchain)"
export PATH="$HOME/.elan/bin:$PATH"
# Expose leanexport without putting Lean's bundled clang ahead of LLVM 21.
ln -s "$(lean --print-prefix)/bin/leanexport" "$HOME/.elan/bin/leanexport"
test -x "$HOME/.elan/bin/leanexport"
(cd third_party/con-leche && lake build con-leche)

rustup toolchain install 1.95.0 --profile minimal
for checker in carcara con-ron; do
  cargo +1.95.0 build --release --locked --manifest-path "third_party/$checker/Cargo.toml" --bin "$checker"
  test -x "third_party/$checker/target/release/$checker"
done

{
  echo "$HOME/.elan/bin"
  echo "$PWD/third_party/con-leche/.lake/build/bin"
  echo "$PWD/third_party/con-ron/target/release"
  echo "$PWD/third_party/carcara/target/release"
} >> "$GITHUB_PATH"

if [[ $1 == l2 ]]; then
  (cd third_party/con-agua && clang -std=gnu23 -O2 -pthread -o checker main.c checker.s && ln -s checker con-agua)
  echo "$PWD/third_party/con-agua" >> "$GITHUB_PATH"
  echo "WKY_CON_AGUA_BIN=$PWD/third_party/con-agua/checker" >> "$GITHUB_ENV"
fi
