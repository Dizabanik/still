#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Small deterministic correctness gates; no timings or speed thresholds.
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$root"
build_dir=${1:-build-ci}
build_dir=$(cd "$build_dir" && pwd)
still="$build_dir/still"
# The development host's Homebrew ASan runtime stalls before main. These
# untimed C comparison checks use the working Apple sanitizer on macOS.
cc=clang
if [[ $(uname -s) == Darwin ]]; then cc=/usr/bin/clang; fi

python3 scripts/bench.py --still "$still" --cc "$cc" --quick --verify-only --sanitize-c \
  --json "$build_dir/benchmark-verification.json"
# Historical programs still need to compile and agree with their C/Rust twins.
# These fixed-input comparisons remain separate from independent-oracle gates.
python3 scripts/bench.py --still "$still" --cc "$cc" --suite historical --verify-only \
  --json "$build_dir/historical-verification.json"
# The old descriptor/pin benchmarks depend on the removed wky_memory
# runtime. Exercise MIR vector growth, ownership and sorting against the
# independent oracles and sanitized C++ implementations.
python3 scripts/bench.py --still "$still" --cxx "${cc}++" --suite stdlib --quick --verify-only --sanitize-c \
  --json "$build_dir/stdlib-verification.json"
python3 scripts/bench_tools.py --still "$still" --verify-only \
  --json "$build_dir/tooling-verification.json"
python3 scripts/bench_cpp.py --still "$still" --rounds 2048 \
  --verify-only --json "$build_dir/cpp-classes-verification.json"
python3 scripts/bench_cpp.py --still "$still" --rounds 2048 --class-exchange \
  --verify-only --json "$build_dir/cpp-class-exchange-verification.json"
python3 scripts/bench_callback.py --still "$still" --rounds 2048 \
  --verify-only --json "$build_dir/c-callbacks-verification.json"
