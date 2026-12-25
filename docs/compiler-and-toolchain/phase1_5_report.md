# Phase 1.5 Exit Gate Report

**Baseline commit:** `4e24887` (`main`, Phase 0 and Phase 1 preserved)  
**Working tree:** Uncommitted Phase 1.5 changes (not yet committed; awaiting exit-gate review before Phase 2)  
**Scope:** VCC retirement (1.5.A), validation evidence reconciliation (1.5.B), adversarial audit and design gates (1.5.C), and D1 verification IR experiment (1.5.D) per [WHISKY_PLAN.md](../../WHISKY_PLAN.md).  
**Untracked pre-existing files left untouched:** `ANTI_GAMING_RFC.md`, `WHISKY_PLAN.md`.

---

## Summary of Evidence Status

| Category | Status | Scope |
| --- | --- | --- |
| **Implemented** | Complete for 1.5 | VCC retired from active build/CLI/CI/docs; 5 soundness/fail-closed fixes in [contract_check.c](../../src/verify/contract_check.c); `k_mir_cov[]` aligned with [coverage-matrix.md](coverage-matrix.md). |
| **Tested** | Verified on `HEAD` + Phase 1.5 diff | **29/29** CTest suites passed (`174.57s`), **87/87** `tests/soundness/` cases passed, **5/5** `--strict-cert`/CPC negative & cache audit passed, `verify_pins.py --strict` passed, zero compiler warnings on `still`. |
| **Benchmarked** | Measured fresh | Apples-to-apples `4987c27` vs `HEAD` across `-O0`/`-O2`/`-O3` (7 reps + 1 warmup), runtime, `.text` bytes, and compile/verify cost. Phase 1 wrapper/loop micro-benchmark recorded at `4e24887` also included. |
| **Proven** | Partial (contract queries only) | Individual SMT/CPC+Ethos queries for tested fixtures (`ethos=correct`). The §3.1 formal MIR soundness theorem stated below is **not yet mechanized in Lean**. |
| **Unavailable / Unverified** | Explicit | `why3` CLI is not installed locally (no live Why3 run performed). `con-agua` (Linux x86-64) was not executed on macOS arm64. Legacy VCC sources are intentionally retained unbuilt. |

---

## 1.5.A — VCC Retirement (Sources Retained)

### Active Pipeline Removal

- **Retained on disk (unbuilt):** `src/backend/wky_vcc.c`, `include/still/wky_vcc.h`, `lean/WkyVcc/`, `scripts/test_phase5_vcc.py`, `scripts/test_vcc_isa_lockstep.py`.
- **Removed from active build & targets:**
  - `src/sources.list`: removed `src/backend/wky_vcc.c`.
  - `src/driver/main.c`: removed `#include "still/wky_vcc.h"`, all `--vcc-*` options/help/dispatch, and `vcc_obj` references. Any `--vcc` / `--vcc-*` / `--vcc=*` flag now exits with code `2` and prints `still: error: legacy VCC flag '<flag>' is not supported; the VCC backend has been retired (use the supported LLVM 21 backend)`.
  - `lean/lakefile.toml`: renamed package to `WhiskyProofs`, removed `defaultTargets = ["WkyVcc"]` and `[[lean_lib]] name = "WkyVcc"`.
  - `CMakeLists.txt`: removed `phase5-vcc` and `vcc-isa-lockstep`.
  - `.github/workflows/l2-release-gate.yml`: removed `cd lean && lake build && cd ..`, `test_phase5_vcc.py`, and `test_vcc_isa_lockstep.py`.
  - `.github/CODEOWNERS`: retained `/lean/WkyVcc/` lock so `scripts/ci/verify_pins.py --strict` stays green.
  - Updated docs: [cli-reference.md](cli-reference.md), [mir.md](mir.md), [source-architecture.md](source-architecture.md), [verification.md](verification.md).
- **Remaining non-active references (comments only):**
  - `include/still/mir.h:279` — comment noting Phase 5 flag origin.
  - `src/verify/qed_leaf.c:412` — comment describing `-- wky-src:` provenance parsing.

### Verification of Retirement

| Check | Command | Result |
| --- | --- | --- |
| Build graph | `grep -n "wky_vcc" build-cmake/build.ninja` | Zero matches |
| Linked symbols | `nm build-cmake/still \| grep -iE "wky_vcc\|vcc_emit\|vcc_verify"` | Zero matches |
| Default Lake target | `(cd lean && lake build)` | `Nothing to build.` (warns no default targets configured) |
| Legacy CLI flags | `--vcc`, `--vcc-obj`, `--vcc-arch`, `--vcc-format`, `--vcc-emit-lean`, `--vcc-verify-obj`, `--vcc-only-certified` | All 7 rejected with exit code `2` and `"retired"` message |
| Layout manifest | `ctest -R source-layout` | Passed (`0.06s`); `RETIRED_SOURCES = {'src/backend/wky_vcc.c'}` keeps exact-set enforcement for all other `src/**/*.c` |

### Test Inventory Delta (`31 -> 29` CTest Suites)

- **Retired (2 suites):** `phase5-vcc`, `vcc-isa-lockstep`.
- **Split / adapted (preserving non-VCC assertions):**
  - `scripts/test_trap_elision.py`: removed `wky-vcc` block; preserved all LLVM `-O0`/`-O3` and `mir_interp` `INT_MIN / -1`, `INT_MIN % -1`, and shift-width trap assertions; added exit-code-2 rejection assertions for all 7 legacy `--vcc-*` flags.
  - `scripts/test_diagnostics.py`: removed `--vcc-obj` `CertVcc.lean` check; preserved `--emit-lean-challenge` `--wky-src:` provenance check.
  - `scripts/test_latency_gate.py`: updated `test_lean_beam_warm_vs_cold` to use a standalone temp `BeamSample` Lean project instead of copying `lean/` (`WkyVcc`).
  - `scripts/test_source_layout.py`: added `RETIRED_SOURCES = {'src/backend/wky_vcc.c'}` so the retained source cannot silently re-enter `src/sources.list`.
- **Added (1.5.C regressions in `scripts/test_contract_soundness.py`):**
  - `glob_clobber.wky` (`@no_abort @ensures(ret == 1)` rejecting stale global assumption across a non-pure call).
  - `vp_bad.wky` (`vec_pop` rejected fail-closed under `@no_abort`).

---

## 1.5.B — Reconciled Validation Evidence

### Environment & Toolchain

- **Host:** `Darwin 27.0.0 Darwin Kernel Version 27.0.0: Tue Aug 11 21:05:48 PDT 2026; root:xnu-13432.1.9~1/RELEASE_ARM64_T6041 arm64`
- **Build:** `cmake -S . -B build-cmake -G Ninja -DCMAKE_BUILD_TYPE=Release && cmake --build build-cmake --parallel` (AppleClang 21.0.0.21000334 host C compiler; LLVM 21.1.5 target backend; **0 warnings** on `contract_check.c` rebuild).
- **Tools:**
  - `llvm-config --version`: `21.1.5`
  - `z3 --version`: `Z3 version 4.15.4 - 64 bit`
  - `cvc5`: `cvc5 1.5.0 [git 2a078f0 on branch HEAD]` (`third_party/cvc5-bin/cvc5-macOS-arm64-static/bin/cvc5`)
  - `ethos`: `0.3.0` (pinned in [verify_tools.lock](../../scripts/verify_tools.lock), commit `74756fb0c4a8`; `ethos` binary has no `--version` flag)
  - `carcara`: `carcara 1.2.0 [git f15c332 main]`
  - `lean`: `Lean (version 4.37.0, arm64-apple-darwin24.6.0, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release)`
  - `lake`: `Lake version 5.0.0-src+8ace68f (Lean version 4.37.0)`
  - `python3`: `Python 3.12.11`
  - `why3`: **NOT INSTALLED**
- **Pins (`python3 scripts/ci/verify_pins.py --strict`):**
  `PASS (lock=1647854c2aed532c..., env_audit=af6ca717009c68cf..., cpc=verified (35 files, tree=1ec032a5f706e5a1...), con_agua=verified (commit=d86aeec2ac66, checker.s=3fcc1c3d1eb6c37a...), codeowners=locked)`

### Supported Suite Results (Run After All Phase 1.5 Edits)

Command: `ctest --test-dir build-cmake --output-on-failure --parallel 2`  
Result: **29/29 passed (100%), total wall time `174.57 sec`.**

| # | Suite | Time (s) | # | Suite | Time (s) |
| --- | --- | ---: | --- | --- | ---: |
| 1 | `compiler-arena` | 0.08 | 16 | `diagnostics` | 2.87 |
| 2 | `structs-and-impls` | 13.51 | 17 | `check-mode` | 0.07 |
| 3 | `print-runtime` | 0.07 | 18 | `tooling` | 6.04 |
| 4 | `mir-core` | 0.06 | 19 | `branding` | 0.63 |
| 5 | `mir-frontend` | 0.32 | 20 | `optimization-report` | 1.12 |
| 6 | `mir-codegen` | 11.76 | 21 | `smoke` | 0.42 |
| 7 | `mir-default` | 0.47 | 22 | `unit` | 174.56 |
| 8 | `anti-gaming` | 1.76 | 23 | `harness` | 0.21 |
| 9 | `phase2-gates` | 0.74 | 24 | `c-struct-layout` | 8.95 |
| 10 | `part1-adversarial` | 0.28 | 25 | `c-callbacks` | 3.80 |
| 11 | `phase3-stack` | 41.53 | 26 | `source-layout` | 0.06 |
| 12 | `phase4-concurrency` | 7.04 | 27 | `reproducible-build` | 1.78 |
| 13 | `trap-elision` | 2.23 | 28 | `stdlib-section5` | 3.81 |
| 14 | `contract-soundness` | 4.07 | 29 | `stdlib-collections` | 4.08 |
| 15 | `latency-gate` | 22.97 | | | |

- **Soundness matrix (`python3 scripts/test.py --still build-cmake/still --strict --filter soundness/`):** `{'PASS': 87}` (all 29 fixtures × `O0`/`O2`/`O3`).
- **Contract soundness groups (`scripts/test_contract_soundness.py`):** 8 groups (`test_unchecked_callers_and_requires`, `test_transitive_no_abort`, `test_post_mut_out_propagation`, `test_recursion_and_decreases`, `test_total_soundness`, `test_inductive_and_nested_loops`, `test_floats_in_no_abort`, `test_phase1_edge_cases` covering 56 opcode rows) — passed in `4.07s`.
- **Reconciliation of historical count:** Prior plan text noted 30 non-unit suites; on `4e24887` there were **31 total** CTest entries (30 non-unit + `unit`). Retiring `phase5-vcc` and `vcc-isa-lockstep` yields **29 total** (28 non-unit + `unit`).

### Strict-Certificate (`--verify-contracts --strict-cert`) Audit

Executed via scratch script `p15_strict_audit.py` against `build-cmake/still`:

1. Cold `--verify-contracts --strict-cert --no-vc-cache --vc-cache-stats good.wky`: **PASS** (`hits=0 misses=1 writes=0 funcs=1 proved_insns=1`, SMT dumped).
2. Warm cached `--verify-contracts --strict-cert --vc-cache-dir=<tmp> --vc-cache-stats good.wky`: **PASS** (`hits=1 misses=0 writes=0 funcs=1 proved_insns=1`).
3. Negative contract (`@ensures(ret == x + 2)` for `return x + 1`) under `--strict-cert --no-vc-cache`: **PASS** (rejected with `postcondition` diagnostic).
4. Missing `cvc5`/`ethos` (`PATH=/usr/bin:/bin`) under `--strict-cert --no-vc-cache`: **PASS** (failed closed mentioning `cvc5`).
5. `--check-cpc --cpc-problem <smt2> --cpc-sig <Cpc.eo> --require-ethos`: **PASS** (valid proof accepted with `ethos=correct`; tampered `(assume @p1 false)` proof rejected; changed goal `bv1 32` → `bv2 32` rejected).

### Baseline Comparison: `4987c27` vs `HEAD` (+ Phase 1.5)

Measured on identical hardware, `clang -O2` harness (no LTO so calls cross ABI), same `common.wky` (`inc_unwrapped`, `sum_trapped`), 7 repetitions + 1 warmup, reported as `median [min..max] ms`. Built `4987c27` cleanly in a detached temporary worktree (removed immediately after benchmarking).

| Opt | Metric | `4987c27` | `HEAD` + 1.5 | Notes |
| --- | --- | ---: | ---: | --- |
| `-O0` | compile `common.wky` | 204.5 ms* | 18.1 ms | `.text`: `635B` vs `635B` |
| `-O0` | compile+verify `proved.wky` | n/a | 53.0 ms | `.text`: `553B` |
| `-O0` | `inc_unwrapped` (20M calls) | 35.93 `[35.81..38.09]` | 35.95 `[35.63..38.04]` | parity |
| `-O0` | `inc_req` checked wrapper (20M) | unsupported | 23.68 `[23.23..25.30]` | `4987c27` had no wrapper |
| `-O0` | `sum_trapped` (50M iters) | 174.50 `[170.51..179.50]` | 170.94 `[168.66..177.62]` | parity |
| `-O0` | `sum_proved` (50M iters) | unsupported | 108.47 `[105.42..117.56]` | **1.58× faster** than trapped |
| `-O2` | compile `common.wky` | 14.9 ms | 15.0 ms | `.text`: `72B` vs `72B` |
| `-O2` | compile+verify `proved.wky` | n/a | 50.1 ms | `.text`: `173B` |
| `-O2` | `inc_unwrapped` (20M calls) | 13.89 `[13.38..18.59]` | 14.01 `[13.40..18.39]` | parity |
| `-O2` | `inc_req` checked wrapper (20M) | unsupported | 13.44 `[13.39..13.63]` | parity |
| `-O2` | `sum_trapped` (50M iters) | 23.63 `[23.57..23.75]` | 23.59 `[23.49..24.50]` | parity |
| `-O2` | `sum_proved` (50M iters) | unsupported | 22.42 `[22.35..22.52]` | 1.05× faster than trapped |
| `-O3` | compile `common.wky` | 16.1 ms | 14.3 ms | `.text`: `72B` vs `72B` |
| `-O3` | compile+verify `proved.wky` | n/a | 49.8 ms | `.text`: `173B` |
| `-O3` | `inc_unwrapped` (20M calls) | 13.58 `[13.35..15.18]` | 13.53 `[13.40..15.27]` | parity |
| `-O3` | `inc_req` checked wrapper (20M) | unsupported | 13.53 `[13.34..13.61]` | parity |
| `-O3` | `sum_trapped` (50M iters) | 23.59 `[23.26..23.73]` | 23.59 `[23.36..23.89]` | parity |
| `-O3` | `sum_proved` (50M iters) | unsupported | 22.45 `[22.30..22.72]` | 1.05× faster than trapped |

*\*`4987c27` `-O0` compile (`204.5 ms`) occurred on the first launch of a freshly built binary; steady-state `-O2`/`-O3` compile times matched (`14.9–16.1 ms` vs `14.3–15.0 ms`).*  
`4987c27 --verify-contracts --check proved.wky` exited `1` with `error[E0001]: Expected '{'` at `@invariant(i <= n)`.

---

## 1.5.C — Adversarial Audit & Design Gates

### Issues Fixed in [contract_check.c](../../src/verify/contract_check.c)

1. **Post-call global havoc:** Across any call to a non-`pure` callee (or unresolved callee), all global locals and tracked global fields are now havoced to fresh symbols and their `@inv` re-assumed. Regression: `glob_clobber.wky`.
2. **VC cache key completeness:** Added `bounds_mode=%d` (`mod->bounds_check_mode`) to `compute_func_vc_key` so changing bounds-check mode cannot reuse stale shards.
3. **Fail-closed collection caps:** `dx_refs_all_bound` and `fvars_v` field collection now fail closed (`return 0` / `WKY_CONTRACT_SOLVER_ERROR`) when hitting `65536u` or `realloc` failure instead of silently truncating.
4. **Function-pointer precondition guard:** `MIR_OP_FUNC_ADDR` now checks non-`out` parameter `@inv` (`t_has_inv_param`) rather than only `target->ret_type`.
5. **Trapping container ops under `@no_abort`:** `MIR_OP_VEC_POP` and `MIR_OP_SLICE_SUB` now fail closed under `@no_abort` (since LLVM retains runtime traps when unproved). Regression: `vp_bad.wky`. Aligned `k_mir_cov[]` descriptions with [coverage-matrix.md](coverage-matrix.md).

### Verified Existing Protections

- **Two-entry-point invariant:** `MIR_INSN_PROVED_TRAP_FREE` and `MIR_INSN_PROVED_REQUIRES` are cleared on every run before verification, never set under `--draft`/`@draft`, and rolled back across the entire module if any function fails. Exported, C-ABI, or address-taken functions with non-runtime-evaluable `@requires` or parameter `@inv` keep all traps intact.
- **Cache-hit safety:** `apply_proved_flags` re-evaluates `cg.addr_taken[fi]` and `wky_mir_func_requires_is_runtime_evaluable` even on cache hits; under `--strict-cert`, `wky_verify_module_contracts_ex` re-checks the live on-disk `Cpc.eo` tree SHA-256 pin before accepting any non-trivial cached shard.
- **Recursion soundness:** Callee `@ensures(...)` is suppressed when `recursion_ok` is false (preventing circular self-proofs); SCC checks enforce shared `@decreases(...)` tuple arity.
- **Global stores:** `MIR_OP_GLOBAL_STORE` checks global `@inv` after store.

### Remaining Caps & Open Gaps (Inputs to Phase 2)

- **Hard limits in `contract_check.c`:** `cg_format_chain` `path[1024]`; `ty->array_len > 64` (fails closed for `@inv`); `dx_node_runtime_evaluable` `depth > 64`; `struct_inv_runtime_evaluable` `depth > 32`; `dx_refs_all_bound`/`fvars_v` fail closed at `65536u`; VC cache shard cap `1 MiB` (fails closed); path buffers `1024`.
- **Hard limits in `delta_expr.c`:** `char flat[256]`, `WKY_DELTA_MAX_NODES` (`20u` for delta checks), `char out[4096]`.
- **Unmodeled constructs / Phase 2 targets:**
  - `MIR_OP_CALL_INDIRECT` rejected inside verified functions (no callback contract types yet).
  - `MIR_OP_VEC_PUSH` / `VEC_RESERVE` / `ALLOC` implicit-growth failure semantics deferred to Phase 2.5 fallible allocation.
  - `MIR_OP_INTRINSIC` returns fresh opaque values (no functional postconditions).
  - Recursive entry measure snapshot (`@decreases`) should be formally snapshotted at function entry before any local mutation (Phase 2.4).
  - Open/closed struct invariants during exclusive `mut` mutation and indirect global mutation via `mut` alias (Phase 2.3).
  - Nested arrays of `@inv` structs (`array_len > 64` or multi-dimensional) fail closed today.
  - `MIR_OP_VEC_POP` and `MIR_OP_SLICE_SUB` fail closed under `@no_abort` until sequence/length invariants exist.
  - Public APIs with runtime-trapping `<name>` entry wrappers are transitional defenses for legacy callers, not yet rejected for verified release builds (Phase 2.1).
  - Wide 64-bit `bsearch` midpoint obligations can hit `cvc5` CPC 15s proof generation timeout (see D1 below).

### First Formal Statement (§3.1 Milestone 0 — Specification Only, Not Yet Mechanized)

Consider the core fragment $\mathcal{M}_0$: straight-line scalar bit-vector/boolean MIR instructions (`CONST_INT`, `CONST_BOOL`, `COPY`, `MOVE`, `LOAD`, `STORE`, `CHECKED_BINOP`, `WRAP_BINOP`, `UNOP`, `CMP`, `CAST`), a single conditional branch (`COND_BR`), and scalar `RETURN` / `FAULT_RET`.

- **State:** $\sigma = (\rho, \mu)$ where $\rho : \text{LocalId} \rightharpoonup \text{Val}$ maps initialized locals to fixed-width bit-vectors or booleans, and $\mu \in \mathbb{N}$ records remaining stack budget (constant inside straight-line $\mathcal{M}_0$).
- **Outcome domain:**
  $$O ::= \text{Ok}(v) \mid \text{Err}(e) \mid \text{Trap}(k) \mid \text{Stuck}$$
  where `Err(e)` is an ordinary recoverable `FAULT_RET` outcome ($e \ne 0$), `Trap(k)` is a forbidden runtime fault ($k \in \{\text{Overflow}, \text{DivZero}, \text{SignedMinDivNegOne}, \text{ShiftOob}, \text{BoundsOob}, \text{CastOob}\}$), and `Stuck` represents ill-typed or uninitialized access.
- **Big-step judgment:** $\langle f, \sigma_0 \rangle \Downarrow \langle O, \sigma_1, \varepsilon \rangle$ where $\varepsilon$ is the effect trace (empty for pure $\mathcal{M}_0$).
- **Obligation completeness theorem (target for Phase 2 Lean project, separate from retired `WkyVcc`):**
  Let $f \in \mathcal{M}_0$ be well-formed with precondition $P$, postcondition $Q$, and complete expected obligation manifest $E(f)$ containing one obligation $(id, pc, G)$ for every safety-sensitive instruction in every reachable block of $f$ plus `RETURN`/`FAULT_RET` postcondition obligations. If:
  1. $M(f) = E(f)$ (no omitted obligation ID),
  2. $\forall (id, pc, G) \in M(f).\; \models (P(\sigma_0) \land \llbracket pc \rrbracket_{\sigma_0}) \Rightarrow \llbracket G \rrbracket_{\sigma_0}$, and
  3. every proof certificate for (2) passes independent checking (`ethos=correct` against pinned `Cpc.eo`),
  then for every $\sigma_0$ satisfying $P(\sigma_0)$:
  - $\langle f, \sigma_0 \rangle \not\Downarrow \text{Stuck}$,
  - $\langle f, \sigma_0 \rangle \not\Downarrow \text{Trap}(k)$ for any $k$,
  - if $\langle f, \sigma_0 \rangle \Downarrow \langle \text{Ok}(v), \sigma_1, \varepsilon \rangle$ then $Q(\sigma_0, v, \sigma_1)$ and $\varepsilon = \emptyset$.

**Proof milestone plan:**
- **Phase 2:** Mechanize $\mathcal{M}_0$ (straight-line + 1 branch + omitted-obligation rejection) in a standalone Lean module (independent of `lean/WkyVcc/`), plus loops with explicit invariants.
- **Phase 3–4:** Extend with ownership/frames, `result<T, E>`, `errdefer` cleanup edges, and sequence/map ghost models.
- **Phase 5:** Bind per-function manifest checks directly into cached verification artifacts.
- **Phase 6:** Extend with sequentially consistent concurrent interleavings and lock-owned invariants.

### Memory, Effect, Exit, and Stack Policies

- **Memory:** Non-aliasing enforced syntactically in `mir_origins.c` / `mir_disjoint.c` (no SMT in borrow checking). Mutable borrows track `ref_origin` and `elem_origin` separately; `Shared<T>` is read-only. Verified trap elision (`nsw`/`nuw`, omitted div/bounds checks) is gated exclusively by `MIR_INSN_PROVED_TRAP_FREE`.
- **Effects:** Default pure/no-alloc inside `@boundary`/`@noalloc` unless declared via `@effects(...)`. Undeclared heap allocation, I/O, sync, `unsafe`, or unverified `extern` calls propagate transitively across the call graph.
- **Exits:** Normal return (`RETURN`), recoverable fault (`FAULT_RET`, nonzero code, executing `errdefer` LIFO), and transitional wrapper abort (`__wky_precond_trap`, `noinline`/`cold`/`noreturn`/`nounwind`). Hardware traps and process aborts never substitute for recoverable `Err`/`result`.
- **Stack:** `asm_gate.c` checks post-optimization object frames (default limit `65536` bytes or `@max_stack(N)`), including `__wky_precond_trap` and `__wky_proven_` symbols. Dynamic recursion depth and total task stack budgeting remain Phase 2.5 work.

### Trust Inventory (§1.2)

| Layer | Trusted Today | Independently Checked / Mitigated |
| --- | --- | --- |
| Frontend & MIR lowering | Lexer, parser, typechecker, generics, desugaring, `mir_build.c`, `mir_ownership.c`, `mir_origins.c`, `mir_verify.c` | Differential MIR tests & negative ownership suite (not formally proved). |
| Verification core | `contract_check.c` obligation generation, `delta_expr.c` translation, `spec_binder.c`, `delta_check.c`, `BitVec.umod_lt` tautology, Z3 (non-strict mode), `MIR_OP_ASSUME` (internal-only) | In `--strict-cert`: `cvc5 1.5.0` CPC proofs checked by `Ethos 0.3.0` against SHA-256-pinned `Cpc.eo` tree (`35` files); Lean shards checked by `wky_lean_env_audit.lean` + `con-leche` + `con-ron` (`con-agua` on Linux x86-64 CI). |
| Native execution | `mir_to_llvm.c`, LLVM `21.1.5`, assembler, linker, C ABI, `wky_runtime`, OS, ARM64/x86-64 hardware | `asm_gate.c` stack/trap/CT checks, `trap-elision` `-O0`/`-O3` tests, `unit` & TSan suites. |
| Application dependencies | Any reachable `extern`, `unsafe`, or `@asm_verified` item | Rejected transitively under `@no_abort` / `@total` / `--strict-cert` unless explicitly reviewed. |

---

## 1.5.D — [DECIDE] D1: Custom SSA Verification IR vs Why3

Implemented a standalone scratch prototype (`d1_verify_ir_proto.py`, ~333 LOC, no repository changes) modeling an SSA Verification IR (`Vir`) with explicit `expected_ids` obligation manifests across all 12 D1 workloads (19 cases total), tested live against **Z3 4.15.4** and **cvc5 1.5.0 CPC + Ethos 0.3.0**.

> **Honest limitation:** `why3` is **not installed** on this machine, so no live Why3 benchmark or proof-replay measurement was executed. Why3 comparisons below are architectural, not measured.

### Live Prototype Results (`d1_verify_ir_proto.py`)

| Workload | Status | Expected | Z3 (ms) | `cvc5` CPC + Ethos (ms) |
| --- | --- | --- | ---: | --- |
| `1_counted_acc_ok` | `unsat` | `unsat` | 6.8 | `ethos:correct` (31.1) |
| `1_counted_acc_bad` | `sat` | `sat` | 7.3 | — |
| `2_bsearch_ok` | `unsat` | `unsat` | 334.0 | **timeout** (`cvc5:unsat`, 15020.6) |
| `2_bsearch_bad` | `sat` | `sat` | 9.6 | — |
| `3_stack_push_ok` | `unsat` | `unsat` | 6.2 | `ethos:correct` (75.1) |
| `3_stack_push_bad_prefix` | `sat` | `sat` | 7.0 | — |
| `4_nested_ok` | `unsat` | `unsat` | 5.0 | `ethos:correct` (33.0) |
| `4_nested_bad` | `sat` | `sat` | 6.6 | — |
| `5_sort_swap_ok` | `unsat` | `unsat` | 6.2 | `ethos:correct` (36.4) |
| `5_sort_swap_bad` | `sat` | `sat` | 6.5 | — |
| `6_gcd_ok` | `unsat` | `unsat` | 5.4 | `ethos:correct` (33.2) |
| `6_gcd_bad` | `sat` | `sat` | 7.1 | — |
| `7_view_mut_havoc` | `sat` | `sat` | 6.6 | — |
| `8_global_havoc` | `sat` | `sat` | 7.1 | — |
| `9_callback_reject` | `REJECTED_EMPTY` | `REJECTED_EMPTY` | 0.0 | — |
| `10_errdefer_ok` | `unsat` | `unsat` | 5.3 | `ethos:correct` (32.7) |
| `10_errdefer_bad` | `sat` | `sat` | 14.2 | — |
| `11_break_exit_bad` | `sat` | `sat` | 13.5 | — |
| `12_omitted_ob_caught` | `MISSING_OBLIGATION` | `MISSING_OBLIGATION` | 0.0 | — (`missing=['div0']`) |

**Score:** **18/19** matched expected strict outcomes (`19/19` in Z3 at `5.0–334.0 ms`; `ethos:correct` in `31.1–75.1 ms` on all other positive cases). Only `2_bsearch_ok` (`bvadd lo (bvlshr (bvsub hi lo) 1)`) timed out in `cvc5 1.5.0` CPC proof generation (after printing `unsat`, exiting non-zero at `15020.6 ms`).

### Comparison & Recommendation

| Dimension | Custom SSA `Vir` | Why3 (architectural) |
| --- | --- | --- |
| TCB & dependencies | Reuses existing C verifier + `cvc5` CPC + `Ethos` + Lean challenge export | Adds OCaml/Why3 toolchain, drivers, and WhyML translation TCB |
| Proof checking | Direct `cvc5` CPC → `Ethos` (31–75 ms) and Lean 4 export | Mature multi-prover dispatch; extra glue to produce Ethos/Lean-bound certificates |
| Obligation completeness | Explicit `expected_ids` manifest checked trivially per program point | Why3 VC generator owns obligation generation (harder to bind to Whisky `MIR_INSN_PROVED_*` flags) |
| Diagnostics & cache | Exact MIR line/col, per-function Merkle VC cache already built | Needs reverse mapping from WhyML VCs back to `.wky` source |
| Wide BV proof generation | Timed out on 64-bit `bsearch` under `cvc5` CPC (solved in `334ms` by Z3) | Better multi-prover heuristics, still needs checked proofs for strict mode |

**Recommendation for D1:** Adopt **a small custom SSA Verification IR (`Vir`)** as the single production verification path (do not maintain two backends), paired with **Phase 2 D2 mathematical integers (`LIA` / `Int`) plus Lean fallback** to eliminate 64-bit bit-vector proof-generation timeouts such as `2_bsearch_ok` (`15s` in `cvc5` CPC vs `334ms` in Z3).

---

## Owner Decisions Needed Before Phase 2

1. **D1 (IR choice):** Confirm custom SSA `Vir` as the sole production verification IR (or request installing `why3` for a live head-to-head run before committing).
2. **D2–D7:** Confirm defaults in [WHISKY_PLAN.md Appendix D](../../WHISKY_PLAN.md) — mathematical integers in specs (`D2`), `result` vs `ret` (`D3`), generics (`D4`), deferred shared handles (`D5`), unified `result<T, E>` outcome clauses (`D6`), and keeping `let` (`D7`).
3. **Commit & Phase 2 go-ahead:** Review the uncommitted Phase 1.5 diff (16 modified tracked files + this report) before committing and starting Phase 2.1.
