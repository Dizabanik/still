# Phase 2 / Phase 3 Exit-Gate Audit

- **HEAD (before this report update):** `9fbf4de` (`main`, **no push performed**)
- **`WKY_MIR_CHECKER_VERSION`:** `22u`
- **Scope:** Priorities 1–4 completed incrementally without starting Phase 4, without expanding `lib/std/`, keeping LLVM 21.1.5 trusted and `wky-vcc` disabled/unbuilt.
- **Untracked files left untouched:** `ANTI_GAMING_RFC.md`, `WHISKY_PLAN.md`.

---

## 1. Completed Commits

| Commit | Priority | Summary |
| --- | --- | --- |
| `2ac2fe0` | 1.1 | Recursive `@max_depth(K)` entry obligation (`0 <= m < K`, `K >= 2`, SCC peer checks), overflow-safe cycle stack accounting in `asm_gate.c`, `QF_UFBV -> QF_BV` tightening + per-obligation `cvc5 CPC -> Ethos` under `--strict-cert`. |
| `abb22b8` | 1.2 | Transitive trapping-allocation rejection (`own`, `heap`, `shared`, `atomic_shared`, `vec_push`, unchecked `vec_reserve`) under `@fallible_alloc`, `@no_abort`, and `--verify-all` (preserving `try_own`, `try_heap`, `vec_try_reserve`, `vec_new`). |
| `10b4b7d` | 2.3 | Replaced sole `MirFunc.is_verified` with per-property `WkyFuncEvidence` (`no_abort`, `total`, `fallible_alloc`, `contracts`, `depth`, `concurrency`, `vir_cpc`, `asm_gate`) using distinct statuses (`not_requested`, `not_applicable`, `verified`, `trusted`, `unsupported`, `unresolved`, `failed`); moved `wky_verify_print_inventory` strictly after all verification stages; added `generic_func_templates` / `generic_struct_templates` / `incomplete_generic_coverage`; added attribute support on `extern "c" fn`. |
| `ea03ddf` | 2.4 | Attached canonical typed `DxNode *` contract ASTs onto `MirFunc` (`req_ast`, `ens_ast`, `ens_ok_ast`, `ens_err_ast`), `MirStruct` (`inv_ast`), and `MirBlock` (`loop_inv_ast`, `loop_dec_ast`); added shared short-circuit `dx_collect_definedness` (div0, signed `INT_MIN / -1`, shift width, fixed-array bounds) across `contract_check.c` and `vir.c`; unified contradictory/vacuous `@requires` checks (Z3 + `--strict-cert` CPC/Ethos + `Vir`). Bumped checker version `14u -> 15u`. |
| `72e5625` | 3.5 | Added contextual `spec fn` and `proof fn` (pure, total, noalloc, erased from LLVM IR, runtime-call ban, `ghost lemma(...);` proof reuse in `contract_check.c`); fixed `has_global_access_dfs` gap on terminators (`return g;`, `if (g)`) and call arguments (`f(g)`); propagated non-faulting callee `@ensures_ok` at call sites in `contract_check.c` and `vir.c` (blocking propagation for faulting callees); added `scripts/test_phase2_foundations.py` with live `cvc5 CPC + Ethos` `bsearch4` and `sort4_perm`. Bumped checker version `15u -> 16u`. |
| `1e10c64` | 4.6 | Added refinement types (`type Price = u64 where it > 0;`, enforced at init/assign/call/return, arithmetic decays to base type, VC cache invalidated on predicate changes); automatic checked unit-accumulator inference for canonical straight-line `for (i = lo; i < hi; i += 1)` loops with `--explain-facts` provenance; opt-in `@contract_v2` (plain mut/out `x` = exit value, `old(x)` = entry value; legacy unchanged) + non-destructive `--migrate-contracts`; guarded indexing/arithmetic tests in both verifiers; instantiated generic verification controls. Bumped checker version `16u -> 17u`. |
| `ecdfd53` | Audit | Initial Phase 2/3 exit-gate audit report. |
| `dfd89ca` | Gap 1 | Generalized canonical loops and DAG accumulator inference (multiple accumulators, arbitrary constant steps, `<=`/`>=`/countdown, conditional `if`/diamond, early `break`, mixed integer widths). Bumped checker version `17u -> 18u`. |
| `160649e` | Gap 2 | Fixed-size array scalarization (`QF_BV`, up to 16 elements) in `Vir` and `contract_check.c` (including `bsearch8`, `sort4`, `sort4_wrapper`, dynamic index writes), plus `vir_select_logic` promoting `QF_LIA -> QF_NIA` in `--vir-math-int` so `nested_mul` certifies via `cvc5 CPC + Ethos` in `0.67s`. Bumped checker version `18u -> 19u`. |
| `4b3f0c0` | Gap 3 | First-class pure `spec fn` calls in contracts via `DX_ITE` + fuel-bounded unfolding (`@fuel(N)`), guarded definedness, loop/non-`spec`/`proof fn` bans, and transitive `spec_bodies` VC cache invalidation. Bumped checker version `19u -> 20u`. |
| `28f0e05` | Gap 4 | Closed `Vir` parity gaps (refinement types, `ghost proof fn`, flattened value-structs with `@inv` and multi-field `@strong_fault_rollback`, canonical `for`-loop synthesis gated on `MIR_OP_LOOP_INDEX`, opaque `BV` floats with fail-closed `float<->int`), **and fixed a soundness bug in both `vir.c` and `contract_check.c`** where post-call `(assert (=> pc callee_ens))` leaked backward to prove the callee's own `@requires` (`decl_limit` / `decl_len` prefix slicing). Bumped checker version `20u -> 21u`. |
| `dececa7` | Gap 5 | Exported scalar `@ensures_ok` / `@ensures_err` outcome clauses as Lean 4 `Except` predicates (`<fn>_ok_post`, `<fn>_err_post`), parenthesizing multi-token types (`(BitVec 32)`) and rejecting unsupported struct types fail-closed. Verified live with Lean 4.37.0. |
| `12fce86` | Gap 6 | Emitted runtime refinement checks in `mir_to_llvm.c` for unverified, `--draft`, public, C-ABI, `@draft`-sibling, and address-taken entry points plus writes (including `mut`/`out` call arguments) and returns, with proof-gated elision for verified private helpers; fixed `%req_ok` missing-terminator block split bug; propagated verified (non-`extern`, non-`@draft`) callee return and `mut`/`out` refinement guarantees in `contract_check.c` and `vir.c`. Bumped checker version `21u -> 22u`. |
| `9fbf4de` | Gap 5b | Added `lean_dx_all_bound` in `src/verify/lean_export.c` after `vir-phase2` exposed that `mut`-parameter `post(st)` in `@ensures_ok`/`@ensures_err` emitted an unbound Lean identifier (`post_st`); now fails closed instead of emitting ill-typed Lean 4. |

---

## 2. Final Verification Results

### Run at `12fce86` (full sweep prior to `9fbf4de` `lean_export.c` fix)
- **Build (`cmake --build build-cmake -j`):** 0 compiler warnings (57/57 targets after `WKY_MIR_CHECKER_VERSION` bump to `22u`).
- **CTest (`ctest --test-dir build-cmake --output-on-failure --parallel 2`):** **33/34 PASSED** (`280.82s` real):
  - `phase2-foundations`: `69.97s` PASS
  - `phase3-dx`: `3.80s` PASS (includes live compiled refinement pass/trap/elision/`@draft`-isolation/C-caller checks at `-O0`/`-O3`)
  - `contract-soundness`: `13.10s` PASS
  - `phase3-workflow`: `7.05s` PASS
  - `phase3-stack`: `41.63s` PASS
  - `phase4-concurrency`: `7.29s` PASS
  - `latency-gate`: `47.36s` PASS (under parallel load)
  - `trap-elision`: `3.06s` PASS, `anti-gaming`: `2.19s` PASS, `mir-core`: `0.21s` PASS, `vir-manifest`: `0.20s` PASS, `mir-default`: `0.50s` PASS, `mir-codegen`: `13.69s` PASS, `stdlib-section5`: `4.44s` PASS, `stdlib-collections`: `2.75s` PASS, `source-layout`: `0.07s` PASS
  - `unit`: `206.56s` PASS
  - `vir-phase2`: FAILED at line 499 (`oc_base.wky` emitted unbound `post_st` instead of failing closed — fixed in `9fbf4de`).
- **Soundness suite (`python3 scripts/test.py --still build-cmake/still --strict --filter soundness/`):** **87/87 PASS** (`O0`/`O2`/`O3`).
- **Pin integrity (`python3 scripts/ci/verify_pins.py --strict`):** **PASS** (`lock=1647854c2aed532c...`, `env_audit=af6ca717009c68cf...`, `cpc=verified (35 files, tree=1ec032a5f706e5a1...)`, `con_agua=verified (commit=d86aeec2ac66, checker.s=3fcc1c3d1eb6c37a...)`, `codeowners=locked`).

### Targeted re-run at `9fbf4de` (after `src/verify/lean_export.c` fix)
- **Build (`cmake --build build-cmake -j`):** 0 compiler warnings (2/2 targets).
- **CTest (`-R "^(vir-phase2|phase2-foundations|phase3-workflow|phase3-stack|diagnostics)$"`):** **5/5 PASSED** (`138.74s` real):
  - `vir-phase2`: `21.70s` PASS
  - `phase2-foundations`: `67.20s` PASS
  - `phase3-workflow`: `6.87s` PASS
  - `phase3-stack`: `39.98s` PASS
  - `diagnostics`: `2.98s` PASS
- Not re-run after `9fbf4de`: the other 29 CTest suites, `soundness/`, and `verify_pins.py --strict` (only `src/verify/lean_export.c` changed between `12fce86` and `9fbf4de`).

### Phase 2 Exit Examples
- **`bsearch4` (`[4]i32`, iterative `while (lo < hi)` loop):** PASS (**35 certified obligations** via `cvc5 1.5.0 CPC + Ethos 0.3.0`).
- **`sort4_perm` (`mut i32` 4-element sorting network):** PASS (full sortedness + 24-way permutation bijection via `cvc5 1.5.0 CPC + Ethos 0.3.0`).
- **`bsearch8` / `sort4` / `sort4_wrapper` / `write_at`:** verified via `QF_BV` fixed-array scalarization (`160649e`, `phase2-foundations`).
- **`nested_mul` (`--vir-check --vir-math-int`, `QF_NIA`):** PASS (`0.67s`, `cvc5 CPC + Ethos`).
- **Mathematical specification arithmetic (`--vir-check --vir-math-int`):** `QF_LIA` (`add_mi`, `mid_mi`) and `QF_NIA` (`nested_mul`) PASS; unguarded overflow rejected.

### Generic Library Inventory
- `lib/std/algo.wky`: `verified=0, generic_func_templates=20, generic_struct_templates=1, incomplete_generic_coverage=true` (recorded at `1e10c64`).
- `lib/std/vec.wky`: `verified=0, generic_func_templates=2, generic_struct_templates=0, incomplete_generic_coverage=true` (recorded at `1e10c64`).

---

## 3. Remaining Limitations & Unverified Items (Honest Accounting)

1. **`Vir` vs `contract_check.c` remaining differences (no silent fallback):**
   - `contract_check.c` remains in place until full `Vir` parity is demonstrated across all constructs (e.g., `MIR_TY_RESULT` temporaries in `@strong_fault_rollback`, VC shard caching, and arbitrary non-scalar/unbounded constructs).
   - Fixed-array scalarization caps at `VIR_SCALAR_ARR_MAX = 16` elements (`160649e`); larger arrays are not scalarized into `QF_BV`.
   - `Vir` models floats as opaque `BV` (matching `contract_check.c`) and rejects unmodeled `float <-> int` conversions fail-closed because `Ethos 0.3.0`'s `Cpc.eo` lexer fails on `QF_FP` (`(_ FloatingPoint 8 24)`).
   - `Vir` canonical `for`-loop synthesis is restricted to compiler-emitted `for` loops carrying `MIR_OP_LOOP_INDEX`; unannotated `while` loops still require explicit `@invariant(...)`.
2. **Remaining `cvc5 1.5.0 CPC` / `Ethos 0.3.0` proof-production limits (improved with certified optimizations in [alethe_carcara.c](file:///Users/diz/projects/kawac/src/verify/alethe_carcara.c)):**
   - **Fixed (uncommitted, pending commit):** Dead-definition pruning, zero-TCB certified antisymmetry equality cuts (`Cut + Weakening`, 2-conjunct minimal proof), and a strict-allowlist exact total-bijection `QF_BV -> QF_LIA/QF_NIA` accelerator (with unsigned + centered `signed_mode` + canonical `mul-no-overflow` identity rewrite + `WKY_NO_BV_TO_INT=1` opt-out; `SAT` always confirmed on raw `QF_BV`):
     - `nested_mul` (`--vir-check` BV mode / `--strict-cert`): **`18.91s`/`18.94s` TIMEOUT → `0.84s`/`0.78s` PASS** (and **`2.23s`/`2.80s` PASS** even under `WKY_NO_BV_TO_INT=1` pure `QF_BV` + zero-TCB cuts).
     - `bsearch8` (`--vir-check` / `--strict-cert`): **`20.94s`/`25.11s` → `3.44s`/`4.27s` PASS** (`6.1×`/`5.9×` faster; standalone `ob50` `15.29s`/`21.8 MB` → `0.45s`/`1.32 MB`).
     - `mul_bound` (`u64 * u64`, `a, b <= 1000`): **`15.05s` TIMEOUT → `0.11s` PASS** (both `--vir-check` and `--strict-cert`).
     - Signed `i32`/`i64` multiply (`-100..100`, `INT_MIN * -1`, `INT_MAX * 2`): **`15.00s` TIMEOUT → `0.03s–0.15s` PASS**.
     - `sort4` (`mut [4]i32` sorting network): `7.79s`/`6.92s` → `7.77s`/`6.93s` PASS (comparison-only, unchanged).
   - **Still limited / honest TCB note:**
     - `mul_bound` (`u64 * u64` overflow) still hits 15s when `WKY_NO_BV_TO_INT=1` forces raw bit-blasted `QF_BV`.
     - The exact `QF_BV -> QF_LIA/QF_NIA` translator is in the same C encoding TCB as `mir_to_smt2` (strictly allowlisted, differential-fuzzed 150/150 unsigned + 150/150 signed against Z3 `QF_BV`; raw `QF_BV` + zero-TCB cuts remain selectable via `WKY_NO_BV_TO_INT=1`).
     - Queries outside the allowlist (bitwise ops, `bvsdiv`/`bvsrem`, arrays, UFs, or `_wky_`-prefixed symbols) fall back directly to raw `QF_BV` + zero-TCB antisymmetry cuts.
3. **`lean_export.c` scope:**
   - Supports scalar types and scalar `@ensures_ok` / `@ensures_err` as Lean 4 `Except <err> <ok>` predicates (`dececa7`).
   - Struct return/parameter types and contracts referencing unbound or `mut`/`out` `post(...)` / `old(...)` variables fail closed (`9fbf4de`).
4. **`spec fn` unfolding cap:**
   - Recursive `spec fn` unfolding requires `@fuel(N)` with constant-foldable `DX_ITE` guards and enforces a 4096-node expansion cap and loop ban (`4b3f0c0`).
5. **Platform-unverified items:**
   - `con-agua` Linux x86-64 ELF64 execution was not run on this macOS arm64 host (integrity checked by `verify_pins.py --strict`).
   - `lib/std/` expansion/migration remains deferred until after Phase 6 (`wky-vcc` disabled/unbuilt; LLVM 21.1.5 trusted).
