# Phase 2 / Phase 3 Exit-Gate Audit

- **HEAD (before this report):** `1e10c64` (`main`, **no push performed**)
- **`WKY_MIR_CHECKER_VERSION`:** `17u`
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

---

## 2. Final Verification Results (Fresh Run at `1e10c64`)

- **Build (`cmake --build build-cmake -j`):** 0 compiler warnings (`ninja: no work to do` after clean 73-target rebuild during Priority 4.6).
- **CTest (`ctest --test-dir build-cmake --output-on-failure --parallel 2`):** **34/34 PASSED** (`201.96s` real):
  - `phase2-foundations`: `25.96s`
  - `vir-phase2`: `20.00s` (includes live Lean 4.37.0 `SoundnessM0`, `SoundnessM1`, `SoundnessM2` standard 3-axiom audits)
  - `contract-soundness`: `13.06s` (live `cvc5 1.5.0 CPC + Ethos 0.3.0`; no recurrence of earlier transient `post_ok.wky` `rc=44`)
  - `phase3-workflow`: `7.22s`
  - `phase3-dx`: `0.80s`
  - `phase3-stack`: `41.03s`
  - `phase4-concurrency`: `7.06s`
  - `latency-gate`: `45.03s` (under parallel load)
  - `mir-core`: `0.19s`, `vir-manifest`: `0.19s`, `anti-gaming`: `2.15s`, `trap-elision`: `3.07s`
  - `unit`: `174.16s`
  - Remaining 21 suites: all PASS (`source-layout` `0.06s`, `mir-default` `0.50s`, `mir-codegen` `11.99s`, `stdlib-section5` `3.93s`, `stdlib-collections` `4.44s`, etc.).
- **Soundness suite (`python3 scripts/test.py --still build-cmake/still --strict --filter soundness/`):** **87/87 PASS** (`O0`/`O2`/`O3`).
- **Pin integrity (`python3 scripts/ci/verify_pins.py --strict`):** **PASS** (`cpc=verified (35 files, tree=1ec032a5f706e5a1...)`, `con_agua=verified (commit=d86aeec2ac66)`).

### Phase 2 Exit Examples (Live `cvc5 1.5.0 CPC + Ethos 0.3.0`)
- **`bsearch4` (`[4]i32`, iterative `while (lo < hi)` loop):** PASS (**35 certified obligations**, `11.45s` standalone), verifying loop invariant init/preservation, `hi - lo` termination, overflow-free midpoint, in-bounds `a[mid]`, found hit, and complete absence on return `4`. Buggy `return mid + 1` refuted as `[false_claim]`.
- **`sort4_perm` (`mut i32` 4-element sorting network):** PASS (**`1.64s`** standalone), proving full sortedness and the exact 24-way bijection permutation against entry values. Duplicate-overwrite cheat (`o0=o1=o2=o3=a0`) refuted as `[false_claim]`.
- **Mathematical specification arithmetic (`--vir-check --vir-math-int`, `QF_LIA`):** PASS for guarded `u32` addition (`add_mi`) and `u64` midpoint (`mid_mi`); unguarded `u32` overflow rejected (`ovf_mi`).

### Generic Library Inventory (Verified Live)
- `lib/std/algo.wky`: `verified=0, generic_func_templates=20, generic_struct_templates=1, incomplete_generic_coverage=true`.
- `lib/std/vec.wky`: `verified=0, generic_func_templates=2, generic_struct_templates=0, incomplete_generic_coverage=true`.

---

## 3. Remaining Limitations & Unverified Items (Honest Accounting)

1. **`Vir` vs `contract_check.c` parity gaps (no silent fallback):**
   - `contract_check.c` does not model `QF_ABV` arrays (arrays are verified in `Vir`).
   - `Vir` does not yet cover floating-point (`FPA`), `struct @inv`, `unique_mod`, multi-field `@strong_fault_rollback`, `ghost` `proof fn` calls, refinement predicates, automatic loop-accumulator inference, or VC shard caching.
   - `contract_check.c` remains in place until full `Vir` parity is demonstrated.
2. **15s `cvc5 1.5.0 CPC` / `Ethos 0.3.0` proof-production limits (fail-closed `[solver_limit]`):**
   - `nested_mul` (nonlinear 32-bit `bvmul`): Z3 passes; `Ethos` hits 15s limit under `--strict-cert`.
   - `bsearch8` (`[8]i32` with 64-bit indices + 8-element invariant): `cvc5` solves `inv_preserve`, `Ethos` hits 15s limit.
   - `sort3_arr` / `sort4_arr` (`mut [N]i32` with chained `store`/`select`): `cvc5` decision mode returns `unsat` in `0.01s` (and refutes `sort4_bad_dup` in `6.19s`), while `cvc5 --produce-proofs --proof-format-mode=cpc` times out at 15s on McCarthy read-over-write chains.
3. **`lean_export.c` outcome clauses:**
   - `@ensures_ok` / `@ensures_err` remain explicitly rejected fail-closed in `--emit-lean-challenge` (tested in `phase2-foundations`).
4. **Refinement types runtime checks:**
   - `type Price = u64 where it > 0;` is enforced statically under `--verify-contracts` / `--verify-all` (init, assign, call arg, return, arithmetic base-type decay, VC cache invalidation); unverified builds do not emit runtime refinement checks yet.
5. **Loop-accumulator inference scope:**
   - Covers canonical `for (i = lo; i < hi; i += 1)` loops with a single straight-line body block targeting `step_bb`, constant step `1`, and matching integer width/signedness.
6. **`spec fn` contract calls:**
   - `spec fn` is enforced pure/total/noalloc/erased and rejected from runtime calls, while `proof fn` lemmas are directly callable via `ghost lemma(...);` in `contract_check.c`. General `DX_CALL` invocation of arbitrary `spec fn`s inside contract expressions is not yet implemented.
7. **Platform-unverified items:**
   - `con-agua` Linux x86-64 ELF64 execution was not executed on this macOS arm64 host (integrity checked by `verify_pins.py --strict`).
   - Full `lib/std/` migration remains deferred per instructions (`fs.wky:95`, `text.wky:186`, `math.wky:116` remain flagged under `--verify-all`).
