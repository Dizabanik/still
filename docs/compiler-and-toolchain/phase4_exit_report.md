# Phase 4 Exit Report — MIR Proof Coverage and Reusable Lemmas

Date: 2026-12-25  
Branch: `main` (local commits up to `393e66d`, Phase 4 changes uncommitted, not pushed)  
`WKY_MIR_CHECKER_VERSION`: `23u`

## 1. Summary of Changes

### 1.1 Lean 4 Formal Soundness Model M3 & Reusable Lemma Library
- [`lean/lakefile.toml`](../../lean/lakefile.toml), [`lean/WhiskyVir.lean`](../../lean/WhiskyVir.lean), [`lean/WhiskyVir/SoundnessM3.lean`](../../lean/WhiskyVir/SoundnessM3.lean):
  - Extends `SoundnessM0..M2` through modular calls, ownership states, disjoint `mut`/`out` borrows, frame preservation, LIFO `defer`/`errdefer` cleanup, error rollback framing, proof/ghost erasure bisimulation, semantic manifest checks (`ObligationM3` binding `mirPath`, `outcome`, `frameSig`, `lemmaVer`), and `private_rep_change_preserves_client`.
  - Negative witness theorems cover aliased `mut` calls, moved locals, missing preconditions, clobbering outside the declared frame, unrolled-back error mutations, ghost leaks breaking erasure, missing call/cleanup obligations, right-`oid`-wrong-predicate, wrong `mirPath`, duplicate `oid`, unapproved assumptions, and incompatible lemma versions.
- [`lean/WhiskyProof.lean`](../../lean/WhiskyProof.lean) and `lean/WhiskyProof/`:
  - `Version.lean`: `LemmaVersion`, `isCompatible`, reflexivity/transitivity, major/minor compatibility theorems, unique `coreRegistry`.
  - `Arith.lean`: integer/range/midpoint/mod/mask lemmas plus kernel-checked `BitVec`↔`Nat`/`Int` bridge lemmas (`bv64_mul_le_bound`, `bv64_mul_no_ovf`, `bv32_add_no_ovf`, `bv32_sdiv_bounds`, `bv64_mask_pow2_lt`).
  - `Induction.lean`: `strong_ind_nat`, `lex_pair_wf`, `countdown_terminates`.
  - `Ownership.lean`: `move_disallows_second_move`, `drop_after_move_safe`, `drop_idempotent`, `reborrow_suspend_restore`, `active_mut_blocks_move`, `unique_owner_conserved`.
  - `Seq.lean`, `Map.lean`, `OrderPerm.lean`, `FoldsSums.lean`: sequence push/prefix/pop/update, finite map & set frame lemmas, `insertionSort_sorted_and_perm` / `insertionSort_count_eq` / `arrSwap_frame` / `bsearch_step_bounds`, and `seqSum`/`seqFold` permutation & bound lemmas.
  - Audited via `lake build WhiskyVir WhiskyProof` (0 warnings) and an `Environment` audit (`loadExts := false`) across **306 theorems**, using only `[Quot.sound, Classical.choice, propext]` with zero custom axioms, `sorryAx`, `ofReduceBool`, `trustCompiler`, `extern`, `initialize`, `csimp`, `IO`/`System`, `dbgTrace`, or non-`ctorIdx` `implemented_by`.

### 1.2 Erasable `@proof_only` Modules & `@lemma_version("MAJOR.MINOR.PATCH")`
- [`include/still/ast.h`](../../include/still/ast.h), [`include/still/mir.h`](../../include/still/mir.h), [`src/frontend/parser/functions.c`](../../src/frontend/parser/functions.c), [`src/frontend/parser/program.c`](../../src/frontend/parser/program.c), [`src/mir/mir_build/globals_and_funcs.c`](../../src/mir/mir_build/globals_and_funcs.c), [`src/mir/mir_print.c`](../../src/mir/mir_print.c).
- [`src/mir/mir_verify/borrow_and_module.c`](../../src/mir/mir_verify/borrow_and_module.c): restricts `@lemma_version` to `proof fn`, `spec fn`, or `@lemma`; forbids runtime/`extern` functions and module globals inside `@proof_only;` modules.
- [`src/backend/mir_to_llvm/module_link.c`](../../src/backend/mir_to_llvm/module_link.c): emits an empty verified LLVM module for `@proof_only;` (verified via `nm`: 0 runtime/exported/undefined symbols; only Mach-O's local `t ltmp0` section placeholder).
- [`src/verify/delta_check.c`](../../src/verify/delta_check.c): includes `@lemma_version` declarations in `--anchor-base`, rejects removed lemmas, dropped `@lemma_version`, and SemVer downgrades, permits breaking major bumps with a Delta Card, and enforces **unconditional** bidirectional equivalence of stated `@ensures` on same-major versioned lemmas.

### 1.3 Fixed-Size Scalar Array Fields Inside Structs & Manifest M3 Tests
- [`src/verify/delta_expr/smt_and_definedness.c`](../../src/verify/delta_expr/smt_and_definedness.c), [`src/verify/contract_check/contract_check_internal.h`](../../src/verify/contract_check/contract_check_internal.h), [`src/verify/contract_check/coverage_and_loops.c`](../../src/verify/contract_check/coverage_and_loops.c), [`src/verify/contract_check/cache_io_and_subst.c`](../../src/verify/contract_check/cache_io_and_subst.c), [`src/verify/contract_check/verify_func_body.c`](../../src/verify/contract_check/verify_func_body.c):
  - Tracks `s.items[i]`, `old(s).items[i]`, and `post(s).items[i]` in `contract_check`, including call-site argument/havoc propagation, loop substitutions, and element-by-element `@strong_fault_rollback`.
- [`tests/vir/test_vir_manifest.c`](../../tests/vir/test_vir_manifest.c):
  - Added `m3_tx` (`Pair` with `@inv(lo <= hi)`, direct `MIR_OP_CALL` to `pair_step` with `@requires(p.hi < 1000)`, `@strong_fault_rollback` `MIR_TERM_FAULT_RET`).
  - Verifies rejection of missing `VIR_OB_REQUIRES`, `VIR_OB_STRUCT_INV`, and `VIR_OB_FAULT_ENSURES`; exact-same-`oid` wrong predicate on all three; wrong `path_cond` on rollback; and stale `mir_sha256` on call precondition.

### 1.4 Real Verifier Bugs Found and Fixed While Running Phase 4 Fixtures
1. [`src/verify/delta_expr/parser_and_typecheck.c`](../../src/verify/delta_expr/parser_and_typecheck.c): `dx_parse_primary` did not accept trailing `.field` (and chained `[idx]`) immediately after `old(...)` / `post(...)` (e.g., `post(s).len`, `post(a).log[0]`). Fixed cleanly with matching `is_post` and `flat_sym` propagation.
2. [`src/verify/delta_expr/sorts_and_lexer.c`](../../src/verify/delta_expr/sorts_and_lexer.c): `MIR_OP_CAST` during `spec fn` unfolding rejected lossless non-negative `DX_INT` constant casts (`i32 7 -> u64 7` inside `stack_at`). Fixed to construct a fresh `DX_INT` with the target sort while rejecting negative-to-unsigned and overflowing constant casts.
3. [`src/verify/contract_check/verify_func_body.c`](../../src/verify/contract_check/verify_func_body.c): `MIR_OP_STORE` with `MIR_PROJ_FIELD` did not copy standalone `[N]T` (or `other.field`) `ScalarArr` element state into struct array fields during struct-literal initialization (`SmallMap { keys: {0, ...} }`). Fixed element-state propagation (and invalidation on unmodeled sources).
4. [`src/verify/delta_check.c`](../../src/verify/delta_check.c): same-major `@lemma_version` changes like `ensures a - b <= a` → `ensures true` (masked when `p_old => q_old`) or `ensures a - b <= a + 1` (wrapping at `UINT64_MAX`) bypassed `relax_outputs` equivalence. Fixed to check unconditional bidirectional equivalence (`q_new => q_old` and `q_old => q_new`) on same-major versioned lemmas.

### 1.5 Phase 4 Fixtures & Automated Suite
- Fixtures under `tests/lib/phase4_proof/` (placed under `tests/lib/` so `unit` and `harness` treat them as non-standalone fixtures per repo convention):
  - `stack_rep_a.wky`, `stack_rep_b.wky`, `stack_push_bad.wky`
  - `sort_multiset.wky`, `sort_overwrite_bad.wky`
  - `map_set_model.wky`, `map_clobber_bad.wky`
  - `account_rollback.wky`, `account_bad_err.wky`
  - `arith_lemmas.wky`
- Driver: [`scripts/test_phase4_proofs.py`](../../scripts/test_phase4_proofs.py), registered as CTest target `phase4-proofs` in [`CMakeLists.txt`](../../CMakeLists.txt).

## 2. Verification Results (Actually Run)

- **Build (`cmake --build build-cmake -j`):** 0 compiler warnings (including `-Wall -Wextra -Werror` under ASan+UBSan on `mir_core_test` and `vir_manifest_test`).
- **CTest suite (35/35 passed):**
  - First full run (`ctest --test-dir build-cmake --output-on-failure --parallel 2`): **32/35 passed** (215.26s); the only 3 failures were `phase4-proofs` (`d.safety.isUnsafe` API mismatch in `AuditPhase4.lean`), `unit` (10 failures solely from fixtures living outside `tests/lib/`), and `harness` (`test_no_orphan_compiler_tests` for the same path).
  - After moving fixtures to `tests/lib/phase4_proof/` and fixing `AuditPhase4.lean` to use `ci.isUnsafe` + full `getObjTagNat` check:
    - `phase4-proofs`: **Passed** (22.79s) — verified all 5 fixture groups under live `--verify-contracts --strict-cert --no-vc-cache` (`cvc5 1.5.0 CPC + Ethos 0.3.0`), compiled & executed pure-driver binaries (`10 42 2`, `-3 2 7 7`, `111 200`, `5 9`, `1 100 0 9 0 60 1 40`), confirmed all negative cases fail, verified `@proof_only` erasure (0 non-placeholder symbols) and `@lemma_version` SemVer delta checks, and audited **306 Lean theorems**.
    - `harness`: **Passed** (0.26s)
    - `unit`: **Passed** (120.22s; prior run printed `1107 PASS, 104 UNSUPPORTED` coroutine tests and 10 path-only failures before moving fixtures into `tests/lib/`)
  - Earlier 32/32 passing suite timings on the exact same `build-cmake/still`:
    - `phase2-foundations` 25.31s, `latency-gate` 39.86s, `phase3-dx` 5.43s, `phase3-stack` 42.43s, `contract-soundness` 10.52s, `structs-and-impls` 13.23s, `vir-phase2` 7.01s, `stdlib-collections` 3.40s, `mir-codegen` 12.21s, `phase4-concurrency` 7.00s, `c-struct-layout` 8.97s, `phase3-workflow` 3.09s, `c-callbacks` 3.82s, `stdlib-section5` 3.69s, `tooling` 6.03s, `trap-elision` 2.50s, `reproducible-build` 2.40s, `anti-gaming` 2.30s, `mir-default` 0.55s, `diagnostics` 3.04s, `optimization-report` 0.90s, `phase2-gates` 0.76s, `branding` 0.64s, `vir-manifest` 0.21s, `part1-adversarial` 0.28s, `smoke` 0.29s, `mir-frontend` 0.32s, `mir-core` 0.20s, `compiler-arena` 0.08s, `print-runtime` 0.08s, `check-mode` 0.08s, `source-layout` 0.08s.
- **Soundness suite (`scripts/test.py --still build-cmake/still --strict --filter soundness/`):** **87/87 PASS**.
- **Pin integrity (`scripts/ci/verify_pins.py --strict`):** **PASS** (`cpc=verified (35 files)`, `con_agua=verified`, `codeowners=locked`).

## 3. Scope Boundaries & Honest Limitations

- **`Vir` struct-array-field parity:** `vir_struct_info` currently accepts structs whose fields are scalars, and `Vir` supports standalone fixed-size scalar arrays (`[N]T`). Structs containing fixed-size array fields (e.g., `struct Stack { [8]i32 items; u64 len; }`, `SmallMap`, `Account`) are verified via `contract_check` (`--verify-contracts --strict-cert --no-vc-cache`, `cvc5 1.5.0 CPC + Ethos 0.3.0`), not yet `--vir-check`.
- **Cross-runtime Lean checker on `WhiskyVir`/`WhiskyProof`:** `WhiskyVir` and `WhiskyProof` were built and audited using Lean 4.37 (`lake build` + `Environment` audit with `loadExts := false`). `con-leche`, `con-ron`, and `con-agua` were not invoked directly on `WhiskyVir`/`WhiskyProof` exports during this pass (they continue to be exercised by `phase3-stack`).
- **`@inv` anti-newtype-laundering vs. internal struct swaps:** `delta_check.c` still flags any newly added refined struct (`@inv(...)`) in the same module (preserving the `ValidCap` regression test in `part1-adversarial`). Private representation swaps preserving the struct name and `@inv` (such as ascending `items[i]` vs. reversed `items[7 - i]` in `stack_rep_a.wky` / `stack_rep_b.wky`) pass both client verification and `--anchor-base`.
- **`std.proof` publication:** Deferred to Phase 7 per `WHISKY_PLAN.md`; `lib/std/` was not modified.
- **Untouched files:** `ANTI_GAMING_RFC.md`, `WHISKY_PLAN.md`, and retired `src/backend/wky_vcc.c` were left untouched; changes were not pushed.
