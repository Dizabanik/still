# Phase 5 Exit Report — Production Builds and Large Teams

Date: 2026-12-25  
Branch: `main` (built on Phase 4 commit `348d2d2`, Phase 5 changes uncommitted, not pushed)  
`WKY_MIR_CHECKER_VERSION`: `24u`  
`WKY_SEMANTIC_EDITION`: `"2026.1"`

## 1. Summary of Changes

### 1.1 Modular Verification & Untrusted VC Cache Hardening (`5.1`)
- [`include/still/mir.h`](../../include/still/mir.h): bumped `WKY_MIR_CHECKER_VERSION` to `24u`, added `WKY_SEMANTIC_EDITION` (`"2026.1"`), `MirModule.release_mode`, `MirModule.target_abi`, and `MirFunc.proof_digest[65]`.
- [`src/verify/contract_check/loop_contracts_and_cache.c`](../../src/verify/contract_check/loop_contracts_and_cache.c): upgraded cache key to `wky_vc_key v4` and added `vc_host_abi_id(mod)`. Keys now bind `checker_ver`, `edition`, `abi`, `mode`, `solver`, `draft`, `verify_all`, `strict_cert`, `forbid_entry_traps`, `package_name`, `is_spec_package`, `is_proof_only`, `eff_no_abort`, `eff_total`, `in_rec`, `bounds_mode`, transitive `fn_taint`, transitive `fn_eff`, `cpc_sig`, and `cpc_tree`.
- [`src/verify/contract_check/cache_io_and_subst.c`](../../src/verify/contract_check/cache_io_and_subst.c): upgraded shard schema to `wky_vc_shard v4` and validated `edition`, `abi`, `draft`, `verify_all`, `fn_taint`, `fn_eff`, and `cpc_sig` alongside MAC, `mode`, `checker_ver`, `cpc_tree`, `func`, `total_insts`, and `proof_digest` (failing closed on corrupt, swapped, or legacy `v3` shards).
- [`src/verify/contract_check/module_verify.c`](../../src/verify/contract_check/module_verify.c): unconditionally disables cache reads and writes whenever `mod->strict_cert || mod->release_mode`, regardless of CLI cache flags or `WKY_VC_CACHE_DIR`; records `proof_digest` onto `MirFunc.proof_digest` for manifest binding.

### 1.2 API Compatibility Checking (`5.2`)
- [`src/verify/delta_check.c`](../../src/verify/delta_check.c): added detection for newly introduced error/fault return paths (`!delta_func_may_fault(old_f) && delta_func_may_fault(new_f)`) and parameter access/aliasing mode changes (`old_f->params[i].mode != new_f->params[i].mode`).
- [`src/driver/main/driver_main.c`](../../src/driver/main/driver_main.c): distinguishes `WKY_DELTA_ESCALATE_AUDIT` / `WKY_DELTA_SOLVER_ERROR` as `[unknown_compatibility]` (requiring manual compatibility review, non-zero exit) instead of conflating them with `[breaking_delta]`.

### 1.3 Unified `--release` Mode, Policy Enforcement & Artifact-Bound Manifest (`5.2`)
- [`include/still/release_manifest.h`](../../include/still/release_manifest.h), [`src/verify/release_manifest.c`](../../src/verify/release_manifest.c), [`src/sources.list`](../../src/sources.list):
  - Added TOML-style policy loader (`wky_release_policy_load`) supporting `owner`, `max_stack_bytes`, `allow_effects`, `allow_trusted_extern`, `approved_externs`, `allow_unsafe`, `allow_abort_on_oom`, `allow_draft`, `allow_asm_verified`, and `forbid_incomplete_generics` (fail-closed on unknown keys or malformed values).
  - Added `wky_release_enforce_and_emit` to enforce mandatory release invariants (`--draft` forbidden, `--bounds-check=never` forbidden, VC cache disabled, no failed/unsupported/unresolved properties, verified `no_abort` and `total` unless `@partial`, transitive taint/effect/stack/extern/generic checks) and emit canonical JSON (`wky_release_manifest_v1`) bound to `artifact_sha256`, `source_sha256` (expanded source hash matching `WkyEmitOpts.source_hash_hex`), `mir_sha256`, `policy.sha256`, `cpc_sig_sha256`, `cpc_tree_sha256`, `trust_ledger`, `coverage`, `cache_stats`, and per-function `proof_identities`.
- [`src/driver/main/main_internal.h`](../../src/driver/main/main_internal.h), [`src/driver/main/cli_helpers.c`](../../src/driver/main/cli_helpers.c), [`src/driver/main/driver_main.c`](../../src/driver/main/driver_main.c): wired `--release`, `--release-policy <toml>`, and `--emit-release-manifest <json>` across standalone `--emit-mir-obj`, `--check`, artifact-only, and linked-executable exit paths; unlinks unapproved `--release` outputs on policy failure.

### 1.4 Automated Phase 5 Test Suite
- Added [`scripts/test_phase5_release.py`](../../scripts/test_phase5_release.py) and registered CTest target `phase5-release` in [`CMakeLists.txt`](../../CMakeLists.txt).

## 2. Verification Results (Actually Run)

- **Build (`cmake --build build-cmake -j`):** 115/115 rebuilt targets compiled with **0 compiler warnings** (including `-Wall -Wextra -Werror` under ASan+UBSan on `mir_core_test` and `vir_manifest_test`).
- **CTest (36/36 passed):**
  - Full parallel run: **35/36 passed** in 212.62s; the sole failure was a syntax typo in the newly added generic fixture inside `test_phase5_release.py` (`pub fn T id<T>` instead of Whisky's `struct Box(T)` syntax).
  - After updating that fixture syntax, `phase5-release` passed in **1.79s**:
    - VC cache `v4`: private-body refactor kept caller cached (`1h/1m`), transitive `@effects(stdout)` change invalidated caller (`0h/2m`), swapped shard failed closed, legacy `v3` shard failed closed, draft shards isolated from non-draft verification.
    - API compatibility: rejected stronger `@requires`, newly introduced `Err(1)` fault return, parameter access-mode widening (`copy -> mut`), loosened `@max_stack`, new transitive `extern`/unsafe dependency, and escalated oversized delta expressions as `[unknown_compatibility]`.
    - `--release` + `--release-policy` + `--emit-release-manifest`: verified live `cvc5 1.5.0 CPC + Ethos 0.3.0` + `--verify-all` + `--check-concurrency` + `--asm-gate` + `--forbid-entry-traps` + zero VC cache reads/writes; confirmed `artifact_sha256` binds both `--emit-mir-obj` and linked executable outputs; confirmed clean release and poisoned-`WKY_VC_CACHE_DIR` release produce identical `source_sha256`, `mir_sha256`, `artifact_sha256`, `coverage`, `trust_ledger`, and `proof_identities`; rejected `--draft`, `--bounds-check=never`, unknown policy keys, unguarded `pub` `@requires` entry trap (`__wky_precond_trap`), `@draft`, unlisted `extern fn`, `@max_stack` budget violation (and deleted unapproved `.o`), `@effects(alloc)` violation, and incomplete generic coverage.
  - Other 35/35 suite timings on the exact same `build-cmake/still`:
    - `unit` 182.87s, `phase3-stack` 43.05s, `latency-gate` 39.85s, `phase4-proofs` 27.50s, `phase2-foundations` 26.30s, `structs-and-impls` 13.98s, `mir-codegen` 11.99s, `contract-soundness` 10.95s, `c-struct-layout` 9.01s, `vir-phase2` 7.41s, `phase4-concurrency` 7.22s, `tooling` 5.94s, `phase3-dx` 5.40s, `diagnostics` 4.26s, `c-callbacks` 3.84s, `stdlib-collections` 3.75s, `stdlib-section5` 3.45s, `phase3-workflow` 3.14s, `trap-elision` 2.75s, `anti-gaming` 2.55s, `reproducible-build` 2.04s, `optimization-report` 1.02s, `branding` 0.95s, `phase2-gates` 0.79s, `mir-default` 0.53s, `vir-manifest` 0.45s, `mir-frontend` 0.33s, `smoke` 0.32s, `part1-adversarial` 0.30s, `harness` 0.25s, `mir-core` 0.21s, `compiler-arena` 0.08s, `check-mode` 0.08s, `source-layout` 0.08s, `print-runtime` 0.07s.
- **Soundness suite (`scripts/test.py --still build-cmake/still --strict --filter soundness/`):** **87/87 PASS**.
- **Pin integrity (`scripts/ci/verify_pins.py --strict`):** **PASS** (`cpc=verified (35 files)`, `con_agua=verified`, `codeowners=locked`).

## 3. Scope Boundaries & Honest Limitations

- **Untrusted cache replay vs. fresh verification:** `--strict-cert` and `--release` unconditionally bypass the VC cache (`vc_cache_used: false`) until independently checked proof-certificate replay exists; ordinary incremental `--verify-contracts` builds continue to use MAC-verified `wky_vc_shard v4` shards.
- **Verified releases by default:** `--release` is opt-in as an explicit CLI mode; unannotated default `still` builds continue to run `wky_mir` + safe runtime traps so ordinary development remains fast and ergonomic.
- **`source_sha256` semantics:** Records the SHA-256 of the expanded translation unit (`expanded` buffer matching `WkyEmitOpts.source_hash_hex`, covering transitive imports), not only the raw entry file bytes.
- **Cross-platform / Docker:** No Linux x86-64 Docker rebuild was needed for this pass because all changes are portable C11 + Python and verified natively on ARM64 macOS; `.github/workflows/l2-release-gate.yml` already runs `verify_pins.py --strict --require-con-agua`, `WKY_NO_VC_CACHE=1`, and `ctest` (which includes `phase5-release`).
- **Untouched files:** `ANTI_GAMING_RFC.md`, `WHISKY_PLAN.md`, and retired `src/backend/wky_vcc.c` remain untouched; nothing has been pushed.
