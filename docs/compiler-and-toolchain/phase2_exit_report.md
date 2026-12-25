# Phase 2 Exit Gate Report (`Vir`, Modular Proofs, Fallible Allocation, Ghost Erasure & D6 Outcome Clauses)

**Related docs:** [phase1_5_report.md](phase1_5_report.md), [d1-vir-experiment.md](d1-vir-experiment.md), [verification.md](verification.md).

## 1. Scope & Commits

| Commit | Summary |
|---|---|
| `9f609a1` | Phase 2.0: custom SSA `Vir` M0 core (`include/still/vir.h`, `src/verify/vir.c`), independent semantic obligation extractor & manifest validator (`vir_extract_expected_obligations`, `vir_validate_manifest`), Lean 4 `SoundnessM0.lean`, ASan+UBSan `tests/vir/test_vir_manifest.c`. |
| `9172661` | Phase 2.1: `--forbid-entry-traps` assembly gate, private linkage for `__wky_proven_*` entries, overflow-safe validator boundary tests. |
| `c985592` | Phase 2.2–2.4: `Vir` M1 extensions — direct `MIR_OP_CALL` (`@requires`, `mut`/`out` frame havoc, `old`/`post`/`ret`, direct/mutual recursion cycle detection, entry-snapshotted 66-bit BV / `Int` `@decreases`), natural loops (`@invariant`, `mod_locals` havoc, early `break` not inferring negated guard), `@strong_fault_rollback` `FAULT_RET`, ghost non-interference, Lean 4 `SoundnessM1.lean`. |
| `41b770d` | Phase 2.2/2.5: `Vir` M2 `QF_ABV` fixed-size scalar arrays (`[N]T`, `DX_INDEX`, `VIR_OB_BOUNDS`, `select`/`store`), array phi-merge & loop-havoc sort tracking, `MIR_OP_CALL` fail-closed guard on array args/returns, `@max_depth(K)` static call-chain depth check, §3.2 certified-unsat contradictory `@requires` check, Lean 4 `SoundnessM2.lean`. |
| `ad7e731` | Phase 2.5: hardened `@fallible_alloc` (`mir_verify.c`) rejecting direct/transitive `vec_push`, `shared`/`atomic_shared`, and unchecked `vec_reserve`; live `vec_try_reserve` OOM failure + `errdefer` cleanup test; recursive `@max_depth(1)` rejection in `asm_gate.c` (`-O0`) and `vir.c` (even tail-recursive). |
| Phase 2.6 (this commit) | Contextual `ghost` declarations (`ast.h`, `statements.c`, `mir_core.c`, `mir_build.c`) with `emitting_ghost` propagating `is_ghost` to every temporary/instruction for full LLVM IR erasure; complete ghost purity and non-interference enforcement in default `mir_verify.c`; D6 outcome clauses (`@ensures_ok`, `@ensures_err`) wired through parser, MIR, `mir_print.c`, `spec_binder.c`, and both `Vir` walkers. |

## 2. Mechanized Lean 4 Proof Milestones (`Lean 4.37.0`)

All three files compile with zero warnings and depend solely on `[propext, Classical.choice, Quot.sound]` (no `sorryAx`, no `ofReduceBool`):

- `lean/WhiskyVir/SoundnessM0.lean`: `m0_obligations_sound`, `execSeq_safe_no_trap_no_stuck`, and 5 manifest-tampering rejection theorems (`missing`, `wrong_pred`, `wrong_pc`, `duplicate`, `unapproved_assumption`).
- `lean/WhiskyVir/SoundnessM1.lean`: `while_loop_sound`, `break_does_not_imply_not_guard`, `rec_measure_terminates`, `ghost_erasure_sound`.
- `lean/WhiskyVir/SoundnessM2.lean`: `stack_push_preserves_prefix`, `corrupted_prefix_rejected`, `swap_sort_sound`, `overwrite_swap_rejected`, `bsearch_midpoint_in_bounds`.

## 3. Exit-Gate Evidence (Verified Live)

- **`vir-manifest` (ASan+UBSan):** semantic manifest validation covering missing obligations, substituted op/operands, wrong predicate, wrong path condition, state digest mismatch, stale MIR digest, unapproved assumptions, unannotated loop rejection, and ghost leak rejection.
- **`vir-phase2` (live `cvc5 1.5.0 CPC + Ethos 0.3.0`, `Cpc.eo` pinned):**
  - M0/M1: BV and `QF_LIA` arithmetic, direct calls with `old`/`post`/`ret`, nested loops, early `break` false post-loop claim rejected, recursive GCD with entry-snapshotted `@decreases`, `@strong_fault_rollback`, solver timeout remaining unresolved (`TIMEOUT_UNRESOLVED`).
  - M2 (`QF_ABV`): bounded stack push preserving prefix (`push_ok`) vs. corrupted prefix rejected (`push_bad`), 2-element sort swap ordering + permutation + frame (`sort_pair_ok`) vs. overwrite rejected (`sort_pair_bad`), binary search midpoint array lookup (`bs_probe`), out-of-bounds write rejected (`oob_bad`), `@max_depth(1)` rejected (`depth_bad`), contradictory `@requires(x > 10 && x < 5)` rejected as certified `unsat` (`vac_bad`).
  - Phase 2.6: `ghost` LLVM IR erasure (`with.overflow`/`wky_trap`/extra `alloca` absent), 6 ghost negative controls rejected (`leak_arith`, `leak_br`, `leak_ret`, `leak_call`, `impure`, `noncopy`), contextual variable name `ghost` preserved, and D6 `@ensures_ok` / `@ensures_err` verified (passing with `errdefer`, failing on violated `@ensures_err` and `@ensures_ok`).
- **`anti-gaming` (Phase 2.5):** rejects direct/transitive `vec_push`, `shared()`, and unchecked `vec_reserve` under `@fallible_alloc`; live `vec_try_reserve` OOM failure returns cleanly without trapping and runs `errdefer`; `-O0 --verify-contracts --asm-gate` and `--vir-check` reject recursive `@max_depth(1)`.
- **Regressions:** full `ctest` (31/31 suites), `tests/soundness/` (87/87 across `O0`/`O2`/`O3`), and `scripts/ci/verify_pins.py --strict` pass with 0 compiler warnings.

## 4. Open / Deferred Items (Honestly Recorded)

- **`Vir` subset boundary:** structs, slices, heap allocations, generics, closures, interfaces, and array arguments/returns in `MIR_OP_CALL` fail closed in `Vir` (scheduled for Phases 3–4).
- **Surface syntax migration:** `spec fn` / `proof fn` syntax, `@fuel`-bounded unfolding inside `Vir`, `result` alias for `ret`, keyword-free `requires`/`ensures`/`invariant`/`decreases`, and `delta_check.c` / `genesis_check.c` / `lean_export.c` lowering of `@ensures_ok` / `@ensures_err` remain deferred to Phase 3.3.
- **Call-site outcome clauses:** `MIR_OP_CALL` does not yet assume a callee's `@ensures_ok` or `@ensures_err` until `Result<T, E>` tag matching is modeled in `Vir` (fail-closed).
- **Per-instruction `VIR_OB_DEPTH` / target-wide stack accounting:** recursive `@max_depth(K)` enforces `K >= 2` and non-tail frame accounting in `asm_gate.c`, and acyclic depth in `vir.c`; indirect callbacks and host-OS thread budgets remain bounded via fail-closed rejection (`WKY_ASM_INDIRECT_CALL` / `WKY_ASM_DYNAMIC_ALLOCA`).
- **Environment:** `con-agua` Linux x86-64 verification is pinned and verified in `verify_pins.py --strict` but was not executed directly on macOS arm64.
- **Backend & VCC policy:** LLVM 21.1.5 remains the sole supported, trusted backend; `wky-vcc` remains retired/unbuilt.
- **Standard library & containers:** expansion deferred until after Phase 6.
