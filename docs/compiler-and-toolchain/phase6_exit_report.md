# Phase 6 Exit Report — Structured Concurrency

Date: 2026-12-25
Base commit: `ae5968b` (`Fix D2 runtime-guard wraparound, mut-call havoc, and close D3 with return`)

## Scope Implemented

1. **Structured task scopes & cooperative cancellation** (`src/runtime/wky_concurrency.{h,c}`, `include/still/ast.h`, `src/frontend/parser/statements.c`, `src/mir/mir_build/{lower_stmt,lower_expr,scopes_and_locals}.c`):
   - Contextual `tasks { go f(args...); ... }` and `parallel { f(args...); g(args...); }` blocks lower to `MIR_OP_TASK_SCOPE_BEGIN`, `MIR_OP_TASK_SPAWN`, and scope-exit `MIR_OP_TASK_SCOPE_JOIN` (emitted via `emit_defers_down_to` on normal exit, early return, `Err(...)`, and break/continue).
   - Detached `go` outside a structured `tasks`/`parallel` scope is rejected at MIR build time.
   - `WkyTaskScope` uses fallible allocation (`wky_floor_try_alloc`), optional `pthread_attr_setstacksize`, atomic `memory_order_seq_cst` cancellation (`cancel_check()`, `request_cancel(code)`), non-zero child return auto-cancellation, and mandatory `pthread_join` of every started OS thread.
   - `wky_chan_send_ctx` / `wky_chan_recv_ctx` integrate with `WkyTaskScope` to wake immediately with `WKY_CHAN_CANCELLED` without lost wakeups (cancel flag re-checked under `ch->mu`).
   - `freeze(x)` (`MIR_OP_FREEZE`) enforces `origin == empty` and `mir_type_is_send` (rejecting views, `Shared<T>`, and raw pointers transitively) and constructs an immutable `AtomicShared<T>` (`WkyAtomicArc`).
   - Mutex poisoning added to `WkyShardSlot` (`wky_shard_poison`, `wky_shard_is_poisoned`, checked in `wky_shard_lock`) and `WkyRtLockSlot` (`wky_rt_lock_poison`, `wky_rt_lock_acquire_checked`, trapping cleanly in `wky_rt_lock_acquire`).

2. **Concurrency verifier rules** (`src/verify/concurrency_check/{concurrency_check_internal.h,lock_hierarchy.c,sharded_verify.c}`):
   - Transitive `has_wait_op` tracking forbids channel/task/cancel ops while holding any lock.
   - Indirect callbacks (`MIR_OP_CALL_INDIRECT`) are forbidden while holding any lock.
   - Locked view tracking (`locked_loan_mask`) rejects releasing a lock while a derived borrow is live, returning a locked view, or escaping it via `thread_send`, global store, or `task_spawn`.
   - Structured task scope balance rejects unjoined scopes on exit, mismatched CFG scope depth, and overlapping `mut`/`mut` or `mut`/`read` arguments across sibling spawns (with per-block `(spawn_bb, spawn_ii)` tracking).
   - Blocking ops (`lock_acquire`, channel send/recv, task scopes) are rejected in explicit `@total` / `@boundary @total` functions (`MirAssurance.has_explicit_total`).
   - `SeqCst` default (`check_seqcst_policy`, executed after `check_sharded_func`): `Relaxed` is rejected everywhere; `Acquire`/`Release`/`AcqRel` are rejected outside `@progress(lock_free|wait_free)` so `@linearizable` alone cannot justify weak orders.

3. **Contract verifier interference soundness** (`src/verify/contract_check/{verify_func_body.c,coverage_and_loops.c}`, `docs/compiler-and-toolchain/coverage-matrix.md`):
   - `MIR_OP_LOCK_RELEASE` checks struct `@inv(...)` on shared `mut`/`out` params and globals before releasing.
   - All lock/atomic/channel/cancel/task synchronization points havoc shared `mut`/`out` params and globals (scalars, `tfields`, `sarrs`) to prevent stale facts from leaking across thread interference, then re-assume closed struct `@inv(...)` on the fresh post-sync state.
   - Updated `scripts/test_phase4.py`'s `wky_sharded_add` in `test_live_compiled_wky_tsan` to guard overflow inside the lock instead of assuming entry-state `bucket < 1e9` across concurrent threads.
   - All 7 new `MIR_OP_*` opcodes added to `k_mir_cov` and `coverage-matrix.md`.

4. **LLVM lowering** (`src/backend/mir_to_llvm/{types_layout.c,lower_func_body.c,mir_to_llvm_internal.h}`):
   - Lowered `MIR_OP_TASK_SCOPE_BEGIN`, `MIR_OP_TASK_SPAWN` (synthesizing internal trampoline thunks with `sanitize_thread` propagation when `--sanitize-thread` is active), `MIR_OP_TASK_SCOPE_JOIN`, `MIR_OP_CANCEL_CHECK`, `MIR_OP_REQUEST_CANCEL`, `MIR_OP_CHAN_RECV`, and `MIR_OP_FREEZE`.

## Known Limits / Follow-Ups
- `mir_interp.c` fails closed (`return 0`) on multi-threaded Phase 6 opcodes.
- `wky_rt_task_spawn` and `wky_rt_freeze_bytes` trap on OOM rather than returning typed `result<T, AllocError>` (awaiting Phase 7 allocator integration).
- Full `tasks` expression/result error propagation and `std.sync` / `std.thread` library APIs remain in Phase 10.
- Non-`@progress(lock_free|wait_free)` code is restricted to `SeqCst` atomics.
- Linux x86-64 Docker execution was not run in this step (live TSan runs executed on macOS ARM64 with Apple Clang 21).
- `src/verify/contract_check/` remains active because `--vir-check` does not yet cover globals, non-scalar locals (`vec`/`view`/nested structs), unannotated loops, caching, or trap-elision flags.
