# Phase 7 Exit Report — Quantifiers, Diagnostics, and Standard Library Foundations

Date: 2026-12-26
Base commit: `923e091` (`Phase 6: structured concurrency`)

## Scope Implemented

### 1. Pre-Phase-7 Verifier & Diagnostic Additions
- **Bounded quantifiers (`forall` / `exists`):**
  - `include/still/delta_expr.h`, `src/verify/delta_expr/{parser_and_typecheck,smt_and_definedness}.c`, `src/verify/contract_check/{contract_check_internal.h,cache_io_and_subst,verify_func_body}.c`, `src/verify/lean_export.c`, `src/backend/mir_to_llvm/entry_wrappers.c`.
  - Parses `forall(i in lo..hi) body`, `forall(i in lo..=hi) body`, `exists(i in lo..hi) body`, and `exists(i in lo..=hi) body` with `dx_parse_cmp` body precedence so trailing `&&` conjuncts cannot be silently swallowed into vacuous quantifiers.
  - Lowers top-level/positive `forall` goals via Skolemization into quantifier-free `QF_AUFBV` obligations (compatible with both Z3 and `cvc5 1.5.0 CPC + Ethos 0.3.0`), and instantiates `forall` assumptions (in `requires`, `LOOP_ANNOTATED` invariants, and inferred single-block `LOOP_CANONICAL` prefix writes/copies) at Skolems, adjacent neighbors (`_sk +/- 1`), and touched/contract index terms.
  - Lowers `exists` assumptions via fresh witness Skolemization and `exists` goals via sound finite-witness disjunctions over endpoints, touched indices, and return values (failing closed with Lean fallback hint when no witness suffices).
  - Negated/disjunctive `forall` and non-top-level `exists` fail closed with Lean fallback hints.
  - Exports `forall`/`exists` directly to `∀`/`∃` in `lean_export.c`.
  - Also fixed struct return field tracking in `verify_func_body.c` (`MIR_TERM_RET` binds `return__<field>` / `ret__<field>`) so constructor postconditions like `ensures return.base_addr == base_addr && return.cursor == 0` are proved directly.
- **Concrete counterexample replay (`mir_interp`):**
  - `src/verify/contract_check/coverage_and_loops.c` replays scalar BV/bool solver counterexamples in `mir_interp_call(..., 50000, ...)` and prints `replayed counterexample: f(a, b) overflows` / `divides by zero` / `shifts out of range` / `-> rv`.
- **Vacuous `ensures` warning:**
  - `verify_func_body.c` emits a non-fatal warning on `stderr` when `@ensures(...)` / `@ensures_ok(...)` (outside `@lemma`/`proof fn`/`spec fn`) constrains neither `return`/`result`/unshadowed `ret` nor any post-state `mut`/`out` parameter (handling `ret` parameter shadowing via `dx_mentions_any_output_ex`).

### 2. Deferred Appendix C Specification Features (§7.2)
- **`seq<T>` ghost mathematical sequence type:**
  - Added `TYPE_SEQ` (`include/still/ast.h`, `src/frontend/parser/types.c`), `MIR_TY_SEQ` (`include/still/mir.h`, `src/mir/mir_core.c`, `src/mir/mir_build/scopes_and_locals.c`, `src/backend/mir_to_llvm/types_layout.c`), rejected in non-`spec fn`/non-`proof fn` runtime code in `src/mir/mir_verify/borrow_and_module.c`.
  - Added `DX_SORT_SEQ` and compositional quantifier-free `QF_AUFBV` encodings for `a.contents`, `s.len`, `s[i]`, `s.slice(lo, hi)` / `seq_slice`, `s1 ++ s2` / `seq_concat`, `seq_push`, `seq_empty`, and `s1 == s2` (expanded to `len` equality + `DX_FORALL` so both Z3 and `cvc5 CPC + Ethos` discharge it).
  - Fixed `functions.c` `parser_capture_bare_clause` spacing so bare `++` concatenations are preserved intact.
  - Added `List <T>` mappings in `src/verify/lean_export.c`.
- **Recursive `spec fn` slice/fuel support:**
  - Added `MIR_OP_SLICE_LEN` handling in `src/verify/delta_expr/sorts_and_lexer.c`.
  - Verified recursive `spec fn` unfolding (`@fuel(6) sum_to(5) == 15`) and fail-closed rejection on fuel exhaustion (`@fuel(2)`).

### 3. Standard Library Layering (`lib/core/`, `lib/alloc/`, `lib/std/`)
- **`lib/core/` (zero heap, zero OS, `@noalloc`, verified free of `malloc`/`free`/`calloc`/`realloc`/`fopen`/`fread`/`fwrite` via `nm -u`):**
  - `lib/core/proof.wky` — erased `spec fn` and `@lemma_version("1.0.0")` lemmas (`min`/`max`, commutative checked add, power-of-two `u64` `ceil_div`, `u32` div/mod identity, shift `ceil_div`, alignment pad bound, cursor capacity preservation, prefix/suffix disjointness, transitivity, range shift).
  - `lib/core/bits.wky` — `is_power_of_two_u32/u64`, `rotl/rotr32/64`, `bswap32/64`, `popcount_u32/u64`, `clz_u32/u64`, `ctz_u32/u64`, `next_power_of_two_u64` (returns `0` on overflow).
  - `lib/core/numeric.wky` — `NumericErr`, checked `add`/`sub`/`mul`/`byte_count`/`neg`/`abs`/`div`, `ceil_div_u64`, modular overflow-free `align_padding_u64` & `align_up_u64`, `gcd_u64`, `lcm_u64`, 128-bit restoring-division `mul_div_u64`, overflow-free `isqrt_u64`, `min_u64`/`max_u64`.
  - `lib/core/mem.wky` — `MemErr`, disjoint `mem_copy`, overlap-safe snapshot-semantics `mem_move`, `mem_fill`, `mem_zero`, `mem_eq`, `mem_cmp`, `mem_find_byte`.
  - `lib/core/cursor.wky` — `CursorErr`, `CursorSpan`, `FixedCursor` implementing Appendix G.4 checked alignment arithmetic (`base_addr` modular padding, empty slice, exact fit, 1-byte shortage leaving cursor unchanged, `count * elem_size` overflow rejection, invalid alignment rejection).
  - `lib/core/fmt.wky` — `FmtErr`, `FmtOutcome`, `FmtWriter`, `fmt_format_window`, `fmt_format_into` (`{u}`, `{x}`, `{d}` incl. `INT64_MIN`, `{b}`, `{s}`, `{{`/`}}`), reporting exact written prefix and `required` length on short buffers and `InvalidFormat` on bad specifiers.
  - `lib/core/testing.wky` — deterministic `TestRng` (Xorshift64, zero overflow traps), `FaultScript`, and `shrink_u64` binary-halving minimizer.
- **`lib/alloc/` (explicit caller-chosen allocation, move-only `unique struct` owners; legacy built-in `arena` remains rejected):**
  - `lib/alloc/allocator.wky` — `AllocErr`, `AllocStats`, `AllocHandle`, `CountingFailAdapter`, `HeapProvider`, `FixedBufProvider`, generation-checked `PoolProvider`, and `DebugAdapter` (leak/double-free/layout-mismatch detection).
  - `lib/alloc/arena.wky` — `ArenaBuf` (`arena_from_buffer`, zero heap spill, live-client reset guard, generation bump), `ArenaBufPair` (`arena_buf_split`/`arena_buf_reclaim_split` for disjoint scoped cross-task borrowing), and `ArenaGrow` (`arena_new_heap`, up to 64 stable inline-tracked blocks, hard limit enforced before requesting new blocks, capped geometric growth, non-relocating growth preserving prior live blocks, `arena_grow_reset` reusing blocks, `arena_grow_reset_free_all`, `arena_grow_destroy`).
  - `src/verify/concurrency_check/lock_hierarchy.c` — enforces parent-vs-active-child task borrow conflict rejection before scope join (prevents resetting/mutating/reading a borrowed arena while a spawned task is still active).
  - `lib/alloc/vec_buf.wky` — `AllocByteVec` and generic `AllocVec(T)` (`AllocVec(T).new`, `alloc_vec_reserve`, `alloc_vec_push`, `alloc_vec_append`, `alloc_vec_get`, `alloc_vec_set`, `alloc_vec_pop`, `alloc_vec_destroy`) with fault-injectable `CountingFailAdapter` accounting preserving old prefix and ownership on failed growth.
  - `lib/alloc/fmt_alloc.wky` — `fmt_format_in` (streaming arbitrary lengths in 256-byte chunks via `core.fmt.fmt_format_window`) and default-heap `fmt_format` wrapper.
- **`lib/std/` backward-compatible extensions:**
  - `lib/std/algo.wky` — added `AlgoErr`, `std_algo_is_sorted`/`_by`, `std_algo_binary_search`/`_by`, and `@noalloc` `std_algo_mergesort_with_scratch`/`_by`.
  - `lib/std/text.wky` — added `@noalloc` `utf8_codepoint_count_bytes`, `utf8_is_char_boundary`, `utf8_slice_checked`, and `utf8_concat_into`.
- `CMakeLists.txt` installs `lib/core/*.wky` and `lib/alloc/*.wky` and registers `quantifiers-and-diag` and `phase7-stdlib` in CTest.

## Real Bugs Found & Fixed During Implementation
1. `mul_div_u64` in `lib/core/numeric.wky` trapped on underflow when `rem_carry == true` (`2^64 + rem - d` with `rem < d`); fixed to `(UINT64_MAX - (d - rem)) + 1`.
2. `dx_walk_definedness` recursed into `DX_FORALL`/`DX_EXISTS` bodies before skipping quantifier nodes, leaking unbound `v_i` into SMT definedness queries; moved the early return to the top of `dx_walk_definedness`.
3. `verify_func_body.c` skipped collecting `idx_terms` when `@no_abort` was absent, preventing `requires forall(...)` from instantiating at touched array indices in non-`@no_abort` functions.
4. `verify_func_body.c` emitted small-array prefix assertions before `(define-fun _lpfxN ...)`; buffered them into `small_pfx_asserts` emitted immediately after the definition.
5. `dx_parse_primary` originally returned early on `forall` using `dx_parse_or`, which could swallow trailing `&&` conjuncts into vacuous quantifiers, and returned early on `seq_empty`/`seq_push`/`seq_concat`/`seq_slice` without parsing postfix `.len`/`.slice`/`[i]`.

## Benchmark (`-O3`, macOS ARM64, 20,000 jobs x 4 x 64-byte requests)
Measured via `scripts/test_phase7_stdlib.py` (`phase7_bench`, `checksum=20480000`, `bin_bytes=53696`):

| Strategy | Time (us) | Heap Alloc Calls | Peak Reserved (bytes) | Retained Blocks |
|---|---:|---:|---:|---:|
| Direct `HeapProvider` | 2198 | 80000 | — | — |
| Fixed-buffer `ArenaBuf` | 646 | 0 | 512 | inline |
| Fresh `ArenaGrow` per job | 5376 | 20000 | 512 | 0 |
| Reused `ArenaGrow` (`reset`) | 749 | 1 | 512 | 1 |

## Known Limits / Not Yet Verified
- Full 64-bit arbitrary nonlinear `((num - 1) / den) * den + ((num - 1) % den) == num - 1` times out in Z3 `QF_BV` and is restricted in `lib/core/proof.wky` to power-of-two `u64` `den <= 4096` and `u32` `den <= 16, num <= 65536`; unrestricted proofs belong in Lean.
- `ArenaGrow` tracks up to 64 stable blocks inline without a linked heap header allocation; `PoolProvider` tracks up to 64 slots inline and `DebugAdapter` up to 128 live records inline.
- `ArenaGrow` and `HeapProvider` currently cap `align <= 16` against standard `malloc`; aligned platform allocation (`posix_memalign`/`aligned_alloc`) is not yet wired.
- `std.testing` `shrink_u64` uses explicit `callback<bool, u64>`.
- `AllocVec(T)` targets copyable/trivially-relocatable element types (no destructor invocation per element on overwrite/destroy).
- `seq !=` on `ensures` succeeds when length differs or a touched index/endpoint witnesses an element difference; arbitrary unhinted existential witnesses belong in Lean.
## Verification Summary
- Build: `cmake --build build-cmake -j 8` — 0 warnings across `still`, `mir_core_test`, and `vir_manifest_test`.
- CTest (sequential, `-j 1`): 22/22 passed in 177.06s (`mir-core` 0.26s, `vir-manifest` 0.22s, `vir-phase2` 7.69s, `phase2-foundations` 34.56s, `phase3-workflow` 3.07s, `phase3-dx` 5.38s, `mir-codegen` 18.04s, `mir-default` 0.57s, `anti-gaming` 2.08s, `phase2-gates` 0.72s, `phase3-stack` 40.97s, `phase4-concurrency` 7.23s, `phase4-proofs` 21.04s, `phase5-release` 1.99s, `phase6-concurrency` 1.51s, `pre-phase6-fixes` 13.70s, `quantifiers-and-diag` 0.98s, `phase7-stdlib` 2.04s, `trap-elision` 2.63s, `contract-soundness` 9.43s, `diagnostics` 2.87s, `source-layout` 0.08s).
- `PATH="$PWD/build-cmake:$PATH" bash reproduce.sh` — 5/5 expected outcomes (item 1 now also reports `replayed counterexample: g(4294967295) -> 4294967295`).
- All 16 library modules under `lib/core/`, `lib/alloc/`, and `lib/std/` pass `still --verify-contracts --no-vc-cache --check`.
- Full `unit` suite passed (`178.84s`), along with `mir-core` (`0.26s`), `vir-manifest` (`0.23s`), `phase4-concurrency` (`6.63s`), `phase6-concurrency` (`1.35s`), `quantifiers-and-diag` (`0.96s`), `phase7-stdlib` (`2.67s`, including live TSan cross-task arena borrowing, `AllocVec(u32)`/`AllocVec(u64)`, and `seq !=` checks), and `source-layout` (`0.06s`).
- Note: `seq !=` expands equisatisfiably to `s1.len != s2.len || exists(_sqe in 0..s1.len) s1[_sqe] != s2[_sqe]` across both `requires` (Skolemized OR/exists assumption) and `ensures` (finite-witness disjunction).
