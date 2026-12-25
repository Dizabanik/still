# D1 Live Experiment: Custom SSA `Vir` vs. Why3 1.8.2

**Decision (finalized):** Adopt a small, solver-independent **custom SSA Verification IR (`Vir`)** as Whisky's sole production verification IR. Reuse the existing `cvc5` CPC + `Ethos 0.3.0` checker and Lean 4 proof infrastructure. Do **not** introduce Why3 as a permanent dependency, and do **not** maintain two production verification paths.

Related exit gate: [phase1_5_report.md](phase1_5_report.md).

---

## Arithmetic & Proof Policy Accompanying D1

- Use **mathematical integer (`Int` / `QF_LIA`) reasoning** wherever its correspondence with machine arithmetic is explicitly established (D2).
- Preserve explicit **overflow, underflow, range, division/remainder, shift-width, checked conversion, and machine-semantics obligations**.
- Retain **bit-vector (`QF_BV` / `QF_ABV`) reasoning** for bitwise operations, wrapping arithmetic, and low-level fixed-width proofs where bit-level semantics are primary.
- A solver timeout or `unknown` result remains **unresolved** (`TIMEOUT_UNRESOLVED` / `UNKNOWN_UNRESOLVED`) until an independently checked proof discharges the exact obligation.

---

## Methodology & Reproducible Environment

- **Isolated Why3 container:** Ephemeral Ubuntu arm64 Docker image (`wky-why3-d1:tmp`, removed after the run) containing:
  - `Why3 1.8.2`
  - `Z3 4.13.3` (configured as `Z3,4.13.3,`)
  - `cvc5 1.3.2` (configured as `CVC5,1.3.2,`)
- **Host independent certificate check (for `Vir` and Why3-emitted SMT-LIB2):**
  - `cvc5 1.5.0` (`--tlimit=15000 --produce-proofs --dump-proofs --proof-format-mode=cpc --proof-granularity=dsl-rewrite --proof-print-reference`)
  - `Ethos 0.3.0` (`--include=Cpc.eo --reference=<prob.smt2> --require-proof-of-false`)
- **Shared solver limits:** `5 s` for Z3, `10 s` for container cvc5, `15 s` for host `cvc5` CPC proof production.
- **Independent manifest check (`12_omitted_ob_caught`):** In the prototype, expected obligation IDs were derived by a separate MIR instruction scanner (`independent_expected_obs`) rather than the VC emitter. Note: for production Phase 2, ID checking alone is insufficient — every obligation must be bound semantically to its operation, operands, path condition, state, predicate, and permitted assumptions.
- **Reproducible workload suite (20 entries: 18 shared with Why3, 2 `Vir`-only structural checks):**
  1. Counted accumulator (`1_counted_acc_ok`, `1_counted_acc_bad`, BV32 loop)
  2. Binary search midpoint (`2_bsearch_bv64_ok` unsigned `bvuaddo`, `2_bsearch_mathint_ok` `QF_LIA`, `2_bsearch_bad_overflow` `(lo + hi) >> 1`)
  3. Bounded stack push with prefix preservation (`3_stack_push_ok`, `3_stack_push_bad_prefix`)
  4. Nested loops (`4_nested_loops_ok`, `4_nested_loops_bad`, BV32)
  5. Two-element sort swap (`5_sort_swap_ok`, `5_sort_swap_bad`)
  6. Recursive GCD (`6_gcd_rec_ok`, `6_gcd_rec_bad`, BV32)
  7. Mutable view/reference havoc (`7_mut_view_havoc_bad`)
  8. Global write havoc across non-pure call (`8_global_havoc_bad`)
  9. Unresolved callback rejection (`9_callback_reject`, `Vir` only)
  10. `errdefer` rollback on error exit (`10_errdefer_ok`, `10_errdefer_bad`)
  11. False post-loop claim after early `break` (`11_break_exit_bad`)
  12. Deliberately omitted `div0` obligation (`12_omitted_ob_caught`, `Vir` only)

---

## Live Results (Distinct Outcome Categories)

Outcomes are kept strictly distinct: `valid`, `invalid` (`sat`), `unknown` (solver returned `unknown`/incomplete), `timeout` (unresolved due to limit), `rejected` (structural fail-closed), and `missing_ob` (manifest caught dropped obligation).

> **Classification note from raw runner output:** On the original batch script, Why3's summary bucket grouped `Unknown (sat)` and `Unknown (unknown + incomplete)` together as `invalid_or_unknown`. Entries where exact raw Why3 status lines were captured are shown verbatim below; the remaining three (`7_mut_view_havoc_bad`, `8_global_havoc_bad`, `10_errdefer_bad`) are labeled `unknown/sat*` rather than over-claiming one subcategory.

| Workload | Expected | `Vir` (Z3 4.13) | `Vir` (cvc5 1.3) | `Vir` CPC+Ethos (host) | `Why3` (Z3 4.13) | `Why3` (cvc5 1.3) |
| --- | --- | --- | --- | --- | --- | --- |
| `1_counted_acc_ok` | `valid` | `valid` (6 ms) | `valid` (3 ms) | `ethos:correct` (102 ms) | `valid` (263 ms) | `timeout` (10180 ms) |
| `1_counted_acc_bad` | `invalid` | `invalid` (4 ms) | `invalid` (2 ms) | — | `timeout` (5189 ms) | `timeout` (10178 ms) |
| `2_bsearch_bv64_ok` | `valid` | `valid` (62 ms) | `valid` (207 ms) | `ethos:correct` (9575 ms) | `valid` (493 ms) | `timeout` (10173 ms) |
| `2_bsearch_mathint_ok` | `valid` | `valid` (4 ms) | `valid` (2 ms) | `ethos:correct` (48 ms) | `valid` (189 ms) | `valid` (182 ms) |
| `2_bsearch_bad_overflow` | `invalid` | `invalid` (11 ms) | `invalid` (4 ms) | — | `timeout` (5191 ms) | `timeout` (10173 ms) |
| `3_stack_push_ok` | `valid` | `valid` (3 ms) | `valid` (3 ms) | `ethos:correct` (58 ms) | `valid` (207 ms) | `valid` (209 ms) |
| `3_stack_push_bad_prefix` | `invalid` | `invalid` (4 ms) | `invalid` (3 ms) | — | `timeout` (5214 ms) | `timeout` (10198 ms) |
| `4_nested_loops_ok` | `valid` | `valid` (7 ms) | `valid` (2 ms) | `ethos:correct` (68 ms) | `valid` (243 ms) | `timeout` (10172 ms) |
| `4_nested_loops_bad` | `invalid` | `invalid` (4 ms) | `invalid` (3 ms) | — | `timeout` (5190 ms) | `timeout` (10173 ms) |
| `5_sort_swap_ok` | `valid` | `valid` (5 ms) | `valid` (3 ms) | `ethos:correct` (193 ms) | `valid` (224 ms) | `valid` (217 ms) |
| `5_sort_swap_bad` | `invalid` | `invalid` (4 ms) | `invalid` (3 ms) | — | `timeout` (5208 ms) | `unknown (incomplete)` (203 ms) |
| `6_gcd_rec_ok` | `valid` | `valid` (3 ms) | `valid` (3 ms) | `ethos:correct` (41 ms) | `timeout` (5201 ms) | `timeout` (10179 ms) |
| `6_gcd_rec_bad` | `invalid` | `invalid` (5 ms) | `invalid` (4 ms) | — | `timeout` (5198 ms) | `timeout` (10184 ms) |
| `7_mut_view_havoc_bad` | `invalid` | `invalid` (3 ms) | `invalid` (2 ms) | — | `unknown/sat*` (186 ms) | `unknown/sat*` (177 ms) |
| `8_global_havoc_bad` | `invalid` | `invalid` (3 ms) | `invalid` (2 ms) | — | `unknown/sat*` (188 ms) | `unknown/sat*` (178 ms) |
| `9_callback_reject` | `rejected` | `rejected` | — | — | — | — |
| `10_errdefer_ok` | `valid` | `valid` (4 ms) | `valid` (2 ms) | `ethos:correct` (41 ms) | `valid` (190 ms) | `valid` (173 ms) |
| `10_errdefer_bad` | `invalid` | `invalid` (4 ms) | `invalid` (3 ms) | — | `unknown/sat*` (190 ms) | `unknown/sat*` (177 ms) |
| `11_break_exit_bad` | `invalid` | `invalid` (5 ms) | `invalid` (3 ms) | — | `unknown (sat)` (189 ms) | `unknown (sat)` (178 ms) |
| `12_omitted_ob_caught` | `missing_ob` | `missing_ob ['div0']` | — | — | — | — |

- **Encoding size:** `133` total SMT-LIB2 lines (`Vir` outputs) vs. `233` total WhyML lines (`Why3` inputs).
- **Independent certificate check on Why3-generated SMT-LIB2:** `why3 prove -P CVC5,1.3.2, -o ...` emitted a `62`-line `(set-logic ALL)` problem for `2_bsearch_bv64_ok` containing `bv2nat` and quantified axioms (`forall ((i Int)) ... to_uint_of_int`). Submitting that exact file to host `cvc5 1.5.0 CPC` (`--tlimit=15000`) resulted in **`timeout`** (`cvc5_rc=-6`, `15047.2 ms`).
- **Counterexample diagnostics sample:** `why3 prove --check-ce -P Z3,4.13.3,counterexamples -t 5` on `11_break_exit_bad` hit `timeout` (`5.00 s`), emitted 5 `Warning: Error while interpreting ...` lines and `(no location annotation found in the term triggering the VC)`, while still printing `n = 1, i = 0, result = 0`.
- **D2 evidence (`2_bsearch_bv64_ok` vs. `2_bsearch_mathint_ok`):** On host `cvc5 1.5.0 CPC + Ethos 0.3.0`, exact `QF_BV` 64-bit midpoint certified `ethos:correct` in `9575 ms`, while `QF_LIA` math-int midpoint certified `ethos:correct` in `48 ms` (**~199×** difference on the same logical property). Note that an earlier prototype variant using signed `bvsaddo` instead of unsigned `bvuaddo` timed out at `15 s`.

---

## Limitations (No End-to-End Performance Claim)

1. **This prototype does NOT establish an end-to-end performance advantage over Why3.** The `Vir` SMT-LIB2 obligations were **hand-constructed** per workload rather than produced by a complete MIR→Vir→SMT lowering pass, whereas Why3 executed its full WhyML parser, typechecker, effect/VC generator, prelude axioms, and prover driver on every invocation.
2. `6_gcd_rec_ok` in `Vir` included the Euclidean remainder bound tautology `(bvult (bvurem a b) b)` that Whisky's `contract_check.c` already emits, while Why3 was invoked without a matching helper lemma.
3. Why3's BV prelude (`bv.BV32`/`bv.BV64` + `int.Int`) introduces quantified `bv2nat` bridge axioms; tuning Why3 transformations or drivers could improve Why3's BV refutation rates, though quantified `(set-logic ALL)` output remains substantially harder to certify via `cvc5` CPC + `Ethos`.
4. Three negative Why3 rows (`7`, `8`, `10`) were summarized by the initial script under a combined `invalid_or_unknown` label before raw stdout was discarded; they are marked `unknown/sat*` above to avoid conflating `unknown` with `sat`.

---

## Rationale for Finalizing Custom SSA `Vir`

- **Smaller TCB & zero new permanent dependency:** Avoids embedding OCaml, Why3's VC generator, `.drv` prover drivers, and quantified prelude axioms in the release toolchain.
- **Direct certificate pipeline:** Emits quantifier-free `QF_BV` / `QF_LIA` / `QF_ABV` obligations directly checkable by `cvc5` CPC + `Ethos 0.3.0` against pinned `Cpc.eo`, and shares the same IR with Lean 4 challenge export.
- **Exact source & proof binding:** Integrates directly with Whisky's `wky_mir` coordinates, independent semantic obligation extraction, and `MIR_INSN_PROVED_*` flags without a reverse WhyML→`.wky` mapping layer.
