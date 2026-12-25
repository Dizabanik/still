#ifndef STILL_ALETHE_CARCARA_H
#define STILL_ALETHE_CARCARA_H

#include "still/arena.h"
#include "still/delta_expr.h"
#include <stddef.h>
#include <stdint.h>

typedef enum {
    WKY_ALETHE_OK = 0,
    WKY_ALETHE_TRUST_FORBIDDEN = 1,
    WKY_ALETHE_MALFORMED = 2,
    WKY_ALETHE_CARCARA_REJECTED = 3,
    WKY_ALETHE_TOOL_MISSING = 4,
    WKY_ALETHE_SAT = 5
} WkyAletheStatus;

typedef struct {
    uint32_t step_count;
    uint32_t assume_count;
    uint32_t trust_count;
    int carcara_invoked;
    int carcara_passed;
    const char *first_bad_rule;
} WkyAletheReport;

/* Check strict zero-TRUST Alethe proof text.
 * 1. Built-in S-expression scanner hard-rejects `trust`, `hole`, `sorry`, and
 *    any `unknown`/unverified rule step regardless of external tool flags.
 * 2. If `carcara` is available on PATH (or `require_carcara` is set), runs
 *    `carcara check --strict` against `smt_problem_path` and `proof_path`. */
WkyAletheStatus wky_alethe_verify_proof(Arena *arena,
                                        const char *smt_problem_path,
                                        const char *proof_path,
                                        const char *proof_text,
                                        int require_carcara,
                                        WkyAletheReport *report_out,
                                        char *err_buf, size_t err_cap);

/* Produce an Alethe proof via cvc5 (`cvc5 --produce-proofs --proof-format-mode=alethe`)
 * for an SMT-LIB2 source string and immediately certify it with zero-TRUST checking.
 * Fails closed if cvc5 or carcara is unavailable when `require_external` is non-zero. */
WkyAletheStatus wky_cvc5_prove_and_check(Arena *arena,
                                         const char *smt_source,
                                         int require_external,
                                         WkyAletheReport *report_out,
                                         char *err_buf, size_t err_cap);

/* Resolve Cpc.eo signature path (explicit -> WKY_ETHOS_CPC_SIG -> ethos dir -> defaults). */
int wky_cpc_find_sig_path(const char *explicit_path, char *out_buf, size_t out_cap);

/* Cryptographically verify Cpc.eo AND its entire transitive `(include "...")` closure
 * against WKY_CPC_SIG_SHA256 / WKY_CPC_TREE_SHA256 (and scripts/verify_tools.lock if present).
 * Returns 1 on exact match, 0 (fail-closed) on any tamper, escape, or missing include. */
int wky_cpc_verify_sig_pin(const char *cpc_sig_path,
                           char root_hex_out[65],
                           char tree_hex_out[65],
                           char *err_buf, size_t err_cap);

/* Verify a CPC (Eunoia) proof file against an SMT-LIB2 reference problem using Ethos:
 *   `ethos --include=<Cpc.eo> --reference=<prob.smt2> --require-proof-of-false <proof.cpc>`
 * Verifies Cpc.eo + transitive closure SHA-256 pin before invoking ethos.
 * Accepts ONLY clean `correct` output; fails closed on `incomplete`/trust/error/missing binary. */
WkyAletheStatus wky_ethos_verify_cpc(const char *smt_problem_path,
                                     const char *proof_path,
                                     const char *cpc_sig_path,
                                     int require_ethos,
                                     WkyAletheReport *report_out,
                                     char *err_buf, size_t err_cap);

/* Produce a CPC proof via cvc5 (`--proof-format-mode=cpc --proof-granularity=dsl-rewrite
 * --proof-print-reference`) and certify it end-to-end with Ethos 0.3.0.
 * Handles full bit-vector (`QF_UFBV`/`QF_BV`) and LIA/EUF obligations without Z3 fallback.
 * Returns WKY_ALETHE_SAT if cvc5 reports `sat`; fails closed on `incomplete`/trust/missing tools. */
WkyAletheStatus wky_cvc5_cpc_prove_and_check(Arena *arena,
                                             const char *smt_source,
                                             const char *cpc_sig_path,
                                             int require_external,
                                             WkyAletheReport *report_out,
                                             char *err_buf, size_t err_cap);

typedef struct {
    const char *smt_source;
    WkyAletheStatus status;
    WkyAletheReport report;
    char err[512];
} WkyCpcBatchItem;

/* Verify independent CPC obligations concurrently using a bounded worker pool
 * (WKY_CPC_JOBS overrides worker count; deterministic earliest-failure stop). */
void wky_cvc5_cpc_prove_batch(WkyCpcBatchItem *items,
                              uint32_t count,
                              const char *cpc_sig_path,
                              int require_external);

#endif
