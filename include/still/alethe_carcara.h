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

#endif
