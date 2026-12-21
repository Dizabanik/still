#ifndef STILL_GENESIS_CHECK_H
#define STILL_GENESIS_CHECK_H

#include "still/arena.h"
#include "still/mir.h"
#include <stddef.h>
#include <stdio.h>

typedef enum {
    WKY_GENESIS_OK = 0,
    WKY_GENESIS_REJECTED = 1,
    WKY_GENESIS_ESCALATE_AUDIT = 2,
    WKY_GENESIS_SOLVER_ERROR = 3
} WkyGenesisStatus;

typedef struct WkyRefinedTypeSpec {
    const char *type_name;
    const char *var_name;
    const char *inv_expr;
    const char *excluded_expr;
} WkyRefinedTypeSpec;

typedef struct WkyGenesisSpec {
    const char *func_name;
    const char *excluded_expr;
    const char *error_expr;
    int use_math_int;
    WkyRefinedTypeSpec refined[8];
    uint32_t refined_count;
} WkyGenesisSpec;

/* Parse an ephemeral `.wgen` Genesis projection sidecar file. */
int wky_genesis_parse_file(Arena *arena, const char *path, WkyGenesisSpec *out,
                           char *err_buf, size_t err_cap);

/* Verify day-one specification strength for all `@boundary` functions in `mod`:
 *   1. Satisfiability / non-vacuity (`exists x, y. P(x) && Q(x, y)`)
 *   2. Uniqueness by default (`y1 == y2`), `@unique_mod(OkEq)`, or non-trivial
 *      observer `@unique_mod(obs)` (proving `exists y1, y2. obs(y1) != obs(y2)`)
 *   3. Exact 20-node `excluded_inputs`, `error_inputs`, and `refined_type` projections
 *   4. Constructive stub refutation (`const_0`, `const_1`, `const_max`, `identity`)
 *   5. Multi-stratum `Ok` witnesses (3 distinct inputs) for `OkEq` APIs
 * Renders the compact `WHISKY GENESIS SPEC CARD` to `card_out` when non-NULL. */
WkyGenesisStatus wky_genesis_verify_module(Arena *arena,
                                           const MirModule *mod,
                                           const WkyGenesisSpec *spec,
                                           FILE *card_out,
                                           char *err_buf, size_t err_cap);

#endif
