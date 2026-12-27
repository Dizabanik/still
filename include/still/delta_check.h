#ifndef STILL_DELTA_CHECK_H
#define STILL_DELTA_CHECK_H

#include "still/arena.h"
#include "still/delta_expr.h"
#include "still/mir.h"
#include <stddef.h>
#include <stdio.h>

typedef enum {
    WKY_DELTA_OK = 0,
    WKY_DELTA_REJECTED = 1,
    WKY_DELTA_ESCALATE_AUDIT = 2,
    WKY_DELTA_SOLVER_ERROR = 3
} WkyDeltaStatus;

typedef struct WkyDeltaSpec {
    const char *func_name;
    const char *drop_params[16];
    uint32_t drop_param_count;
    const char *drop_expr;
    const char *instance_params[16];
    uint32_t instance_param_count;
    const char *drop_instances_expr;
    const char *relax_params[16];
    uint32_t relax_param_count;
    const char *relax_expr;
    /* Data refinement for API refactors: embed: new_p = expr_over_old, ... */
    const char *embed_names[16];
    const char *embed_exprs[16];
    uint32_t embed_count;
    /* Return projection: project: old_ret_expr_over_new_ret */
    const char *project_expr;
    int use_math_int;
} WkyDeltaSpec;

/* 1: inhabited, 0: empty, -1: type-dependent, -2: solver failure. */
int wky_generic_domain_satisfiable(const struct ValueConstraint *domain,
                                   char *const *parameters, unsigned count, unsigned value_mask,
                                   char *err, size_t err_cap);

/* Parse an ephemeral `.wdelta` sidecar file. Returns 1 on success, 0 on error. */
int wky_delta_parse_file(Arena *arena, const char *path, WkyDeltaSpec *out,
                         char *err_buf, size_t err_cap);

/* Verify `new_mod` against `anchor_mod` (labeled `anchor_label`, e.g.
 * "merge-base" or "release-epoch"), using optional `delta` for breaking
 * contract changes and API-refactor `embed`/`project` refinement.
 * Writes the rendered PR Delta Card (when changes exist) to `card_out`. */
WkyDeltaStatus wky_delta_verify_anchor(Arena *arena,
                                       const char *anchor_label,
                                       const MirModule *anchor_mod,
                                       const MirModule *new_mod,
                                       const WkyDeltaSpec *delta,
                                       FILE *card_out,
                                       char *err_buf, size_t err_cap);

#endif
