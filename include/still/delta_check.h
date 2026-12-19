#ifndef STILL_DELTA_CHECK_H
#define STILL_DELTA_CHECK_H

#include "still/arena.h"
#include "still/mir.h"
#include <stddef.h>
#include <stdio.h>

#define WKY_DELTA_MAX_NODES 20u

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
    const char *relax_params[16];
    uint32_t relax_param_count;
    const char *relax_expr;
} WkyDeltaSpec;

/* Parse an ephemeral `.wdelta` sidecar file. Returns 1 on success, 0 on error. */
int wky_delta_parse_file(Arena *arena, const char *path, WkyDeltaSpec *out,
                         char *err_buf, size_t err_cap);

/* Verify `new_mod` against `anchor_mod` (labeled `anchor_label`, e.g.
 * "merge-base" or "release-epoch"), using optional `delta` for breaking
 * contract changes. Writes the rendered PR Delta Card (when changes exist)
 * to `card_out` (stdout if non-NULL). */
WkyDeltaStatus wky_delta_verify_anchor(Arena *arena,
                                       const char *anchor_label,
                                       const MirModule *anchor_mod,
                                       const MirModule *new_mod,
                                       const WkyDeltaSpec *delta,
                                       FILE *card_out,
                                       char *err_buf, size_t err_cap);

#endif
