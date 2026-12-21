#ifndef STILL_HOLDOUT_H
#define STILL_HOLDOUT_H

#include <stddef.h>
#include <stdint.h>

typedef enum {
    WKY_HOLDOUT_ALLOW = 0,
    WKY_HOLDOUT_RATE_LIMITED = 1,
    WKY_HOLDOUT_IO_ERROR = 2
} WkyHoldoutStatus;

typedef struct {
    uint32_t attempts_in_window;
    uint32_t corpus_epoch;
    int rotated;
} WkyHoldoutDecision;

/* Rolling-window holdout oracle rate limiter keyed by (repo, boundary_id, window_sec).
 * Persists state atomically (write temp + rename) so agents cannot bypass per-PR caps
 * by opening multiple PRs. Rotates `corpus_epoch` automatically when exhausted. */
WkyHoldoutStatus wky_holdout_check_and_record(const char *state_path,
                                              const char *repo,
                                              const char *boundary_id,
                                              uint64_t now_epoch_sec,
                                              uint64_t window_sec,
                                              uint32_t max_attempts,
                                              WkyHoldoutDecision *out,
                                              char *err_buf, size_t err_cap);

#endif
