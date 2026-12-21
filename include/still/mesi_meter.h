#ifndef STILL_MESI_METER_H
#define STILL_MESI_METER_H

#include "still/mir.h"
#include <stddef.h>
#include <stdint.h>

typedef enum {
    WKY_MESI_OK = 0,
    WKY_MESI_LOW_SCALING = 1,
    WKY_MESI_FALSE_SHARING = 2,
    WKY_MESI_SHARD_SKEW = 3,
    WKY_MESI_ERROR = 4
} WkyMesiStatus;

typedef struct {
    uint32_t cores;             /* default 4 (1..16) */
    uint32_t ops_per_core;      /* default 256 */
    uint64_t seed;              /* rotating fresh seed (0%-jitter for fixed seed) */
    double min_scaling;         /* minimum scaling efficiency (e.g. 2.5 on 4 cores; 0 = disabled) */
    double max_skew;            /* maximum max_shard/mean_shard ratio (e.g. 2.5; 0 = disabled) */
    uint64_t max_false_sharing; /* maximum allowed false-sharing events (default 0 when enforced) */
    int enforce_false_sharing;  /* 1 = fail if false_sharing_events > max_false_sharing */
} WkyMesiConfig;

typedef struct {
    uint32_t cores;
    uint64_t total_ops;
    uint64_t cycles_1core;
    uint64_t cycles_multi;
    double scaling_efficiency;
    uint64_t mesi_invalidations;
    uint64_t false_sharing_events;
    uint64_t lock_contention_stalls;
    uint64_t distinct_shards_hit;
    uint64_t max_shard_hits;
    double shard_skew_ratio;
    uint32_t effective_lock_stride;
} WkyMesiReport;

/* Deterministic 0%-jitter multi-core MESI cache-coherence & contention simulator
 * driven directly by a compiled wky_mir function and its struct @align layout.
 * Catches Global-Mutex Collapse, false sharing (packed locks on 1 cache line),
 * and shard hash skew deterministically across rotating seeds. */
WkyMesiStatus wky_mesi_meter_func(const MirModule *mod,
                                  const char *func_name,
                                  const WkyMesiConfig *cfg,
                                  WkyMesiReport *report_out,
                                  char *err_buf, size_t err_cap);

#endif
