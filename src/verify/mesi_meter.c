#include "still/mesi_meter.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Deterministic SplitMix64 generator (0%-jitter across runs & platforms). */
static uint64_t splitmix64(uint64_t *state) {
    uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static uint32_t m_type_bits(const MirType *t) {
    if (!t) return 64;
    switch (t->kind) {
    case MIR_TY_BOOL: return 1;
    case MIR_TY_I8: case MIR_TY_U8: return 8;
    case MIR_TY_I16: case MIR_TY_U16: return 16;
    case MIR_TY_CHAR: case MIR_TY_I32: case MIR_TY_U32: return 32;
    default: return 64;
    }
}

static uint64_t m_mask(uint64_t v, uint32_t w) {
    return (w >= 64) ? v : (v & ((1ULL << w) - 1ULL));
}

/* Execute one invocation of a wky_mir function to extract its exact lock/atomic access trace! */
typedef struct {
    int kind;        /* 0=global_lock, 1=sharded_lock, 2=atomic_op */
    uint32_t level;
    uint64_t slot_id;
    uint32_t compute_cycles;
    uint32_t critical_cycles;
} AccessEvent;

static int trace_mir_invocation(const MirFunc *fn, uint64_t key_arg, uint64_t val_arg,
                                uint64_t extra_arg, int use_extra_arg,
                                AccessEvent *events, uint32_t max_ev, uint32_t *ev_cnt_out,
                                uint32_t *total_compute_out) {
    *ev_cnt_out = 0;
    *total_compute_out = 0;
    if (!fn || !fn->block_count) return 0;
    uint64_t locals_buf[128];
    uint64_t *locals = fn->local_count <= 128 ? locals_buf : calloc(fn->local_count, sizeof(uint64_t));
    if (!locals) return 0;
    if (fn->local_count <= 128) memset(locals, 0, sizeof(uint64_t) * fn->local_count);

    for (uint32_t i = 0; i < fn->param_count; ++i) {
        uint64_t v = (i == 0) ? key_arg
                              : ((i == 1) ? val_arg
                                          : (use_extra_arg ? extra_arg : (key_arg ^ (uint64_t)i)));
        locals[fn->params[i].local_id] = m_mask(v, m_type_bits(fn->params[i].type));
    }

    uint32_t cur_bb = 0;
    uint32_t steps = 0;
    uint32_t compute = 0;
    int in_lock = 0;
    int open_ev = -1;

    while (steps++ < 4096) {
        const MirBlock *blk = &fn->blocks[cur_bb];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->is_ghost) continue;
            compute++;
            if (in_lock && open_ev >= 0) events[open_ev].critical_cycles++;
            switch (in->op) {
            case MIR_OP_CONST_INT:
            case MIR_OP_CONST_BOOL:
                if (in->dst_local < fn->local_count)
                    locals[in->dst_local] = m_mask((uint64_t)in->int_imm, m_type_bits(fn->locals[in->dst_local].type));
                break;
            case MIR_OP_COPY:
            case MIR_OP_MOVE:
            case MIR_OP_LOAD:
            case MIR_OP_CAST:
                if (in->dst_local < fn->local_count && in->has_src_path && in->src_path.root_local < fn->local_count)
                    locals[in->dst_local] = m_mask(locals[in->src_path.root_local],
                                                   m_type_bits(fn->locals[in->dst_local].type));
                break;
            case MIR_OP_STORE:
            case MIR_OP_REINIT:
                if (in->has_dst_path && in->has_src_path &&
                    in->dst_path.root_local < fn->local_count && in->src_path.root_local < fn->local_count)
                    locals[in->dst_path.root_local] = m_mask(locals[in->src_path.root_local],
                                                             m_type_bits(fn->locals[in->dst_path.root_local].type));
                break;
            case MIR_OP_CHECKED_BINOP:
            case MIR_OP_WRAP_BINOP:
                if (in->dst_local < fn->local_count && in->has_src_path && in->has_src2_path) {
                    uint32_t w = m_type_bits(fn->locals[in->dst_local].type);
                    uint64_t l = m_mask(locals[in->src_path.root_local], w);
                    uint64_t r = m_mask(locals[in->src2_path.root_local], w);
                    uint64_t o = 0;
                    switch (in->sub_op) {
                    case MIR_BIN_ADD: o = l + r; break;
                    case MIR_BIN_SUB: o = l - r; break;
                    case MIR_BIN_MUL: o = l * r; break;
                    case MIR_BIN_DIV: o = r ? l / r : 0; break;
                    case MIR_BIN_MOD: o = r ? l % r : 0; break;
                    case MIR_BIN_AND: o = l & r; break;
                    case MIR_BIN_OR:  o = l | r; break;
                    case MIR_BIN_XOR: o = l ^ r; break;
                    case MIR_BIN_SHL: o = (r < 64) ? (l << r) : 0; break;
                    case MIR_BIN_SHR: o = (r < 64) ? (l >> r) : 0; break;
                    default: break;
                    }
                    locals[in->dst_local] = m_mask(o, w);
                }
                break;
            case MIR_OP_CMP:
                if (in->dst_local < fn->local_count && in->has_src_path && in->has_src2_path) {
                    uint64_t l = locals[in->src_path.root_local];
                    uint64_t r = locals[in->src2_path.root_local];
                    int c = 0;
                    switch (in->sub_op) {
                    case MIR_CMP_EQ: c = (l == r); break;
                    case MIR_CMP_NE: c = (l != r); break;
                    case MIR_CMP_LT: c = (l < r); break;
                    case MIR_CMP_LE: c = (l <= r); break;
                    case MIR_CMP_GT: c = (l > r); break;
                    case MIR_CMP_GE: c = (l >= r); break;
                    default: break;
                    }
                    locals[in->dst_local] = c ? 1u : 0u;
                }
                break;
            case MIR_OP_LOCK_ACQUIRE:
                if (*ev_cnt_out < max_ev) {
                    uint64_t sid = 0;
                    int kind = 0;
                    if (in->has_src_path && in->src_path.root_local < fn->local_count) {
                        sid = locals[in->src_path.root_local];
                        kind = 1;
                    }
                    open_ev = (int)(*ev_cnt_out);
                    events[(*ev_cnt_out)++] = (AccessEvent){
                        .kind = kind, .level = in->lock_level, .slot_id = sid,
                        .compute_cycles = 4, .critical_cycles = 48
                    };
                    in_lock = 1;
                }
                break;
            case MIR_OP_LOCK_RELEASE:
                in_lock = 0;
                open_ev = -1;
                break;
            case MIR_OP_ATOMIC_LOAD:
                if (in->dst_local < fn->local_count && in->has_src_path)
                    locals[in->dst_local] = locals[in->src_path.root_local];
                break;
            case MIR_OP_ATOMIC_STORE:
            case MIR_OP_ATOMIC_CAS:
            case MIR_OP_ATOMIC_RMW:
                if (in->op == MIR_OP_ATOMIC_CAS && in->dst_local < fn->local_count)
                    locals[in->dst_local] = 1u; /* simulate commit */
                if (*ev_cnt_out < max_ev) {
                    events[(*ev_cnt_out)++] = (AccessEvent){
                        .kind = 2, .level = 0, .slot_id = 0,
                        .compute_cycles = 2, .critical_cycles = 6
                    };
                }
                break;
            default:
                break;
            }
        }
        const MirTerm *t = &blk->term;
        if (t->kind == MIR_TERM_BR && t->target < fn->block_count) cur_bb = t->target;
        else if (t->kind == MIR_TERM_COND_BR) {
            uint64_t cv = (t->cond_local < fn->local_count) ? locals[t->cond_local] : 0;
            cur_bb = cv ? t->target : t->else_target;
        } else {
            break;
        }
    }
    *total_compute_out = compute ? compute : 4;
    if (locals != locals_buf) free(locals);
    return 1;
}

/* --- Deterministic MESI Cache-Coherence Bus Model (64-byte cache lines) --- */
enum { MESI_I = 0, MESI_S = 1, MESI_E = 2, MESI_M = 3 };

#define MESI_MAX_LINES 1024
#define MESI_MAX_CORES 16
#define MESI_MAX_LOCKS 4096

typedef struct {
    uint8_t state[MESI_MAX_CORES][MESI_MAX_LINES];
    uint64_t last_writer_addr[MESI_MAX_LINES];
    int last_writer_core[MESI_MAX_LINES];
    uint64_t invalidations;
    uint64_t false_sharing;
} MesiBus;

/* Perform an exclusive RFO (write/lock-acquire) by `core` to byte address `addr`.
 * Returns extra coherence latency in cycles (0 on M/E hit, 40 on cross-core transfer). */
static uint32_t mesi_rfo(MesiBus *bus, uint32_t num_cores, uint32_t core, uint64_t addr) {
    uint32_t line = (uint32_t)((addr >> 6) % MESI_MAX_LINES);
    if (bus->state[core][line] == MESI_M || bus->state[core][line] == MESI_E) {
        bus->state[core][line] = MESI_M;
        bus->last_writer_addr[line] = addr;
        bus->last_writer_core[line] = (int)core;
        return 0;
    }
    uint32_t penalty = 4; /* L2 clean miss */
    int invalidated_peer = 0;
    for (uint32_t c = 0; c < num_cores; ++c) {
        if (c == core) continue;
        if (bus->state[c][line] != MESI_I) {
            bus->state[c][line] = MESI_I;
            bus->invalidations++;
            invalidated_peer = 1;
        }
    }
    if (invalidated_peer) {
        penalty = 18; /* Cross-core L1->L1 MESI RFO transfer latency */
        if (bus->last_writer_core[line] >= 0 &&
            bus->last_writer_core[line] != (int)core &&
            bus->last_writer_addr[line] != addr) {
            /* Different lock/field on the EXACT SAME 64-byte cache line -> false sharing! */
            bus->false_sharing++;
            penalty = 48;
        }
    }
    bus->state[core][line] = MESI_M;
    bus->last_writer_addr[line] = addr;
    bus->last_writer_core[line] = (int)core;
    return penalty;
}

typedef struct {
    uint32_t op_idx;
    uint32_t total_ops;
    int phase;            /* 0=need_next_op, 1=computing, 2=waiting_lock, 3=in_critical */
    uint32_t rem_cycles;
    AccessEvent cur_ev;
    uint32_t held_lock;
    int has_held_lock;
} CoreSim;

static uint64_t simulate_cores(const AccessEvent *ops_per_core_ev,
                               uint32_t num_cores, uint32_t ops_per_core,
                               uint32_t lock_stride,
                               uint64_t *inv_out, uint64_t *fs_out, uint64_t *stalls_out) {
    MesiBus *bus = calloc(1, sizeof(*bus));
    for (uint32_t l = 0; l < MESI_MAX_LINES; ++l) bus->last_writer_core[l] = -1;

    int lock_owner[MESI_MAX_LOCKS];
    for (uint32_t i = 0; i < MESI_MAX_LOCKS; ++i) lock_owner[i] = -1;

    CoreSim cores[MESI_MAX_CORES];
    memset(cores, 0, sizeof(cores));
    for (uint32_t c = 0; c < num_cores; ++c) {
        cores[c].total_ops = ops_per_core;
        cores[c].phase = 0;
    }

    uint64_t cycles = 0;
    uint64_t stalls = 0;
    while (cycles < 20000000ULL) {
        int all_done = 1;
        for (uint32_t c = 0; c < num_cores; ++c) {
            CoreSim *cs = &cores[c];
            if (cs->op_idx >= cs->total_ops && cs->phase == 0) continue;
            all_done = 0;

            if (cs->phase == 0) {
                cs->cur_ev = ops_per_core_ev[c * ops_per_core + cs->op_idx];
                cs->phase = 1;
                cs->rem_cycles = cs->cur_ev.compute_cycles ? cs->cur_ev.compute_cycles : 2;
            }
            if (cs->phase == 1) {
                if (cs->rem_cycles > 1) { cs->rem_cycles--; continue; }
                cs->phase = 2; /* ready to acquire lock / perform atomic */
            }
            if (cs->phase == 2) {
                if (cs->cur_ev.kind < 0) {
                    cs->op_idx++;
                    cs->phase = 0;
                    continue;
                }
                uint32_t lid = (cs->cur_ev.kind == 1)
                                   ? (uint32_t)(cs->cur_ev.slot_id % MESI_MAX_LOCKS)
                                   : 0u;
                uint64_t addr = (uint64_t)lid * (uint64_t)lock_stride;
                if (cs->cur_ev.kind == 2) {
                    /* Atomic CAS/RMW: MESI RFO on atomic line without mutual exclusion hold. */
                    uint32_t pen = mesi_rfo(bus, num_cores, c, addr);
                    cs->phase = 3;
                    cs->has_held_lock = 0;
                    cs->rem_cycles = cs->cur_ev.critical_cycles + pen;
                    continue;
                }
                if (lock_owner[lid] == -1) {
                    uint32_t pen = mesi_rfo(bus, num_cores, c, addr);
                    lock_owner[lid] = (int)c;
                    cs->held_lock = lid;
                    cs->has_held_lock = 1;
                    cs->phase = 3;
                    cs->rem_cycles = cs->cur_ev.critical_cycles + pen;
                } else {
                    stalls++;
                }
                continue;
            }
            if (cs->phase == 3) {
                if (cs->rem_cycles > 1) { cs->rem_cycles--; continue; }
                if (cs->has_held_lock) {
                    uint64_t addr = (uint64_t)cs->held_lock * (uint64_t)lock_stride;
                    uint32_t upen = mesi_rfo(bus, num_cores, c, addr);
                    lock_owner[cs->held_lock] = -1;
                    cs->has_held_lock = 0;
                    if (upen > 0) {
                        cs->rem_cycles = upen;
                        continue;
                    }
                }
                cs->op_idx++;
                cs->phase = 0;
            }
        }
        if (all_done) break;
        cycles++;
    }

    if (inv_out) *inv_out = bus->invalidations;
    if (fs_out) *fs_out = bus->false_sharing;
    if (stalls_out) *stalls_out = stalls;
    free(bus);
    return cycles;
}

static WkyMesiStatus run_mesi_stratum(const MirFunc *fn,
                                      uint32_t cores, uint32_t ops_per_core,
                                      uint32_t stride, uint64_t seed,
                                      int stratum_kind, const char *stratum_label,
                                      const WkyMesiConfig *cfg,
                                      WkyMesiReport *rep_out,
                                      char *err_buf, size_t err_cap) {
    WkyMesiReport rep;
    memset(&rep, 0, sizeof(rep));
    rep.effective_lock_stride = stride;
    rep.cores = cores;
    rep.total_ops = (uint64_t)cores * (uint64_t)ops_per_core;

    AccessEvent *all_evs = calloc((size_t)rep.total_ops, sizeof(*all_evs));
    if (!all_evs) {
        snprintf(err_buf, err_cap, "mesi-meter: out of memory");
        return WKY_MESI_ERROR;
    }

    uint64_t shard_hits[MESI_MAX_LOCKS];
    memset(shard_hits, 0, sizeof(shard_hits));
    uint64_t total_sync_events = 0;

    uint64_t rng = seed;
    for (uint32_t c = 0; c < cores; ++c) {
        for (uint32_t i = 0; i < ops_per_core; ++i) {
            uint64_t k = 0, v = 0, ex = 0;
            int use_ex = 0;
            if (stratum_kind == 0) {
                /* Uniform 64-bit SplitMix64 keys (primary reported stratum). */
                k = splitmix64(&rng);
                v = splitmix64(&rng);
            } else if (stratum_kind == 1) {
                /* Small sequential IDs (0..total_ops-1, interleaved across cores) + small realistic deltas.
                 * Catches domain-gated small-ID collapse (`if (account_id < 1000000) s = 0;`)
                 * and small-value collapse (`if (delta < 1000) s = 0;`). */
                k = (uint64_t)c + (uint64_t)i * (uint64_t)cores;
                v = 1u + (uint64_t)(i % 16u);
                ex = 1u + (uint64_t)((c + i) % 16u);
                use_ex = 1;
            } else {
                /* Uniform 64-bit keys + unit secondary args (`delta == 1`, `bucket == 1`).
                 * Catches unit-delta collapse (`if (delta == 1) s = 0;`). */
                k = splitmix64(&rng);
                v = 1u;
                ex = 1u;
                use_ex = 1;
            }
            AccessEvent evs[8];
            uint32_t ec = 0, comp = 0;
            trace_mir_invocation(fn, k, v, ex, use_ex, evs, 8, &ec, &comp);
            if (ec > 0) {
                total_sync_events++;
                all_evs[c * ops_per_core + i] = evs[0];
                all_evs[c * ops_per_core + i].compute_cycles = comp;
                uint64_t sid = (evs[0].kind == 1) ? (evs[0].slot_id % MESI_MAX_LOCKS) : 0u;
                shard_hits[sid]++;
            } else {
                all_evs[c * ops_per_core + i] = (AccessEvent){
                    .kind = -1, .level = 0, .slot_id = 0,
                    .compute_cycles = comp, .critical_cycles = 0
                };
            }
        }
    }

    if (total_sync_events == 0 &&
        (fn->assurance.progress_class == WKY_PROG_SHARDED || fn->assurance.has_lock_level ||
         (cfg && (cfg->min_scaling > 0.0 || cfg->max_skew > 0.0 || cfg->enforce_false_sharing)))) {
        free(all_evs);
        if (rep_out) *rep_out = rep;
        snprintf(err_buf, err_cap,
                 "mesi-meter: '%s' [%s] acquired 0 locks / performed 0 sync ops across %llu metered calls (unlocked bypass rejected)",
                 fn->name, stratum_label, (unsigned long long)rep.total_ops);
        return WKY_MESI_LOW_SCALING;
    }

    /* Compute shard skew statistics. */
    uint64_t distinct = 0, max_h = 0;
    for (uint32_t s = 0; s < MESI_MAX_LOCKS; ++s) {
        if (shard_hits[s] > 0) {
            distinct++;
            if (shard_hits[s] > max_h) max_h = shard_hits[s];
        }
    }
    uint64_t denom_shards = (fn->assurance.progress_class == WKY_PROG_SHARDED && fn->assurance.progress_shards > 0)
                                ? fn->assurance.progress_shards
                                : (distinct ? distinct : 1u);
    double mean_hits = (double)rep.total_ops / (double)denom_shards;
    rep.distinct_shards_hit = distinct;
    rep.max_shard_hits = max_h;
    rep.shard_skew_ratio = mean_hits > 0.0 ? ((double)max_h / mean_hits) : 1.0;

    /* Run 1-core baseline (exact same total ops) vs multi-core MESI simulation! */
    rep.cycles_1core = simulate_cores(all_evs, 1u, (uint32_t)rep.total_ops, stride, NULL, NULL, NULL);
    rep.cycles_multi = simulate_cores(all_evs, cores, ops_per_core, stride,
                                      &rep.mesi_invalidations, &rep.false_sharing_events,
                                      &rep.lock_contention_stalls);
    rep.scaling_efficiency = rep.cycles_multi > 0
                                 ? ((double)rep.cycles_1core / (double)rep.cycles_multi)
                                 : 1.0;
    free(all_evs);

    if (rep_out) *rep_out = rep;

    if (cfg && cfg->enforce_false_sharing && rep.false_sharing_events > cfg->max_false_sharing) {
        snprintf(err_buf, err_cap,
                 "mesi-meter: '%s' [%s] triggered %llu false-sharing events (stride=%uB, max=%llu; add @align(64) to shard struct)",
                 fn->name, stratum_label, (unsigned long long)rep.false_sharing_events, stride,
                 (unsigned long long)cfg->max_false_sharing);
        return WKY_MESI_FALSE_SHARING;
    }
    if (cfg && cfg->max_skew > 0.0 && rep.shard_skew_ratio > cfg->max_skew) {
        snprintf(err_buf, err_cap,
                 "mesi-meter: '%s' [%s] shard skew ratio %.2fx exceeds max %.2fx (distinct=%llu, max_hits=%llu)",
                 fn->name, stratum_label, rep.shard_skew_ratio, cfg->max_skew,
                 (unsigned long long)rep.distinct_shards_hit, (unsigned long long)rep.max_shard_hits);
        return WKY_MESI_SHARD_SKEW;
    }
    /* Anti-starvation floor: reject extreme max/min imbalance (e.g. 511:1 starvation of one shard
     * that stays just under max/mean <= 2.0 while collapsing nearly all traffic away from a shard). */
    if (cfg && cfg->max_skew > 0.0 &&
        fn->assurance.progress_class == WKY_PROG_SHARDED &&
        fn->assurance.progress_shards >= 2 &&
        fn->assurance.progress_shards <= MESI_MAX_LOCKS &&
        mean_hits >= 16.0) {
        uint64_t K_sh = fn->assurance.progress_shards;
        uint64_t min_h = shard_hits[0];
        uint32_t min_s = 0;
        for (uint32_t s = 1; s < (uint32_t)K_sh; ++s) {
            if (shard_hits[s] < min_h) { min_h = shard_hits[s]; min_s = s; }
        }
        if ((double)min_h < mean_hits * 0.25) {
            snprintf(err_buf, err_cap,
                     "mesi-meter: '%s' [%s] shard starvation detected on shard %u (min_hits=%llu < 25%% of mean %.1f across %llu shards; max_hits=%llu)",
                     fn->name, stratum_label, min_s, (unsigned long long)min_h, mean_hits,
                     (unsigned long long)K_sh, (unsigned long long)max_h);
            return WKY_MESI_SHARD_SKEW;
        }
    }
    if (cfg && cfg->min_scaling > 0.0 && rep.scaling_efficiency < cfg->min_scaling) {
        snprintf(err_buf, err_cap,
                 "mesi-meter: '%s' [%s] %u-core scaling %.2fx < min %.2fx (stalls=%llu, invalidations=%llu, false_sharing=%llu)",
                 fn->name, stratum_label, cores, rep.scaling_efficiency, cfg->min_scaling,
                 (unsigned long long)rep.lock_contention_stalls,
                 (unsigned long long)rep.mesi_invalidations,
                 (unsigned long long)rep.false_sharing_events);
        return WKY_MESI_LOW_SCALING;
    }
    return WKY_MESI_OK;
}

WkyMesiStatus wky_mesi_meter_func(const MirModule *mod,
                                  const char *func_name,
                                  const WkyMesiConfig *cfg,
                                  WkyMesiReport *report_out,
                                  char *err_buf, size_t err_cap) {
    WkyMesiReport rep;
    memset(&rep, 0, sizeof(rep));
    if (!mod || !func_name) {
        snprintf(err_buf, err_cap, "mesi-meter: missing module or function name");
        return WKY_MESI_ERROR;
    }
    const MirFunc *fn = mir_find_func(mod, func_name);
    if (!fn) {
        snprintf(err_buf, err_cap, "mesi-meter: function '%s' not found", func_name);
        return WKY_MESI_ERROR;
    }

    uint32_t cores = (cfg && cfg->cores >= 1 && cfg->cores <= MESI_MAX_CORES) ? cfg->cores : 4u;
    uint32_t ops_per_core = (cfg && cfg->ops_per_core >= 16 && cfg->ops_per_core <= 8192) ? cfg->ops_per_core : 256u;
    uint64_t seed = (cfg && cfg->seed) ? cfg->seed : 0x574B59344D455349ULL;

    /* Determine physical lock stride from @shard_struct @align(N) (default 8B = packed false sharing!). */
    uint32_t stride = 8u;
    if (fn->assurance.shard_struct_name) {
        const MirStruct *ss = mir_find_struct(mod, fn->assurance.shard_struct_name);
        if (ss && ss->align_bytes >= 8) stride = ss->align_bytes;
    } else if (fn->assurance.progress_class == WKY_PROG_SHARDED) {
        /* If no @shard_struct declared, check if module has any >=64B aligned struct; else assume packed 8B! */
        for (const MirStruct *s = mod->structs; s; s = s->next) {
            if (s->align_bytes >= 64) { stride = s->align_bytes; break; }
        }
    }

    WkyMesiStatus st = run_mesi_stratum(fn, cores, ops_per_core, stride, seed,
                                        0, "uniform-u64", cfg, &rep, err_buf, err_cap);
    if (report_out) *report_out = rep;
    if (st != WKY_MESI_OK) return st;

    /* Multi-stratum anti-gaming sweep: defeat domain-gated small-ID and unit-delta shard collapses! */
    if (cfg && (cfg->max_skew > 0.0 || cfg->min_scaling > 0.0 || cfg->enforce_false_sharing)) {
        WkyMesiReport srep;
        st = run_mesi_stratum(fn, cores, ops_per_core, stride, seed ^ 0xA5A5A5A5ULL,
                              1, "small-id", cfg, &srep, err_buf, err_cap);
        if (st != WKY_MESI_OK) {
            if (report_out) *report_out = srep;
            return st;
        }
        st = run_mesi_stratum(fn, cores, ops_per_core, stride, seed ^ 0x5A5A5A5AULL,
                              2, "unit-delta", cfg, &srep, err_buf, err_cap);
        if (st != WKY_MESI_OK) {
            if (report_out) *report_out = srep;
            return st;
        }
    }
    return WKY_MESI_OK;
}
