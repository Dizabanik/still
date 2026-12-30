#pragma once
/* Auto-split internal header for src/verify/concurrency_check.c (verbatim declarations). */

#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif

#include "still/concurrency_check.h"
#include "still/alethe_carcara.h"
#include "still/delta_expr.h"
#include <ctype.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* --- Pass 1: Inter-procedural lock summary (min/max acquired levels & global-lock flag) --- */
typedef struct {
    const MirFunc *fn;
    uint64_t acq_mask;
    uint32_t min_lvl;
    uint32_t max_lvl;
    int has_any_lock;
    int has_global_lock;
    int has_wait_op; /* channel send/recv, task scope/spawn/join, atomic_wait (forbidden under lock & in @total) */
    int has_blocking; /* blocking op forbidden while holding any lock (excludes ordered mutex lock acquisition) */
    int has_alloc;
    int has_syscall;
    int has_indirect_call;
    int color; /* 0=unvisited, 1=visiting, 2=done */
} FnLockSummary;
typedef struct {
    const char *sym;
    DxSort sort;
    int valid;
    int has_param;   /* depends on at least one external function parameter */
    int pure_param;  /* built strictly from function params + constants + pure ops */
} ConcSym;

/* Cross-unit internal linkage declarations. */
int callee_writes_param_any(const MirModule *mod, const MirFunc *fn,
                                   uint32_t param_idx, uint32_t depth);
int cfg_find_back_edges(const MirFunc *fn, uint32_t u, unsigned char *color,
                               uint32_t *be_src, uint32_t *be_dst, uint32_t *be_cnt, uint32_t max_be);
WkyConcStatus check_cas_semantic_progress(Arena *arena, const MirFunc *fn,
                                                 const unsigned char *in_loop,
                                                 uint32_t hdr, uint32_t cas_bb, uint32_t cas_ii,
                                                 uint32_t cas_target,
                                                 char *err_buf, size_t err_cap);
WkyConcStatus check_func_locks_and_lin(Arena *arena, const MirModule *mod, const MirFunc *fn,
                                              FnLockSummary *summaries, uint32_t sum_n,
                                              WkyConcReport *rep,
                                              char *err_buf, size_t err_cap);
WkyConcStatus check_lock_and_wait_free(Arena *arena, const MirModule *mod,
                                              const MirFunc *fn,
                                              FnLockSummary *summaries, uint32_t sum_n,
                                              WkyConcReport *rep,
                                              char *err_buf, size_t err_cap);
WkyConcStatus check_seqcst_policy(const MirFunc *fn, WkyConcReport *rep,
                                  char *err_buf, size_t err_cap);
WkyConcStatus check_happens_before(Arena *arena, const MirModule *mod,
                                   const MirFunc *fn, WkyConcReport *rep,
                                   char *err_buf, size_t err_cap);
void collect_loop_blocks(const MirFunc *fn, uint32_t hdr, uint32_t src, unsigned char *in_loop);
WkyConcStatus compute_lock_summary_dfs(const MirModule *mod,
                                              FnLockSummary *arr, uint32_t n,
                                              FnLockSummary *cur,
                                              char *err_buf, size_t err_cap);
int conc_bv_sort(const MirType *t, DxSort *out);
const char *conc_coerce_bv(Arena *a, const ConcSym *v, DxSort dst);
int extract_z3_val(const char *ce_str, const char *var_name, DxSort sort,
                          char *smt_lit_out, size_t cap);
FnLockSummary *find_summary(FnLockSummary *arr, uint32_t n, const char *name);
const char *fmt_s(Arena *a, const char *fmt, ...);
int sharded_forbidden_dfs(Arena *arena, const MirModule *mod, const MirFunc *fn,
                                 const MirFunc **stack, uint32_t depth,
                                 char *why_buf, size_t why_cap);
