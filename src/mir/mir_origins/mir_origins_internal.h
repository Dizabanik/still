#pragma once
/* Auto-split internal header for src/mir/mir_origins.c (verbatim declarations). */


#include "still/mir.h"
#include <stdio.h>
#include <string.h>

/* Pure syntactic, decidable, monotone two-slot origin & borrow checker.
 * Zero SMT calls, zero slot(k) annotations, zero vec(mut Elem).
 *
 * Two-slot invariant per local `v`:
 *   - ref_origin[v]:  the root object(s) borrowed by `v` itself (e.g. `mut vec(Tok) r` -> {outer}).
 *   - elem_origin[v]: the read-only origins stored inside `v` (e.g. views held inside `outer`).
 * Any `VEC_PUSH`, `ORIGIN_JOIN`, or `holds(dst <- src)` write through `dst` propagates
 * `elem_origin(src)` back into `elem_origin[root]` for EVERY `mut` root in `ref_origin[dst]`
 * transitively—eliminating dangling UAF escapes even after the `mut` borrow itself is dead. */
typedef struct {
    MirOriginSet *ref_origin;   /* length = local_count */
    MirOriginSet *elem_origin;  /* length = local_count */
    uint32_t *suspended_by;     /* root -> active `with (mut ... as name)` borrower or MIR_NO_LOCAL */
    unsigned char *ended_loans; /* length = local_count */
    uint32_t *loan_line;        /* source line where local's active loan/origin was created */
    uint32_t *loan_col;         /* source col where local's active loan/origin was created */
    uint32_t local_count;
} OrigEnv;
typedef struct {
    const MirFunc *fn;
    unsigned char *captures;
} RawCapture;
enum { CAPTURE_RETAIN = 1, CAPTURE_RETURN = 2, CAPTURE_UNKNOWN = 4 };
typedef struct {
    RawCapture *entries;
    uint32_t count;
    RawCapture *summary;
    int changed;
} RawCapturePass;

/* Cross-unit internal linkage declarations. */
int can_contain_raw_pointer(const MirModule *m, const MirType *type, unsigned depth);
int carries_address(const MirModule *m, const MirType *type);
void check_call_global_loans(Arena *arena, const MirModule *m, const MirFunc *fn,
                                    const MirInst *in, const MirFunc *callee, const OrigEnv *env,
                                    const unsigned char *live_after, MirDiagList *diags);
void check_cleanup_global_loans(Arena *arena, const MirModule *m, const MirFunc *fn,
                                       const MirInst *in, const OrigEnv *env,
                                       const unsigned char *live_after, MirDiagList *diags);
void check_lock_conflict(const MirFunc *fn, const OrigEnv *env,
                                const unsigned char *live_after,
                                const MirPath *target, int is_write,
                                uint32_t ignore_local, uint32_t line, uint32_t col,
                                MirDiagList *diags);
void check_lock_conflict_ex(const MirFunc *fn, const OrigEnv *env,
                                   const unsigned char *live_after,
                                   const MirPath *target, int is_write, int is_reset,
                                   uint32_t ignore_local, uint32_t line, uint32_t col,
                                   MirDiagList *diags);
int is_arena_invalidate_fn(const MirModule *m, const MirFunc *callee);
int origin_set_has_alloc_origin(const MirOriginSet *os);
int type_carries_alloc_origin(const MirModule *m, const MirType *ty);
void check_not_suspended(const MirFunc *fn, const OrigEnv *env, uint32_t root_local,
                                uint32_t allowed_borrower, uint32_t line, uint32_t col,
                                MirDiagList *diags);
void collect_combined_origins(Arena *arena, const OrigEnv *env, uint32_t local_id,
                                     MirOriginSet *out);
void collect_value_origins(Arena *arena, const MirModule *m, const MirFunc *fn,
                                  const OrigEnv *env, const MirPath *path, MirOriginSet *out);
void compute_live_out(Arena *arena, const MirFunc *fn,
                             unsigned char ***live_in_out, unsigned char ***live_out_out,
                             uint32_t bytes);
int copies_raw_memory(const MirFunc *fn);
uint32_t count_eligible_from_params(const MirModule *m, const MirFunc *fn,
                                           uint32_t *single_idx);
const RawCapture *find_capture(const RawCapturePass *pass, const MirFunc *fn);
void inst_use_def(const MirInst *in, unsigned char *use, unsigned char *def, uint32_t lc);
int is_integer_storage(const MirType *type);
OrigEnv oenv_clone(Arena *arena, const OrigEnv *src);
int oenv_merge(Arena *arena, OrigEnv *dst, const OrigEnv *inc);
int origin_allowed_by_from(const MirModule *m, const MirFunc *fn, const MirOrigin *o);
int origin_allowed_by_holds(const MirFunc *fn, uint32_t dst_param,
                                   const MirOrigin *o, const OrigEnv *entry_env);
int param_index_for_local(const MirFunc *fn, uint32_t local_id);
int paths_syntactically_overlap(const MirPath *a, const MirPath *b);
void propagate_elem_origin(Arena *arena, OrigEnv *env, uint32_t dst_local,
                                  const MirOriginSet *new_os);
void record_capture(RawCapturePass *pass, const MirFunc *fn, const MirInst *in,
                            const MirOriginSet *origins, unsigned char kind, const char *reason,
                            MirDiagList *diags);
int retains_origins(const MirModule *m, const MirType *type);
void transfer_origin_block(Arena *arena, const MirModule *m, const MirFunc *fn,
                                  const MirBlock *blk, OrigEnv *env,
                                  const unsigned char *block_live_out, uint32_t bytes,
                                  const OrigEnv *entry_env,
                                  MirDiagList *diags, RawCapturePass *capture, int report);
void transfer_raw_copy(Arena *arena, OrigEnv *env, const MirFunc *fn, const MirInst *in,
                              RawCapturePass *pass, int report, MirDiagList *diags);
int value_path_has_origin(const MirModule *m, const MirFunc *fn, const MirPath *path);
