#ifndef STILL_LEAN_EXPORT_H
#define STILL_LEAN_EXPORT_H

#include "still/arena.h"
#include "still/mir.h"
#include "still/delta_expr.h"
#include <stddef.h>
#include <stdio.h>

/* Deterministically emit a digest-locked Lean 4 `Challenge.lean` from locked
 * `@boundary` / `@proof_shard(lean)` functions in `spec_mod`.
 * Writes the SHA-256 challenge digest into `out_digest_hex` (65 bytes). */
int wky_emit_lean_challenge(Arena *arena,
                            const MirModule *spec_mod,
                            int only_lean_shards,
                            const char *out_path,
                            char out_digest_hex[65],
                            char *err_buf, size_t err_cap);

/* Aeneas-style MIR -> pure functional Lean 4 model extractor.
 * Translates safe Whisky MIR functions (including structs, recursive owner/heap
 * enums, fixed arrays as Vector, slices/vecs as List, mut/out borrows as
 * state-passing return tuples, checked arithmetic/bounds in WResult, and
 * structured branches/loops) into total, sorry-free Lean 4 definitions plus
 * contract specifications. Writes SHA-256 model digest to `out_digest_hex`. */
int wky_emit_lean_model(Arena *arena,
                        const MirModule *mod,
                        const char *out_path,
                        char out_digest_hex[65],
                        char *err_buf, size_t err_cap);

/* Fallback must check a specific proposition. Standalone model proofs
 * deliberately leave the choice of theorem to the user. */
typedef struct {
    const char *theorem;
    const char *prop;
    char *receipt; /* 65-byte output buffer for the checked proof digest */
} WkyLeanGoal;

const char *wky_lean_termination_goal(Arena *arena, const MirModule *mod, const MirFunc *fn);
int wky_verify_lean_goal_cached(const char *model_path, const char *proof_path,
                                const WkyLeanGoal *goal, const char *cache_dir,
                                int use_cache, int *cache_hit_out,
                                char *err_buf, size_t err_cap);

/* Verify a user-supplied Lean 4 proof file against an extracted model with
 * SHA-256 incremental proof caching (keyed by checker version, MIR SHA-256,
 * model SHA-256, proof SHA-256, and Lean version). Audits that no sorryAx,
 * ofReduceBool, trustCompiler, or custom axioms appear in any theorem. */
int wky_verify_lean_model_cached(Arena *arena,
                                 const MirModule *mod,
                                 const char *model_path,
                                 const char *proof_path,
                                 const char *cache_dir,
                                 int use_cache,
                                 int *cache_hit_out,
                                 char *err_buf, size_t err_cap);

/* Shared DX -> Lean 4 proposition/binding helpers (used by lean_export.c and
 * lean_model_export.c so contract translation stays unified). */
void wky_lean_emit_dx_prop(FILE *f, const DxNode *n);
int wky_lean_dx_uses_var(const DxNode *n, const char *name);
int wky_lean_dx_all_bound(const DxNode *n, const DxVar *vars, uint32_t vc,
                          const char **bad_out);

#endif
