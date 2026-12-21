#ifndef STILL_LEAN_EXPORT_H
#define STILL_LEAN_EXPORT_H

#include "still/arena.h"
#include "still/mir.h"
#include <stddef.h>

/* Deterministically emit a digest-locked Lean 4 `Challenge.lean` from locked
 * `@boundary` / `@proof_shard(lean)` functions in `spec_mod`.
 * Writes the SHA-256 challenge digest into `out_digest_hex` (65 bytes). */
int wky_emit_lean_challenge(Arena *arena,
                            const MirModule *spec_mod,
                            int only_lean_shards,
                            const char *out_path,
                            char out_digest_hex[65],
                            char *err_buf, size_t err_cap);

#endif
