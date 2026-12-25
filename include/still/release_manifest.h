#ifndef STILL_RELEASE_MANIFEST_H
#define STILL_RELEASE_MANIFEST_H

#include "still/arena.h"
#include "still/contract_check.h"
#include "still/mir.h"
#include "still/package.h"
#include <stddef.h>
#include <stdint.h>

typedef enum {
    WKY_REL_OK = 0,
    WKY_REL_POLICY_VIOLATION,
    WKY_REL_IO_ERROR
} WkyReleaseStatus;

typedef struct WkyReleasePolicy {
    const char *path;
    char sha256_hex[65];
    int has_max_stack_bytes;
    uint64_t max_stack_bytes;
    int has_allow_effects;
    uint32_t allow_effects_mask;
    int allow_trusted_extern;
    int allow_unsafe;
    int allow_abort_on_oom;
    int allow_draft;
    int allow_asm_verified;
    int forbid_incomplete_generics;
    const char *owner;
    const char *approved_externs[64];
    uint32_t approved_extern_count;
} WkyReleasePolicy;

typedef struct WkyReleaseOpts {
    const char *still_version;
    const char *source_file;
    const char *source_sha256;
    const char *artifact_path;
    const char *target_triple;
    const char *manifest_out_path;
    int opt_level;
    int release_mode;
    int has_package;
    const WkyPackage *package;
    const char *spec_mir_sha256;
    const WkyReleasePolicy *policy;
    const WkyContractCacheStats *cache_stats;
    int cache_enabled;
    int concurrency_checked;
    int asm_gate_checked;
} WkyReleaseOpts;

/* Load and validate an optional TOML-style release policy file.
 * Fails closed on unknown keys, malformed integers, or unreadable files. */
int wky_release_policy_load(Arena *arena, const char *path,
                            WkyReleasePolicy *out,
                            char *err_buf, size_t err_cap);

/* Evaluate mandatory release policy checks against verified MirModule evidence,
 * bind the exact artifact SHA-256, and optionally write the canonical JSON
 * release manifest (`wky_release_manifest_v1`).
 * Always prints `manifest_sha256` into `manifest_sha_out` when written. */
WkyReleaseStatus wky_release_enforce_and_emit(Arena *arena,
                                              const MirModule *mod,
                                              const WkyReleaseOpts *opts,
                                              char manifest_sha_out[65],
                                              char *err_buf, size_t err_cap);

#endif
