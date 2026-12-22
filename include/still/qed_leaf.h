#ifndef STILL_QED_LEAF_H
#define STILL_QED_LEAF_H

#include "still/arena.h"
#include <stddef.h>
#include <stdint.h>

typedef enum {
    WKY_QED_OK = 0,
    WKY_QED_DIGEST_MISMATCH = 1,
    WKY_QED_LOGICAL_AXIOM_VIOLATION = 2,
    WKY_QED_COMPILED_EXEC_VIOLATION = 3,
    WKY_QED_PIN_TAMPERED = 4,
    WKY_QED_CHECKER_REJECTED = 5,
    WKY_QED_CHECKER_MISSING = 6
} WkyQedStatus;

typedef enum {
    WKY_TIER_L0 = 0,
    WKY_TIER_L1 = 1,
    WKY_TIER_L2 = 2
} WkyCheckTier;

typedef struct {
    const char *challenge_path;   /* locked Challenge.lean emitted from *-spec */
    const char *candidate_path;   /* candidate proof .lean / .ndjson file */
    const char *challenge_module; /* optional .olean module name for --compare */
    const char *candidate_module; /* optional .olean module name for L1/L2 env audit + con-leche/con-ron */
    const char *lean_search_path; /* colon-separated LEAN_PATH for .olean audit & checkers */
    const char *env_audit_script; /* path to scripts/wky_lean_env_audit.lean */
    const char *pins_path;        /* optional SHA-256 pins file for workspace integrity */
    const char *cpc_sig_path;     /* optional Cpc.eo path to pin-verify (auto-checked if present) */
    const char *axioms_json_path; /* optional Lean print-axioms report */
    WkyCheckTier tier;
    int require_external_checkers;
} WkyQedConfig;

typedef struct {
    char challenge_sha256[65];
    char cpc_tree_sha256[65];
    uint32_t logical_violations;
    uint32_t compiled_violations;
    uint32_t pins_checked;
    int env_audit_status; /* -1 skipped/missing, 0 pass, 1 fail */
    int con_leche_status; /* -1 missing, 0 pass, 1 fail */
    int con_ron_status;
    int con_agua_status;
    int lake_paranoid_status;
    /* .wky source provenance parsed from `-- wky-src:` comments on failure. */
    char wky_src_file[256];
    uint32_t wky_src_line;
    uint32_t wky_src_col;
    char wky_src_fn[128];
} WkyQedReport;

/* Execute the QED_LEAF-style dual-ledger release gate:
 *   1. Pre-run workspace & pin SHA-256 integrity verification (`pins_path`)
 *   2. Pre-run Challenge.lean digest lock check
 *   3. L0 fast source-text prefilter (ban sorry/sorryAx/admit/axiom/ofReduceBool/trustCompiler
 *      and implemented_by/extern/csimp/native_decide/unsafe/partial/bv_decide/run_meta/run_tac/initialize)
 *   4. L1/L2 post-elaboration Lean Environment audit (`wky_lean_env_audit.lean` inspecting
 *      transitive axiom closure + compiled-execution ledger across all imported candidate modules)
 *   5. Multi-runtime external checker orchestration (`con-leche --olean --compare`,
 *      `con-ron --olean --compare`, `con-agua`, `lake check --paranoid`) */
WkyQedStatus wky_qed_leaf_run(Arena *arena,
                              const WkyQedConfig *cfg,
                              WkyQedReport *report_out,
                              char *err_buf, size_t err_cap);

#endif
