#include "qed_leaf_internal.h"

WkyQedStatus wky_qed_leaf_run(Arena *arena,
                              const WkyQedConfig *cfg,
                              WkyQedReport *report_out,
                              char *err_buf, size_t err_cap) {
    (void)arena;
    WkyQedReport rep;
    memset(&rep, 0, sizeof(rep));
    rep.env_audit_status = -1;
    rep.con_leche_status = -1;
    rep.con_ron_status = -1;
    rep.con_agua_status = -1;
    rep.lake_paranoid_status = -1;

    /* 1. Pre-run Workspace & Pin Integrity Check (before touching candidate code). */
    if (cfg->pins_path) {
        if (!verify_pins_file(cfg->pins_path, &rep.pins_checked, err_buf, err_cap)) {
            if (report_out) *report_out = rep;
            return WKY_QED_PIN_TAMPERED;
        }
    }
    /* 1b. Pre-run Cpc.eo + transitive signature tree SHA-256 integrity check. */
    {
        char sig_buf[1280];
        if (cfg->cpc_sig_path) {
            if (!wky_cpc_find_sig_path(cfg->cpc_sig_path, sig_buf, sizeof(sig_buf))) {
                snprintf(err_buf, err_cap,
                         "QED_LEAF pin integrity FAILED: missing Cpc.eo at '%s'",
                         cfg->cpc_sig_path);
                if (report_out) *report_out = rep;
                return WKY_QED_PIN_TAMPERED;
            }
            if (!wky_cpc_verify_sig_pin(sig_buf, NULL, rep.cpc_tree_sha256, err_buf, err_cap)) {
                if (report_out) *report_out = rep;
                return WKY_QED_PIN_TAMPERED;
            }
            rep.pins_checked++;
        } else if (wky_cpc_find_sig_path(NULL, sig_buf, sizeof(sig_buf))) {
            if (!wky_cpc_verify_sig_pin(sig_buf, NULL, rep.cpc_tree_sha256, err_buf, err_cap)) {
                if (report_out) *report_out = rep;
                return WKY_QED_PIN_TAMPERED;
            }
            rep.pins_checked++;
        }
    }

    /* 2. Pre-run Challenge.lean Digest Lock Check. */
    if (cfg->challenge_path) {
        char *ch_raw = read_file(cfg->challenge_path);
        const char *hdr = strstr(ch_raw, "ChallengeSHA256:");
        if (hdr) {
            hdr += 16;
            while (*hdr && isspace((unsigned char)*hdr)) hdr++;
            if (strlen(hdr) < 64) {
                free(ch_raw);
                snprintf(err_buf, err_cap, "QED_LEAF: truncated ChallengeSHA256 header");
                if (report_out) *report_out = rep;
                return WKY_QED_DIGEST_MISMATCH;
            }
            char declared[65];
            memcpy(declared, hdr, 64);
            declared[64] = '\0';
            /* Hash the body following the header blank line to match lean_export.c. */
            const char *body = strstr(ch_raw, "namespace Whisky.Challenge");
            if (!body) {
                free(ch_raw);
                snprintf(err_buf, err_cap, "QED_LEAF: malformed Challenge.lean (missing namespace Whisky.Challenge)");
                return WKY_QED_DIGEST_MISMATCH;
            }
            still_sha256_hex((const unsigned char *)body, strlen(body), rep.challenge_sha256);
            if (strcmp(declared, rep.challenge_sha256) != 0) {
                free(ch_raw);
                snprintf(err_buf, err_cap,
                         "QED_LEAF: Challenge.lean digest lock BROKEN (declared %.16s..., computed %.16s...)",
                         declared, rep.challenge_sha256);
                if (report_out) *report_out = rep;
                return WKY_QED_DIGEST_MISMATCH;
            }
        } else {
            still_sha256_hex((const unsigned char *)ch_raw, strlen(ch_raw), rep.challenge_sha256);
        }
        free(ch_raw);
    }

    /* 3. Dual-Ledger Scan on Candidate Lean Proof Source (skipped for pre-exported .ndjson kernel streams). */
    if (cfg->candidate_path && !has_suffix(cfg->candidate_path, ".ndjson")) {
        char *raw = read_file(cfg->candidate_path);
        if (cfg->challenge_path && rep.challenge_sha256[0]) {
            /* Enforce mandatory, UNIQUE standalone `-- ChallengeSHA256: <64-hex>` line comment
             * outside `/- ... -/` block comments! Rejects block-comment-hidden, missing,
             * mismatched, or duplicate headers. */
            int lock_count = 0, mismatch = 0, hidden = 0, after_code = 0;
            scan_challenge_sha256_headers(raw, rep.challenge_sha256,
                                          &lock_count, &mismatch, &hidden, &after_code);
            if (hidden) {
                free(raw);
                snprintf(err_buf, err_cap,
                         "QED_LEAF: ChallengeSHA256 header cannot be placed inside a `/- ... -/` block comment (use a standalone `-- ChallengeSHA256: <hex>` line)");
                if (report_out) *report_out = rep;
                return WKY_QED_DIGEST_MISMATCH;
            }
            if (after_code) {
                free(raw);
                snprintf(err_buf, err_cap,
                         "QED_LEAF: ChallengeSHA256 header must appear at top of file before any Lean code/imports");
                if (report_out) *report_out = rep;
                return WKY_QED_DIGEST_MISMATCH;
            }
            if (mismatch) {
                free(raw);
                snprintf(err_buf, err_cap,
                         "QED_LEAF: candidate proof references mismatched or malformed ChallengeSHA256");
                if (report_out) *report_out = rep;
                return WKY_QED_DIGEST_MISMATCH;
            }
            if (lock_count == 0) {
                free(raw);
                snprintf(err_buf, err_cap,
                         "QED_LEAF: candidate proof missing mandatory ChallengeSHA256 digest lock header");
                if (report_out) *report_out = rep;
                return WKY_QED_DIGEST_MISMATCH;
            }
            if (lock_count > 1) {
                free(raw);
                snprintf(err_buf, err_cap,
                         "QED_LEAF: candidate proof contains duplicate ChallengeSHA256 headers (%d found; exactly 1 required)",
                         lock_count);
                if (report_out) *report_out = rep;
                return WKY_QED_DIGEST_MISMATCH;
            }
        }
        char *clean = strip_lean_comments_and_strings(raw);
        free(raw);
        if (!clean) return WKY_QED_CHECKER_REJECTED;

        /* 3a. Logical Axiom Ledger */
        static const char *const bad_logical[] = {
            "sorry", "sorryAx", "admit", "axiom",
            "Lean.ofReduceBool", "Lean.ofReduceNat", "ofReduceNat",
            "Lean.trustCompiler", "skipKernelTC", "axiomDecl", NULL
        };
        for (int i = 0; bad_logical[i]; ++i) {
            if (contains_word(clean, bad_logical[i])) {
                rep.logical_violations++;
                snprintf(err_buf, err_cap,
                         "QED_LEAF Logical Axiom Ledger REJECTED '%s' in '%s'",
                         bad_logical[i], cfg->candidate_path);
                attach_wky_provenance(cfg, clean, &rep, err_buf, err_cap);
                free(clean);
                if (report_out) *report_out = rep;
                return WKY_QED_LOGICAL_AXIOM_VIOLATION;
            }
        }

        /* 3b. Compiled Execution & Build-Time Metaprogramming Ledger
         *     Always blocks `#eval` / `addDecl` / `runParserCategory` (prevents arbitrary
         *     build-time execution & silent axiom injection BEFORE `lean` runs!). */
        if (strstr(clean, "#eval") != NULL) {
            rep.compiled_violations++;
            snprintf(err_buf, err_cap,
                     "QED_LEAF Compiled Execution Ledger REJECTED '#eval' (build-time code execution forbidden) in '%s'",
                     cfg->candidate_path);
            attach_wky_provenance(cfg, clean, &rep, err_buf, err_cap);
            free(clean);
            if (report_out) *report_out = rep;
            return WKY_QED_COMPILED_EXEC_VIOLATION;
        }
        static const char *const bad_compiled[] = {
            "implemented_by", "extern", "csimp", "native_decide",
            "unsafe", "partial", "bv_decide", "run_meta",
            "run_tac", "initialize", "builtin_init", "addDecl", "runParserCategory",
            "dbg_trace", "dbgTrace", "dbgTraceVal", "dbgTraceIfShared",
            "_unsafe_rec", "_boxed", "_redArg", "_cstage1", "_cstage2", "_sunfold", NULL
        };
        for (int i = 0; bad_compiled[i]; ++i) {
            if (contains_word(clean, bad_compiled[i])) {
                rep.compiled_violations++;
                snprintf(err_buf, err_cap,
                         "QED_LEAF Compiled Execution Ledger REJECTED '%s' in '%s'",
                         bad_compiled[i], cfg->candidate_path);
                attach_wky_provenance(cfg, clean, &rep, err_buf, err_cap);
                free(clean);
                if (report_out) *report_out = rep;
                return WKY_QED_COMPILED_EXEC_VIOLATION;
            }
        }
        /* Extra strict L0 prefilter checks (runs BEFORE `lean` elaboration to prevent
         * build-time code execution via `import Lean` / `elab` / `macro` / `IO`, while
         * L1/L2 also audit the elaborated `.olean` environment across transitive imports). */
        if (cfg->tier == WKY_TIER_L0) {
            if (strstr(clean, "+native") != NULL) {
                rep.logical_violations++;
                snprintf(err_buf, err_cap,
                         "QED_LEAF Logical Axiom Ledger REJECTED 'decide +native' in '%s'",
                         cfg->candidate_path);
                free(clean);
                if (report_out) *report_out = rep;
                return WKY_QED_LOGICAL_AXIOM_VIOLATION;
            }
            if (contains_forbidden_option(clean)) {
                rep.logical_violations++;
                snprintf(err_buf, err_cap,
                         "QED_LEAF Logical Axiom Ledger REJECTED forbidden `set_option` (debug.*/warningAsError/maxHeartbeats/linter.*) in '%s'",
                         cfg->candidate_path);
                free(clean);
                if (report_out) *report_out = rep;
                return WKY_QED_LOGICAL_AXIOM_VIOLATION;
            }
            if (contains_challenge_namespace_shadow(clean)) {
                rep.logical_violations++;
                snprintf(err_buf, err_cap,
                         "QED_LEAF Logical Axiom Ledger REJECTED `namespace Challenge` shadowing in '%s'",
                         cfg->candidate_path);
                free(clean);
                if (report_out) *report_out = rep;
                return WKY_QED_LOGICAL_AXIOM_VIOLATION;
            }
            if (contains_forbidden_attr(clean)) {
                rep.compiled_violations++;
                snprintf(err_buf, err_cap,
                         "QED_LEAF Compiled Execution Ledger REJECTED forbidden attribute (`@[init]`/`@[builtin_init]`/`@[export]`) in '%s'",
                         cfg->candidate_path);
                free(clean);
                if (report_out) *report_out = rep;
                return WKY_QED_COMPILED_EXEC_VIOLATION;
            }
            static const char *const bad_l0_bangs[] = {
                "println!", "print!", "eprintln!", "eprint!", "panic!", "unreachable!", NULL
            };
            for (int i = 0; bad_l0_bangs[i]; ++i) {
                if (strstr(clean, bad_l0_bangs[i]) != NULL) {
                    rep.compiled_violations++;
                    snprintf(err_buf, err_cap,
                             "QED_LEAF Compiled Execution Ledger REJECTED '%s' in '%s'",
                             bad_l0_bangs[i], cfg->candidate_path);
                    free(clean);
                    if (report_out) *report_out = rep;
                    return WKY_QED_COMPILED_EXEC_VIOLATION;
                }
            }
            if (contains_forbidden_import(clean)) {
                rep.compiled_violations++;
                snprintf(err_buf, err_cap,
                         "QED_LEAF Compiled Execution Ledger REJECTED forbidden meta/compiler import ('import Lean' / 'Init.Meta' / 'BVDecide') in '%s'",
                         cfg->candidate_path);
                free(clean);
                if (report_out) *report_out = rep;
                return WKY_QED_COMPILED_EXEC_VIOLATION;
            }
            static const char *const bad_l0_meta[] = {
                "elab", "elab_rules", "macro", "macro_rules",
                "syntax", "syntax_rules", "declare_syntax_cat",
                "elabCommand", "CommandElabM", "TermElabM", "MetaM", "CoreM",
                "setImplementedBy", "addEntry", "externAttr",
                "regularInitAttr", "builtinInitAttr", "builtin_initialize",
                "modifyEnv", "setEnv", "IO", "System",
                "mkStr1", "mkSimple",
                "byAsSorry", "proofAsSorry", "native", "BVDecide",
                "bv_normalize", "meta", "run_cmd", "run_elab", "opaque",
                "command_elab", "term_elab", "tactic_elab", "attr_elab",
                "implementedByAttr", "CommandElab", "TermElab",
                "setParam", "initFn", "Lean.Elab", "Lean.Compiler", NULL
            };
            for (int i = 0; bad_l0_meta[i]; ++i) {
                if (contains_word(clean, bad_l0_meta[i])) {
                    rep.compiled_violations++;
                    snprintf(err_buf, err_cap,
                             "QED_LEAF Compiled Execution Ledger REJECTED '%s' in '%s'",
                             bad_l0_meta[i], cfg->candidate_path);
                    free(clean);
                    if (report_out) *report_out = rep;
                    return WKY_QED_COMPILED_EXEC_VIOLATION;
                }
            }
        }
        free(clean);
    }

    if (cfg->axioms_json_path) {
        WkyQedStatus as = verify_axioms_report(cfg->axioms_json_path, err_buf, err_cap);
        if (as != WKY_QED_OK) {
            rep.logical_violations++;
            if (report_out) *report_out = rep;
            return as;
        }
    }

    /* 4. L1/L2 Sandboxed Fresh Lean Compilation + Post-Elaboration Environment Audit
     *    + Multi-Runtime External Checkers.
     *    NEVER trusts pre-built candidate/challenge `.olean` files from `--qed-search-path`:
     *    when a `.lean` candidate is supplied at L1/L2, compiles BOTH `Challenge.lean`
     *    (locked read-only `0444`) and the candidate `.lean` fresh inside an isolated
     *    temporary sandbox directory, putting the sandbox FIRST in `LEAN_PATH`. */
    char cout[8192];
    int missing_any = 0;

    char sandbox_dir[256] = "";
    int has_sandbox = 0;
    char eff_lp[6144] = "";
    char derived_cand_mod[256] = "";
    const char *eff_cand_mod = cfg->candidate_module;
    const char *eff_lp_ptr = cfg->lean_search_path;

    if (cfg->tier >= WKY_TIER_L1 && cfg->candidate_path && has_suffix(cfg->candidate_path, ".lean")) {
        if (!eff_cand_mod || !*eff_cand_mod) {
            derive_mod_from_path(cfg->candidate_path, derived_cand_mod, sizeof(derived_cand_mod));
            eff_cand_mod = derived_cand_mod;
        }
        if (tool_exists("lean")) {
            static unsigned long sb_seq = 0;
            int sb_ok = 0;
            for (int tries = 0; tries < 64; ++tries) {
                snprintf(sandbox_dir, sizeof(sandbox_dir), "/tmp/wky_qed_sandbox_%ld_%lu_%d",
                         (long)getpid(), ++sb_seq, tries);
                if (mkdir(sandbox_dir, 0700) == 0) { sb_ok = 1; break; }
            }
            if (!sb_ok) {
                snprintf(err_buf, err_cap, "QED_LEAF: failed creating isolated sandbox directory");
                if (report_out) *report_out = rep;
                return WKY_QED_CHECKER_REJECTED;
            }
            has_sandbox = 1;

            /* Resolve Lean sysroot libdir and isolate search path strictly to `<sandbox>:<sysroot>`
             * (copying any non-Challenge/non-Candidate helper `.olean`s into `<sandbox>` so
             * `con-leche`/`con-ron` never see duplicate module roots and pre-built Challenge or
             * Candidate `.olean`s in caller dirs are NEVER trusted). */
            char sys_libdir[1024] = "";
            {
                char *ld_argv[] = { "lean", "--print-libdir", NULL };
                if (run_checker_cmd(ld_argv, sys_libdir, sizeof(sys_libdir)) == 0) {
                    size_t l = strlen(sys_libdir);
                    while (l > 0 && (sys_libdir[l - 1] == '\n' || sys_libdir[l - 1] == '\r'))
                        sys_libdir[--l] = '\0';
                }
            }
            char ch_mod[256] = "";
            char ch_rel_src[320] = "", ch_rel_ol[320] = "";
            if (cfg->challenge_path && has_suffix(cfg->challenge_path, ".lean")) {
                if (cfg->challenge_module && *cfg->challenge_module)
                    snprintf(ch_mod, sizeof(ch_mod), "%s", cfg->challenge_module);
                else
                    derive_mod_from_path(cfg->challenge_path, ch_mod, sizeof(ch_mod));
                if (!module_to_relpath(ch_mod, ".lean", ch_rel_src, sizeof(ch_rel_src)) ||
                    !module_to_relpath(ch_mod, ".olean", ch_rel_ol, sizeof(ch_rel_ol))) {
                    rm_rf_dir(sandbox_dir);
                    snprintf(err_buf, err_cap, "QED_LEAF: invalid challenge module name '%s'", ch_mod);
                    if (report_out) *report_out = rep;
                    return WKY_QED_CHECKER_REJECTED;
                }
            }
            char cd_rel_src[320] = "", cd_rel_ol[320] = "";
            if (!module_to_relpath(eff_cand_mod, ".lean", cd_rel_src, sizeof(cd_rel_src)) ||
                !module_to_relpath(eff_cand_mod, ".olean", cd_rel_ol, sizeof(cd_rel_ol))) {
                rm_rf_dir(sandbox_dir);
                snprintf(err_buf, err_cap, "QED_LEAF: invalid candidate module name '%s'", eff_cand_mod);
                if (report_out) *report_out = rep;
                return WKY_QED_CHECKER_REJECTED;
            }
            if (cfg->lean_search_path && *cfg->lean_search_path) {
                char *sp_dup = strdup(cfg->lean_search_path);
                if (sp_dup) {
                    char *tok = strtok(sp_dup, ":");
                    while (tok) {
                        if (*tok && (!sys_libdir[0] || strcmp(tok, sys_libdir) != 0)) {
                            /* Check it's not Lean's stdlib directory (e.g. contains Init.olean + Lean.olean) */
                            char probe[1024];
                            snprintf(probe, sizeof(probe), "%s/Lean.olean", tok);
                            if (access(probe, R_OK) != 0) {
                                copy_helper_oleans_rec(tok, "", sandbox_dir, ch_rel_ol, cd_rel_ol);
                            } else if (!sys_libdir[0]) {
                                snprintf(sys_libdir, sizeof(sys_libdir), "%s", tok);
                            }
                        }
                        tok = strtok(NULL, ":");
                    }
                    free(sp_dup);
                }
            }
            if (sys_libdir[0]) snprintf(eff_lp, sizeof(eff_lp), "%s:%s", sandbox_dir, sys_libdir);
            else snprintf(eff_lp, sizeof(eff_lp), "%s", sandbox_dir);
            eff_lp_ptr = eff_lp;

            char root_flag[320];
            snprintf(root_flag, sizeof(root_flag), "--root=%s", sandbox_dir);

            /* Compile Challenge.lean fresh inside sandbox (read-only 0444). */
            char ch_dst_src[640] = "", ch_dst_ol[640] = "";
            char ch_ol_sha_before[65] = "";
            if (ch_rel_src[0]) {
                snprintf(ch_dst_src, sizeof(ch_dst_src), "%s/%s", sandbox_dir, ch_rel_src);
                snprintf(ch_dst_ol, sizeof(ch_dst_ol), "%s/%s", sandbox_dir, ch_rel_ol);
                if (!copy_file_ro(cfg->challenge_path, ch_dst_src)) {
                    rm_rf_dir(sandbox_dir);
                    snprintf(err_buf, err_cap, "QED_LEAF: failed staging read-only Challenge.lean into sandbox");
                    if (report_out) *report_out = rep;
                    return WKY_QED_CHECKER_REJECTED;
                }
                char *ch_argv[] = { "lean", root_flag, ch_dst_src, "-o", ch_dst_ol, NULL };
                if (run_checker_cmd_cwd(ch_argv, sandbox_dir, eff_lp_ptr, cout, sizeof(cout)) != 0) {
                    rm_rf_dir(sandbox_dir);
                    snprintf(err_buf, err_cap, "QED_LEAF: sandbox Challenge.lean compile FAILED: %.300s", cout);
                    if (report_out) *report_out = rep;
                    return WKY_QED_CHECKER_REJECTED;
                }
                chmod(ch_dst_ol, 0444);
                if (!file_sha256_hex(ch_dst_ol, ch_ol_sha_before)) {
                    rm_rf_dir(sandbox_dir);
                    snprintf(err_buf, err_cap, "QED_LEAF: failed hashing sandbox Challenge.olean");
                    if (report_out) *report_out = rep;
                    return WKY_QED_CHECKER_REJECTED;
                }
            }

            /* Compile candidate `.lean` fresh inside sandbox (read-only 0444). */
            char cd_dst_src[640], cd_dst_ol[640];
            snprintf(cd_dst_src, sizeof(cd_dst_src), "%s/%s", sandbox_dir, cd_rel_src);
            snprintf(cd_dst_ol, sizeof(cd_dst_ol), "%s/%s", sandbox_dir, cd_rel_ol);
            if (!copy_file_ro(cfg->candidate_path, cd_dst_src)) {
                rm_rf_dir(sandbox_dir);
                snprintf(err_buf, err_cap, "QED_LEAF: failed staging read-only candidate into sandbox");
                if (report_out) *report_out = rep;
                return WKY_QED_CHECKER_REJECTED;
            }
            char *cd_argv[] = { "lean", root_flag, cd_dst_src, "-o", cd_dst_ol, NULL };
            if (run_checker_cmd_cwd(cd_argv, sandbox_dir, eff_lp_ptr, cout, sizeof(cout)) != 0) {
                rm_rf_dir(sandbox_dir);
                snprintf(err_buf, err_cap, "QED_LEAF: fresh sandbox Lean compile FAILED: %.300s", cout);
                attach_wky_provenance(cfg, cout, &rep, err_buf, err_cap);
                if (report_out) *report_out = rep;
                return WKY_QED_CHECKER_REJECTED;
            }
            /* Verify candidate compilation did NOT tamper with Challenge.olean or Challenge.lean. */
            if (ch_ol_sha_before[0]) {
                char ch_ol_sha_after[65] = "";
                if (!file_sha256_hex(ch_dst_ol, ch_ol_sha_after) ||
                    strcmp(ch_ol_sha_before, ch_ol_sha_after) != 0) {
                    rm_rf_dir(sandbox_dir);
                    snprintf(err_buf, err_cap,
                             "QED_LEAF SANDBOX TAMPERING: Challenge.olean modified during candidate compilation");
                    if (report_out) *report_out = rep;
                    return WKY_QED_DIGEST_MISMATCH;
                }
            }
        }
    }

    if (cfg->tier >= WKY_TIER_L1 && eff_cand_mod) {
        const char *audit_script = cfg->env_audit_script ? cfg->env_audit_script
                                                         : "scripts/wky_lean_env_audit.lean";
        if (tool_exists("lean") && access(audit_script, R_OK) == 0) {
            char *argv[] = { "lean", "--run", (char *)audit_script, (char *)eff_cand_mod, NULL };
            rep.env_audit_status = run_checker_cmd_env(argv, eff_lp_ptr, cout, sizeof(cout));
            if (rep.env_audit_status != 0 || !strstr(cout, "AUDIT_OK ")) {
                if (has_sandbox) rm_rf_dir(sandbox_dir);
                if (strstr(cout, "AUDIT_LOGICAL_FAIL")) {
                    rep.logical_violations++;
                    snprintf(err_buf, err_cap, "QED_LEAF post-elaboration Logical Axiom Ledger FAILED: %.300s", cout);
                    attach_wky_provenance(cfg, cout, &rep, err_buf, err_cap);
                    if (report_out) *report_out = rep;
                    return WKY_QED_LOGICAL_AXIOM_VIOLATION;
                }
                if (strstr(cout, "AUDIT_COMPILED_FAIL")) {
                    rep.compiled_violations++;
                    snprintf(err_buf, err_cap, "QED_LEAF post-elaboration Compiled Execution Ledger FAILED: %.300s", cout);
                    attach_wky_provenance(cfg, cout, &rep, err_buf, err_cap);
                    if (report_out) *report_out = rep;
                    return WKY_QED_COMPILED_EXEC_VIOLATION;
                }
                snprintf(err_buf, err_cap, "QED_LEAF post-elaboration env audit FAILED: %.300s", cout);
                attach_wky_provenance(cfg, cout, &rep, err_buf, err_cap);
                if (report_out) *report_out = rep;
                return WKY_QED_CHECKER_REJECTED;
            }
        } else {
            missing_any = 1;
        }
    } else if (cfg->tier >= WKY_TIER_L1 && cfg->require_external_checkers &&
               !has_suffix(cfg->candidate_path, ".ndjson")) {
        missing_any = 1;
    }

    int use_olean = (eff_cand_mod != NULL && eff_lp_ptr != NULL);
    int use_ndjson = (!use_olean && has_suffix(cfg->candidate_path, ".ndjson") &&
                      (!cfg->challenge_path || has_suffix(cfg->challenge_path, ".ndjson")));
    if (cfg->tier >= WKY_TIER_L1 && (use_olean || use_ndjson)) {
        char sp_arg[6200];
        if (use_olean)
            snprintf(sp_arg, sizeof(sp_arg), "--search-path=%s", eff_lp_ptr);

        if (tool_exists("con-leche")) {
            char *argv[8];
            int ac = 0;
            argv[ac++] = "con-leche";
            if (use_olean) {
                argv[ac++] = "--olean";
                argv[ac++] = sp_arg;
                if (cfg->challenge_module) {
                    argv[ac++] = "--compare";
                    argv[ac++] = (char *)cfg->challenge_module;
                }
                argv[ac++] = (char *)eff_cand_mod;
            } else {
                if (cfg->challenge_path) {
                    argv[ac++] = "--compare";
                    argv[ac++] = (char *)cfg->challenge_path;
                }
                argv[ac++] = (char *)cfg->candidate_path;
            }
            argv[ac] = NULL;
            rep.con_leche_status = run_checker_cmd(argv, cout, sizeof(cout));
            if (rep.con_leche_status != 0 || !strstr(cout, "accepted")) {
                if (has_sandbox) rm_rf_dir(sandbox_dir);
                snprintf(err_buf, err_cap, "con-leche FAILED: %.240s", cout);
                attach_wky_provenance(cfg, cout, &rep, err_buf, err_cap);
                if (report_out) *report_out = rep;
                return WKY_QED_CHECKER_REJECTED;
            }
        } else missing_any = 1;

        if (tool_exists("con-ron")) {
            char *argv[8];
            int ac = 0;
            argv[ac++] = "con-ron";
            if (use_olean) {
                argv[ac++] = "--olean";
                argv[ac++] = sp_arg;
                if (cfg->challenge_module) {
                    argv[ac++] = "--compare";
                    argv[ac++] = (char *)cfg->challenge_module;
                }
                argv[ac++] = (char *)eff_cand_mod;
            } else {
                if (cfg->challenge_path) {
                    argv[ac++] = "--compare";
                    argv[ac++] = (char *)cfg->challenge_path;
                }
                argv[ac++] = (char *)cfg->candidate_path;
            }
            argv[ac] = NULL;
            rep.con_ron_status = run_checker_cmd(argv, cout, sizeof(cout));
            if (rep.con_ron_status != 0 || !strstr(cout, "accepted")) {
                if (has_sandbox) rm_rf_dir(sandbox_dir);
                snprintf(err_buf, err_cap, "con-ron FAILED: %.240s", cout);
                attach_wky_provenance(cfg, cout, &rep, err_buf, err_cap);
                if (report_out) *report_out = rep;
                return WKY_QED_CHECKER_REJECTED;
            }
        } else missing_any = 1;
    } else if (cfg->tier >= WKY_TIER_L1) {
        missing_any = 1;
    }

    /* 5. L2 Assembly-Verified Kernel (`con-agua --jobs=1 [--compare ...]`) + `lake check --paranoid`.
     *    Runs BEFORE cleaning up `sandbox_dir` so `.olean` -> `.ndjson` export can read the
     *    freshly-compiled sandboxed `.olean` files. */
    if (cfg->tier >= WKY_TIER_L2 && cfg->candidate_path) {
        const char *con_agua_env = getenv("WKY_CON_AGUA_BIN");
        const char *con_agua_bin = NULL;
        if (con_agua_env && con_agua_env[0] && access(con_agua_env, X_OK) == 0)
            con_agua_bin = con_agua_env;
        else if (tool_exists("con-agua"))
            con_agua_bin = "con-agua";

        if (con_agua_bin) {
            char nd_cand[640] = "", nd_chal[640] = "";
            const char *ag_cand = NULL, *ag_chal = NULL;
            if (use_ndjson) {
                ag_cand = cfg->candidate_path;
                ag_chal = cfg->challenge_path;
            } else if (use_olean && has_sandbox && tool_exists("leanexport")) {
                const char *cone_const = getenv("WKY_CON_AGUA_CONST");
                snprintf(nd_cand, sizeof(nd_cand), "%s/cand.ndjson", sandbox_dir);
                char *ex_argv[6];
                int ec = 0;
                ex_argv[ec++] = "leanexport";
                ex_argv[ec++] = (char *)eff_cand_mod;
                if (cone_const && *cone_const) {
                    ex_argv[ec++] = "--";
                    ex_argv[ec++] = (char *)cone_const;
                }
                ex_argv[ec] = NULL;
                if (run_cmd_stdout_to_file_env(ex_argv, eff_lp_ptr, nd_cand, cout, sizeof(cout)) != 0) {
                    rm_rf_dir(sandbox_dir);
                    snprintf(err_buf, err_cap, "leanexport (for con-agua) FAILED: %.240s", cout);
                    attach_wky_provenance(cfg, cout, &rep, err_buf, err_cap);
                    if (report_out) *report_out = rep;
                    return WKY_QED_CHECKER_REJECTED;
                }
                ag_cand = nd_cand;
                if (cfg->challenge_module) {
                    snprintf(nd_chal, sizeof(nd_chal), "%s/chal.ndjson", sandbox_dir);
                    ec = 0;
                    ex_argv[ec++] = "leanexport";
                    ex_argv[ec++] = (char *)cfg->challenge_module;
                    if (cone_const && *cone_const) {
                        ex_argv[ec++] = "--";
                        ex_argv[ec++] = (char *)cone_const;
                    }
                    ex_argv[ec] = NULL;
                    if (run_cmd_stdout_to_file_env(ex_argv, eff_lp_ptr, nd_chal, cout, sizeof(cout)) != 0) {
                        rm_rf_dir(sandbox_dir);
                        snprintf(err_buf, err_cap, "leanexport challenge (for con-agua) FAILED: %.240s", cout);
                        attach_wky_provenance(cfg, cout, &rep, err_buf, err_cap);
                        if (report_out) *report_out = rep;
                        return WKY_QED_CHECKER_REJECTED;
                    }
                    ag_chal = nd_chal;
                }
            }
            if (ag_cand) {
                /* con-agua CLI requires `--jobs=1` BEFORE `--compare` and file arguments. */
                char *argv[8];
                int ac = 0;
                argv[ac++] = (char *)con_agua_bin;
                argv[ac++] = "--jobs=1";
                if (ag_chal) {
                    argv[ac++] = "--compare";
                    argv[ac++] = (char *)ag_chal;
                }
                argv[ac++] = (char *)ag_cand;
                argv[ac] = NULL;
                rep.con_agua_status = run_checker_cmd(argv, cout, sizeof(cout));
                if (rep.con_agua_status != 0 || !strstr(cout, "accept")) {
                    if (has_sandbox) rm_rf_dir(sandbox_dir);
                    snprintf(err_buf, err_cap, "con-agua FAILED: %.240s", cout);
                    attach_wky_provenance(cfg, cout, &rep, err_buf, err_cap);
                    if (report_out) *report_out = rep;
                    return WKY_QED_CHECKER_REJECTED;
                }
            } else {
                missing_any = 1;
            }
        } else {
            missing_any = 1;
        }
    }

    if (has_sandbox) rm_rf_dir(sandbox_dir);

    if (cfg->tier >= WKY_TIER_L2 && cfg->candidate_path) {
        if (access("lakefile.toml", R_OK) == 0 || access("lakefile.lean", R_OK) == 0) {
            if (tool_exists("lake")) {
                char *argv[] = { "lake", "check", "--paranoid", NULL };
                rep.lake_paranoid_status = run_checker_cmd(argv, cout, sizeof(cout));
                if (rep.lake_paranoid_status != 0) {
                    snprintf(err_buf, err_cap, "lake check --paranoid FAILED: %.240s", cout);
                    attach_wky_provenance(cfg, cout, &rep, err_buf, err_cap);
                    if (report_out) *report_out = rep;
                    return WKY_QED_CHECKER_REJECTED;
                }
            } else {
                missing_any = 1;
            }
        }
    }

    if (missing_any && cfg->require_external_checkers) {
        snprintf(err_buf, err_cap,
                 "QED_LEAF: required external checker(s) / .olean module missing (lean/env-audit/con-leche/con-ron/con-agua/lake)");
        if (report_out) *report_out = rep;
        return WKY_QED_CHECKER_MISSING;
    }

    if (report_out) *report_out = rep;
    return WKY_QED_OK;
}
