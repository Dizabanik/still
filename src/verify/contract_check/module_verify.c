#include "contract_check_internal.h"

static int func_has_inv_param(const MirModule *mod, const MirFunc *fn) {
    if (!mod || !fn) return 0;
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        if (fn->params[pi].mode == MIR_MODE_OUT) continue;
        if (mir_type_has_inv(mod, fn->params[pi].type)) return 1;
    }
    return 0;
}

static void apply_proved_flags(Arena *arena, MirModule *mod, MirFunc *fn,
                               int fn_addr_taken,
                               const unsigned char *cand_proved,
                               const unsigned char *cand_proved_req,
                               const uint32_t *inst_off,
                               uint32_t *proved_cnt_out) {
    /* Hard soundness invariant: NEVER set proof flags under --draft or @draft! */
    if (mod->draft_mode || fn->assurance.is_draft) return;
    /* Fail-closed: if an exported/address-taken function has a precondition or
     * non-out struct @inv that cannot be evaluated at runtime in a checked entry
     * wrapper, keep all runtime traps intact inside its body! */
    int needs_entry_check = (fn->requires_expr && fn->requires_expr[0]) ||
                            func_has_inv_param(mod, fn);
    int allow_trap_free = 1;
    if (needs_entry_check && (fn->is_pub || fn->is_c_abi || fn_addr_taken) &&
        !wky_mir_func_requires_is_runtime_evaluable(arena, mod, fn)) {
        allow_trap_free = 0;
    }
    fn->ret_refinement_proved = (allow_trap_free && !mod->draft_mode && !fn->assurance.is_draft) ? 1 : 0;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            uint32_t flat = inst_off[bi] + ii;
            if (allow_trap_free && cand_proved && cand_proved[flat]) {
                blk->insts[ii].proof_flags |= MIR_INSN_PROVED_TRAP_FREE;
                if (proved_cnt_out) (*proved_cnt_out)++;
            }
            if (allow_trap_free && !mod->draft_mode && !fn->assurance.is_draft) {
                blk->insts[ii].proof_flags |= MIR_INSN_PROVED_REFINEMENT;
            }
            if (cand_proved_req && cand_proved_req[flat]) {
                blk->insts[ii].proof_flags |= MIR_INSN_PROVED_REQUIRES;
            }
        }
    }
}

static void set_func_contract_evidence(MirFunc *fn, int eff_no_abort, int eff_total, int depth_proved) {
    int check_no_abort = eff_no_abort || fn->assurance.is_no_abort || fn->assurance.is_boundary;
    int check_total = eff_total || fn->assurance.is_total;
    int has_contract = (fn->requires_expr || fn->ensures_expr ||
                        fn->ensures_ok_expr || fn->ensures_err_expr ||
                        fn->assurance.is_strong_fault_rollback);
    if (fn->is_extern) {
        fn->evidence.contracts = has_contract ? WKY_PROP_TRUSTED : WKY_PROP_UNRESOLVED;
        fn->evidence.no_abort = fn->assurance.is_no_abort ? WKY_PROP_TRUSTED : WKY_PROP_UNRESOLVED;
        fn->evidence.total = fn->assurance.is_total ? WKY_PROP_TRUSTED : WKY_PROP_UNRESOLVED;
        fn->evidence.depth = (fn->assurance.max_depth > 0) ? WKY_PROP_TRUSTED : WKY_PROP_NOT_APPLICABLE;
        return;
    }
    if (!check_no_abort) {
        fn->evidence.no_abort = WKY_PROP_NOT_REQUESTED;
    } else if (fn->evidence.fallible_alloc == WKY_PROP_FAILED) {
        fn->evidence.no_abort = WKY_PROP_FAILED;
    } else if (fn->evidence.fallible_alloc == WKY_PROP_UNRESOLVED) {
        fn->evidence.no_abort = WKY_PROP_UNRESOLVED;
    } else if (fn->assurance.is_abort_on_oom) {
        fn->evidence.no_abort = WKY_PROP_TRUSTED;
    } else {
        fn->evidence.no_abort = WKY_PROP_VERIFIED;
    }
    if (fn->assurance.is_partial) {
        fn->evidence.total = WKY_PROP_NOT_APPLICABLE;
    } else if (check_total) {
        fn->evidence.total = WKY_PROP_VERIFIED;
    } else {
        fn->evidence.total = WKY_PROP_NOT_REQUESTED;
    }
    fn->evidence.contracts = has_contract ? WKY_PROP_VERIFIED : WKY_PROP_NOT_APPLICABLE;
    if (fn->assurance.max_depth > 0) {
        fn->evidence.depth = depth_proved ? WKY_PROP_VERIFIED : WKY_PROP_UNRESOLVED;
    } else {
        fn->evidence.depth = WKY_PROP_NOT_APPLICABLE;
    }
}

static void record_func_contract_failure(MirFunc *fn, const WkyContractDiag *diag) {
    WkyPropStatus fs = WKY_PROP_FAILED;
    if (diag && diag->category) {
        if (!strcmp(diag->category, "unsupported_semantics")) fs = WKY_PROP_UNSUPPORTED;
        else if (!strcmp(diag->category, "solver_limit") ||
                 !strcmp(diag->category, "invalid_certificate")) fs = WKY_PROP_UNRESOLVED;
    }
    const char *k = (diag && diag->kind) ? diag->kind : "";
    if (!strcmp(k, "depth")) fn->evidence.depth = fs;
    else if (!strcmp(k, "termination") || !strcmp(k, "decreases")) fn->evidence.total = fs;
    else if (!strcmp(k, "overflow") || !strcmp(k, "div0") || !strcmp(k, "bounds") ||
             !strcmp(k, "cast") || !strcmp(k, "shift") || !strcmp(k, "alloc") ||
             !strcmp(k, "trap")) fn->evidence.no_abort = fs;
    else fn->evidence.contracts = fs;
}

static int func_any_prop_eq(const WkyFuncEvidence *e, WkyPropStatus s) {
    return e->no_abort == s || e->total == s || e->fallible_alloc == s ||
           e->contracts == s || e->depth == s || e->concurrency == s ||
           e->vir_cpc == s || e->asm_gate == s;
}

WkyContractStatus wky_verify_module_contracts_ex(Arena *arena,
                                                 MirModule *mod,
                                                 int verify_all_contracted,
                                                 const WkyContractCacheOpts *cache_opts,
                                                 WkyContractCacheStats *stats_out,
                                                 WkyContractDiag *diag_out,
                                                 char *err_buf, size_t err_cap) {
    WkyContractCacheStats stats = {0};
    if (diag_out) memset(diag_out, 0, sizeof(*diag_out));
    mod->contracts_verified = 0;

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    /* Always clear any stale per-instruction proof flags before verification. */
    for (MirFunc *fn = mod->funcs; fn; fn = fn->next) {
        int trusted_runtime = mir_trust_runtime_builtin(mod, fn);
        fn->evidence.no_abort = fn->is_extern
            ? (fn->assurance.is_no_abort || trusted_runtime ? WKY_PROP_TRUSTED : WKY_PROP_UNRESOLVED)
            : WKY_PROP_NOT_REQUESTED;
        fn->evidence.total = fn->is_extern
            ? (fn->assurance.is_total || trusted_runtime ? WKY_PROP_TRUSTED : WKY_PROP_UNRESOLVED)
            : WKY_PROP_NOT_REQUESTED;
        fn->evidence.contracts = fn->is_extern
            ? ((fn->requires_expr || fn->ensures_expr || fn->ensures_ok_expr || fn->ensures_err_expr)
                   ? WKY_PROP_TRUSTED : WKY_PROP_UNRESOLVED)
            : WKY_PROP_NOT_REQUESTED;
        fn->evidence.depth = fn->is_extern
            ? ((fn->assurance.max_depth > 0) ? WKY_PROP_TRUSTED : WKY_PROP_NOT_APPLICABLE)
            : WKY_PROP_NOT_REQUESTED;
        fn->depth_bound_proved = 0;
        fn->lean_term_proved = 0;
        fn->ret_refinement_proved = 0;
        fn->inferred_summary = NULL;
        for (uint32_t bi = 0; bi < fn->block_count; ++bi)
            for (uint32_t ii = 0; ii < fn->blocks[bi].inst_count; ++ii)
                fn->blocks[bi].insts[ii].proof_flags &=
                    ~(MIR_INSN_PROVED_TRAP_FREE | MIR_INSN_PROVED_REQUIRES | MIR_INSN_PROVED_REFINEMENT);
    }

    int use_cache = (cache_opts ? cache_opts->enable_cache : 1);
    /* Authoritative --strict-cert and --release MUST unconditionally disable proof-cache
     * reuse and writes across all entry points, env vars, and cache options until
     * independently checked certificate replay exists. */
    if (mod->strict_cert || mod->release_mode) use_cache = 0;
    const char *env_nocache = getenv("WKY_NO_VC_CACHE");
    if (env_nocache && env_nocache[0] == '1') use_cache = 0;
    const char *dump_vc = getenv("WKY_DUMP_VC_SMT");
    if (dump_vc && *dump_vc) use_cache = 0;
    const char *cache_dir = (cache_opts && cache_opts->cache_dir && cache_opts->cache_dir[0])
                                ? cache_opts->cache_dir
                                : getenv("WKY_VC_CACHE_DIR");
    if (!cache_dir || !*cache_dir) cache_dir = ".wky-cache/shards";

    int cpc_pin_verified = 0;
    char trivial_digest[65];
    still_sha256_hex((const unsigned char *)"trivial_ok", 10, trivial_digest);
    char empty_digest[65];
    still_sha256_hex((const unsigned char *)"empty_ok", 8, empty_digest);

    ContractCallGraph cg = build_call_graph(arena, mod);

    /* Phase 1: bottom-up private-helper precondition & postcondition inference
     * (never mutates declared public contracts; every candidate is checked by Z3). */
    if (!mod->draft_mode) {
        interproc_infer_and_verify(arena, mod, &cg, 0, &stats, err_buf, err_cap);
    }

    for (uint32_t fi = 0; fi < cg.nf; ++fi) {
        MirFunc *fn = cg.fns[fi];
        if (fn->assurance.induction_param) {
            WkyContractDiag idiag = {0};
            WkyContractStatus ist = verify_induction_proof(arena, mod, fn, &cpc_pin_verified, &idiag, err_buf, err_cap);
            if (ist != WKY_CONTRACT_OK) {
                record_func_contract_failure(fn, diag_out);
                if (diag_out) *diag_out = idiag;
                clock_gettime(CLOCK_MONOTONIC, &t1);
                stats.elapsed_ms = (double)(t1.tv_sec - t0.tv_sec) * 1000.0 +
                                   (double)(t1.tv_nsec - t0.tv_nsec) / 1e6;
                if (stats_out) *stats_out = stats;
                return ist;
            }
            stats.funcs_checked++;
            continue;
        }
        int eff_no_abort = cg.eff_no_abort[fi];
        int eff_total = cg.eff_total[fi];
        int in_rec = (cg.self_loop[fi] || cg.scc_size[cg.scc_id[fi]] > 1);
        /* Skip re-checking a private helper under an empty precondition when
         * interproc_infer already verified it under its conditional domain;
         * final guard elision vs rejection is decided after ALL callers run. */
        if (fn->inferred_summary && fn->inferred_summary->verified_under_req &&
            fn->inferred_summary->has_inferred_req && !fn->ensures_expr &&
            !fn->ensures_ok_expr && !fn->ensures_err_expr && !fn->assurance.is_no_abort &&
            !fn->assurance.is_boundary && !fn->assurance.is_total && !fn->decreases_expr) {
            if (eff_total && !fn->assurance.is_partial) {
                /* Candidate DAG helpers contain no loops/recursion; verify all callees are total. */
                int callees_tot = 1;
                for (uint32_t ei = 0; ei < cg.adj_cnt[fi]; ++ei) {
                    int cv = cg.adj[fi][ei];
                    if (cv >= 0 && (uint32_t)cv < cg.nf && cg.fns[cv]->evidence.total == WKY_PROP_FAILED)
                        callees_tot = 0;
                }
                if (callees_tot) fn->evidence.total = WKY_PROP_VERIFIED;
            }
            if (fn->evidence.no_abort == WKY_PROP_NOT_REQUESTED)
                fn->evidence.no_abort = WKY_PROP_UNRESOLVED;
            if (fn->evidence.contracts == WKY_PROP_NOT_REQUESTED)
                fn->evidence.contracts = WKY_PROP_NOT_APPLICABLE;
            continue;
        }
        int has_inferred_callee = 0;
        for (uint32_t ei = 0; ei < cg.adj_cnt[fi]; ++ei) {
            int cv = cg.adj[fi][ei];
            if (cv >= 0 && (uint32_t)cv < cg.nf &&
                cg.fns[cv]->inferred_summary &&
                cg.fns[cv]->inferred_summary->verified_under_req) {
                has_inferred_callee = 1;
                break;
            }
        }
        int should_verify = mod->verify_all ||
                            fn->assurance.is_boundary ||
                            fn->assurance.is_strong_fault_rollback ||
                            fn->assurance.is_spec_fn ||
                            fn->assurance.is_proof_fn ||
                            fn->assurance.is_math_fn ||
                            eff_no_abort ||
                            eff_total ||
                            fn->decreases_expr != NULL ||
                            cg.calls_requires[fi] ||
                            cg.touches_inv[fi] ||
                            has_inferred_callee ||
                            (verify_all_contracted &&
                             (fn->requires_expr || fn->ensures_expr ||
                              fn->ensures_ok_expr || fn->ensures_err_expr ||
                              fn->assurance.is_no_abort));
        if (!should_verify) continue;
        if (in_rec && mod->lean_fallback_mode != WKY_LEAN_FALLBACK_OFF &&
            mir_func_has_nested_recursion(fn, &cg, fi)) {
            WkyContractDiag ldiag = {0};
            WkyContractStatus lst = wky_try_lean_nested_rec_fallback(
                arena, mod, fn, "nested recursion in executable function body",
                "terminates", &ldiag, err_buf, err_cap);
            if (lst != WKY_CONTRACT_OK) {
                record_func_contract_failure(fn, diag_out);
                if (diag_out) *diag_out = ldiag;
                clock_gettime(CLOCK_MONOTONIC, &t1);
                stats.elapsed_ms = (double)(t1.tv_sec - t0.tv_sec) * 1000.0 +
                                   (double)(t1.tv_nsec - t0.tv_nsec) / 1e6;
                if (stats_out) *stats_out = stats;
                return lst;
            }
            fn->lean_term_proved = 1;
        }
        if (mod->explain_facts && fn->requires_expr && fn->requires_expr[0]) {
            fprintf(stdout, "[fact] %s:%u: %s (source: entry @requires)\n",
                    fn->name, fn->line, fn->requires_expr);
        }
        stats.funcs_checked++;

        uint32_t total_insts = count_func_insts(fn);
        uint32_t *inst_off = fn->block_count ? arena_alloc(arena, sizeof(*inst_off) * fn->block_count) : NULL;
        uint32_t acc = 0;
        for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
            inst_off[bi] = acc;
            acc += fn->blocks[bi].inst_count;
        }
        unsigned char *cand_proved = total_insts ? arena_alloc(arena, total_insts) : NULL;
        if (cand_proved) memset(cand_proved, 0, total_insts);
        unsigned char *cand_proved_req = total_insts ? arena_alloc(arena, total_insts) : NULL;
        if (cand_proved_req) memset(cand_proved_req, 0, total_insts);
        int cand_depth_proved = 0;

        char key_hex[65] = "";
        if (use_cache) {
            char hit_proof[65] = "";
            compute_func_vc_key(arena, mod, fn, &cg, (int)fi, eff_no_abort, eff_total, in_rec, key_hex);
            int cr = vc_cache_try_load(cache_dir, key_hex, mod, fn,
                                       total_insts, cand_proved, cand_proved_req,
                                       &cand_depth_proved, hit_proof, err_buf, err_cap);
            if (cr < 0) {
                stats.cache_tampered++;
                record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                                     "cache", key_hex, NULL,
                                     "delete corrupted shard or run with --no-vc-cache");
                record_func_contract_failure(fn, diag_out);
                if (stats_out) *stats_out = stats;
                return WKY_CONTRACT_SOLVER_ERROR;
            }
            if (cr > 0) {
                /* Under --strict-cert, ALWAYS verify live on-disk Cpc.eo tree pin ONCE before
                 * accepting any non-trivial cached proof shard! If Cpc.eo is tampered, fail
                 * closed immediately; if Cpc.eo isn't found on PATH, reject the cache hit and
                 * fall through to the fresh cvc5+ethos path (which fails closed cleanly). */
                int pin_ok = 1;
                if (mod->strict_cert && !cpc_pin_verified &&
                    strcmp(hit_proof, trivial_digest) != 0 &&
                    strcmp(hit_proof, empty_digest) != 0) {
                    char sig_path[1024] = "", root_h[65] = "", tree_h[65] = "", pin_err[512] = "";
                    if (!wky_cpc_find_sig_path(NULL, sig_path, sizeof(sig_path))) {
                        pin_ok = 0; /* do not accept cache hit without verifying live Cpc.eo */
                    } else if (!wky_cpc_verify_sig_pin(sig_path, root_h, tree_h, pin_err, sizeof(pin_err))) {
                        snprintf(err_buf, err_cap, "--strict-cert Cpc.eo pin verification FAILED: %s", pin_err);
                        record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                                             "pin", "Cpc.eo SHA-256 tree pin", NULL, pin_err);
                        record_func_contract_failure(fn, diag_out);
                        if (stats_out) *stats_out = stats;
                        return WKY_CONTRACT_SOLVER_ERROR;
                    } else {
                        cpc_pin_verified = 1;
                    }
                }
                if (pin_ok) {
                    stats.cache_hits++;
                    memcpy(fn->proof_digest, hit_proof, 65);
                    /* Credit inferred-helper call sites proven by this cached caller shard
                     * (VC cache key binds every callee's inferred_req/inferred_ens). */
                    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
                        for (uint32_t ii = 0; ii < fn->blocks[bi].inst_count; ++ii) {
                            const MirInst *in = &fn->blocks[bi].insts[ii];
                            if (in->op != MIR_OP_CALL || !in->callee_name) continue;
                            MirFunc *cf = mir_find_func(mod, in->callee_name);
                            if (cf && cf->inferred_summary && cf->inferred_summary->verified_under_req) {
                                record_inferred_call_site(mod, fn->name, cf->name,
                                                          in->line, in->col, bi, ii,
                                                          cf->inferred_summary->has_inferred_req
                                                              ? cf->inferred_summary->inferred_req : "true",
                                                          "cached shard", 1, 0);
                            }
                        }
                    }
                    set_func_contract_evidence(fn, eff_no_abort, eff_total, cand_depth_proved);
                    fn->depth_bound_proved = cand_depth_proved;
                    apply_proved_flags(arena, mod, fn, cg.addr_taken[fi],
                                       cand_proved, cand_proved_req, inst_off, &stats.insns_proved_trap_free);
                    continue;
                }
            }
        }

        stats.cache_misses++;
        char proof_digest[65] = "";
        int can_refine = 0;
        WkyContractStatus st = verify_func_body(arena, mod, fn, &cg, (int)fi,
                                                eff_no_abort, eff_total, 0, &can_refine,
                                                cand_proved, cand_proved_req,
                                                &cand_depth_proved, inst_off,
                                                &stats.obligations_checked,
                                                proof_digest, diag_out, err_buf, err_cap);
        if (st == WKY_CONTRACT_VIOLATED && can_refine) {
            if (total_insts) {
                memset(cand_proved, 0, total_insts);
                memset(cand_proved_req, 0, total_insts);
            }
            cand_depth_proved = 0;
            fn->ret_refinement_proved = 0;
            proof_digest[0] = 0;
            if (diag_out) memset(diag_out, 0, sizeof(*diag_out));
            if (err_buf && err_cap) err_buf[0] = 0;
            st = verify_func_body(arena, mod, fn, &cg, (int)fi, eff_no_abort, eff_total, 1, &can_refine,
                                  cand_proved, cand_proved_req, &cand_depth_proved, inst_off,
                                  &stats.obligations_checked, proof_digest, diag_out, err_buf, err_cap);
        }
        if (st != WKY_CONTRACT_OK) {
            confirm_inferred_call_sites_for_caller(mod, fn->name, 0, diag_out ? diag_out->line : 0);
            /* Fail-closed: clear any flags set on earlier functions in this module too. */
            for (MirFunc *rf = mod->funcs; rf; rf = rf->next) {
                if (!rf->is_extern) {
                    rf->evidence.no_abort = WKY_PROP_NOT_REQUESTED;
                    rf->evidence.total = WKY_PROP_NOT_REQUESTED;
                    rf->evidence.contracts = WKY_PROP_NOT_REQUESTED;
                    rf->evidence.depth = WKY_PROP_NOT_REQUESTED;
                }
                rf->depth_bound_proved = 0;
                rf->ret_refinement_proved = 0;
                for (uint32_t bi = 0; bi < rf->block_count; ++bi)
                    for (uint32_t ii = 0; ii < rf->blocks[bi].inst_count; ++ii)
                        rf->blocks[bi].insts[ii].proof_flags &=
                            ~(MIR_INSN_PROVED_TRAP_FREE | MIR_INSN_PROVED_REQUIRES | MIR_INSN_PROVED_REFINEMENT);
            }
            record_func_contract_failure(fn, diag_out);
            clock_gettime(CLOCK_MONOTONIC, &t1);
            stats.elapsed_ms = (double)(t1.tv_sec - t0.tv_sec) * 1000.0 +
                               (double)(t1.tv_nsec - t0.tv_nsec) / 1e6;
            if (stats_out) *stats_out = stats;
            return st;
        }
        confirm_inferred_call_sites_for_caller(mod, fn->name, 1, 0);
        set_func_contract_evidence(fn, eff_no_abort, eff_total, cand_depth_proved);
        if (fn->assurance.is_math_fn) fn->math_fn_admitted = 1;
        memcpy(fn->proof_digest, proof_digest, 65);
        fn->depth_bound_proved = cand_depth_proved;
        apply_proved_flags(arena, mod, fn, cg.addr_taken[fi],
                           cand_proved, cand_proved_req, inst_off, &stats.insns_proved_trap_free);
        if (use_cache && key_hex[0]) {
            if (vc_cache_save(cache_dir, key_hex, mod, fn, total_insts,
                              cand_proved, cand_proved_req, cand_depth_proved, proof_digest))
                stats.cache_writes++;
        }
    }

    /* Finalize inferred helper summaries: ONLY elide shared-body guards if ALL
     * call sites across the entire module discharged the inferred precondition. */
    if (!mod->draft_mode) {
        interproc_finalize_summaries(arena, mod, &cg, 0, &stats);
        if (mod->verify_all || mod->release_mode) {
            for (uint32_t fi = 0; fi < cg.nf; ++fi) {
                MirFunc *fn = cg.fns[fi];
                WkyInferredSummary *s = fn->inferred_summary;
                if (s && s->verified_under_req && s->has_inferred_req && !s->all_callers_discharged) {
                    snprintf(err_buf, err_cap,
                             "%s (line %u): private helper has unproved conditional domain `%s` (%s)",
                             fn->name ? fn->name : "?", fn->line,
                             s->inferred_req,
                             s->guard_reason ? s->guard_reason : "not discharged by all callers");
                    record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                                         "requires", s->inferred_req, NULL,
                                         "establish the condition at every caller, handle the failure, or declare an explicit `requires`");
                    fn->evidence.no_abort = WKY_PROP_UNRESOLVED;
                    clock_gettime(CLOCK_MONOTONIC, &t1);
                    stats.elapsed_ms = (double)(t1.tv_sec - t0.tv_sec) * 1000.0 +
                                       (double)(t1.tv_nsec - t0.tv_nsec) / 1e6;
                    if (stats_out) *stats_out = stats;
                    return WKY_CONTRACT_VIOLATED;
                }
            }
        }
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    stats.elapsed_ms = (double)(t1.tv_sec - t0.tv_sec) * 1000.0 +
                       (double)(t1.tv_nsec - t0.tv_nsec) / 1e6;
    if (!mod->draft_mode) mod->contracts_verified = 1;
    if (stats_out) *stats_out = stats;
    return WKY_CONTRACT_OK;
}

void wky_verify_print_inventory(FILE *out, const MirModule *mod, int json) {
    if (!out || !mod) return;
    uint32_t verified = 0, extern_cnt = 0, unverified = 0;
    uint32_t unsupported = 0, unresolved = 0, failed = 0;
    int incomplete_generic = mir_has_incomplete_generic_coverage(mod);
    if (json) fputs("{\"type\":\"verify_inventory\",\"functions\":[", out);
    int first = 1;
    for (const MirFunc *fn = mod->funcs; fn; fn = fn->next) {
        if (fn->block_count == 0 && !fn->is_extern) continue;
        const WkyFuncEvidence *ev = &fn->evidence;
        const char *status = "unverified";
        const char *reason = "not_contracted";
        if (fn->is_extern) {
            int contracted = (fn->requires_expr || fn->ensures_expr ||
                              fn->ensures_ok_expr || fn->ensures_err_expr);
            if (contracted || ev->contracts == WKY_PROP_TRUSTED || ev->no_abort == WKY_PROP_TRUSTED) {
                status = "trusted_extern";
                reason = mir_trust_runtime_builtin(mod, fn) ? "runtime_builtin"
                         : contracted ? "extern_contracted" : "extern_annotated";
                extern_cnt++;
            } else {
                status = "unresolved";
                reason = "extern_uncontracted";
                unresolved++;
            }
        } else if (func_any_prop_eq(ev, WKY_PROP_FAILED)) {
            status = "failed";
            reason = "property_failed";
            failed++;
        } else if (func_any_prop_eq(ev, WKY_PROP_UNSUPPORTED)) {
            status = "unsupported";
            reason = "unsupported_semantics";
            unsupported++;
        } else if (func_any_prop_eq(ev, WKY_PROP_UNRESOLVED)) {
            status = "unresolved";
            reason = "property_unresolved";
            unresolved++;
        } else if (ev->no_abort == WKY_PROP_VERIFIED && ev->total == WKY_PROP_VERIFIED) {
            status = "verified";
            reason = "verified_total_no_abort";
            verified++;
        } else if (ev->no_abort == WKY_PROP_VERIFIED &&
                   (ev->total == WKY_PROP_NOT_APPLICABLE || fn->assurance.is_partial)) {
            status = "verified";
            reason = "verified_partial";
            verified++;
        } else if (ev->vir_cpc == WKY_PROP_VERIFIED) {
            status = "verified";
            reason = "verified_vir_cpc";
            verified++;
        } else if (ev->no_abort == WKY_PROP_VERIFIED || ev->total == WKY_PROP_VERIFIED ||
                   ev->contracts == WKY_PROP_VERIFIED || ev->depth == WKY_PROP_VERIFIED ||
                   ev->asm_gate == WKY_PROP_VERIFIED || ev->concurrency == WKY_PROP_VERIFIED) {
            status = "verified";
            reason = "verified_subset";
            verified++;
        } else {
            if (fn->assurance.is_draft) reason = "draft";
            else if (fn->assurance.has_unsafe) reason = "has_unsafe";
            else if (fn->assurance.is_partial) reason = "partial";
            unverified++;
        }
        const char *root_st = wky_func_root_status(mod, fn);
        int guards_kept = (fn->inferred_summary && fn->inferred_summary->guards_retained) ? 1 : 0;
        const char *guard_why = (fn->inferred_summary && fn->inferred_summary->guard_reason)
                                    ? fn->inferred_summary->guard_reason : "";
        if (json) {
            if (!first) fputc(',', out);
            first = 0;
            fputs("{\"name\":", out);
            still_diag_json_string(out, fn->name ? fn->name : "");
            fputs(",\"status\":", out);
            still_diag_json_string(out, status);
            fputs(",\"root_status\":", out);
            still_diag_json_string(out, root_st);
            fputs(",\"reason\":", out);
            still_diag_json_string(out, reason);
            fprintf(out, ",\"guards_retained\":%s,\"guard_reason\":",
                    guards_kept ? "true" : "false");
            still_diag_json_string(out, guard_why);
            if (fn->generic_template) {
                fputs(",\"generic_template\":", out);
                still_diag_json_string(out, fn->generic_template->name);
                fputs(",\"coverage\":\"concrete_instance\"", out);
            }
            fprintf(out,
                    ",\"line\":%u,\"evidence\":{\"no_abort\":\"%s\",\"total\":\"%s\","
                    "\"fallible_alloc\":\"%s\",\"contracts\":\"%s\",\"depth\":\"%s\","
                    "\"concurrency\":\"%s\",\"vir_cpc\":\"%s\",\"asm_gate\":\"%s\"}}",
                    fn->line,
                    wky_prop_status_str(ev->no_abort),
                    wky_prop_status_str(ev->total),
                    wky_prop_status_str(ev->fallible_alloc),
                    wky_prop_status_str(ev->contracts),
                    wky_prop_status_str(ev->depth),
                    wky_prop_status_str(ev->concurrency),
                    wky_prop_status_str(ev->vir_cpc),
                    wky_prop_status_str(ev->asm_gate));
        } else {
            fprintf(out,
                    "inventory: %-14s %-24s (%s, root=%s, line %u) "
                    "[no_abort=%s total=%s alloc=%s contracts=%s depth=%s conc=%s vir=%s asm=%s]\n",
                    status, fn->name ? fn->name : "?", reason, root_st, fn->line,
                    wky_prop_status_str(ev->no_abort),
                    wky_prop_status_str(ev->total),
                    wky_prop_status_str(ev->fallible_alloc),
                    wky_prop_status_str(ev->contracts),
                    wky_prop_status_str(ev->depth),
                    wky_prop_status_str(ev->concurrency),
                    wky_prop_status_str(ev->vir_cpc),
                    wky_prop_status_str(ev->asm_gate));
        }
    }
    if (json) fputs("],\"generic_templates\":[", out);
    int first_template = 1;
    for (const MirGenericFunction *generic = mod->generic_functions; generic; generic = generic->next) {
        const char *reason = generic->proved_all ? "symbolic_all_instances" :
            generic->instance_count ? "concrete_instances_only" : "never_instantiated";
        const char *status = generic->proved_all ? "verified" : "unverified";
        if (json) {
            if (!first_template) fputc(',', out);
            first_template = 0;
            fputs("{\"name\":", out);
            still_diag_json_string(out, generic->name);
            fprintf(out, ",\"status\":\"%s\",\"reason\":\"%s\",\"instances\":%u",
                    status, reason, generic->instance_count);
            if (generic->proved_all) {
                fputs(",\"proof_digest\":", out);
                still_diag_json_string(out, generic->proof_digest);
            }
            fputc('}', out);
        } else {
            fprintf(out, "inventory: %s generic %s (%s, %u concrete instances)\n",
                    status, generic->name, reason, generic->instance_count);
        }
    }
    if (json) {
        fprintf(out,
                "],\"verified\":%u,\"trusted_extern\":%u,\"unverified\":%u,"
                "\"unsupported\":%u,\"unresolved\":%u,\"failed\":%u,"
                "\"generic_func_templates\":%u,\"generic_struct_templates\":%u,"
                "\"incomplete_generic_coverage\":%s}\n",
                verified, extern_cnt, unverified, unsupported, unresolved, failed,
                mod->generic_func_template_count, mod->generic_struct_template_count,
                incomplete_generic ? "true" : "false");
    } else {
        fprintf(out,
                "inventory summary: verified=%u trusted_extern=%u unverified=%u "
                "unsupported=%u unresolved=%u failed=%u\n",
                verified, extern_cnt, unverified, unsupported, unresolved, failed);
        if (mod->generic_func_template_count || mod->generic_struct_template_count) {
            fprintf(out,
                    "inventory generic templates: funcs=%u structs=%u (incomplete_generic_coverage=%s)\n",
                    mod->generic_func_template_count, mod->generic_struct_template_count,
                    incomplete_generic ? "true" : "false");
        }
    }
}

WkyContractStatus wky_verify_module_contracts(Arena *arena,
                                              MirModule *mod,
                                              int verify_all_contracted,
                                              char *err_buf, size_t err_cap) {
    return wky_verify_module_contracts_ex(arena, mod, verify_all_contracted,
                                          NULL, NULL, NULL, err_buf, err_cap);
}
