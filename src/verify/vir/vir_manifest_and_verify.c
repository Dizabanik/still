#include "vir_internal.h"

VirValidateStatus vir_validate_manifest(const VirObligation *expected,
                                        uint32_t expected_count,
                                        const VirObligation *emitted,
                                        uint32_t emitted_count,
                                        const char expected_mir_sha256[65],
                                        int require_discharged,
                                        char *err_buf, size_t err_cap) {
    unsigned char *matched = expected_count ? calloc(expected_count, 1) : NULL;
    for (uint32_t i = 0; i < emitted_count; ++i) {
        if (!emitted[i].oid) {
            free(matched);
            snprintf(err_buf, err_cap, "vir manifest: emitted obligation %u has null oid", i);
            return VIR_VAL_SUBSTITUTED_OB;
        }
        for (uint32_t j = i + 1; j < emitted_count; ++j) {
            if (emitted[j].oid && strcmp(emitted[i].oid, emitted[j].oid) == 0) {
                free(matched);
                snprintf(err_buf, err_cap, "vir manifest: duplicate obligation '%s'", emitted[i].oid);
                return VIR_VAL_DUPLICATE_OB;
            }
        }
    }
    for (uint32_t i = 0; i < emitted_count; ++i) {
        const VirObligation *em = &emitted[i];
        int found = -1;
        for (uint32_t k = 0; k < expected_count; ++k)
            if (strcmp(em->oid, expected[k].oid) == 0) { found = (int)k; break; }
        if (found < 0) {
            free(matched);
            snprintf(err_buf, err_cap, "vir manifest: unexpected/substituted obligation '%s'", em->oid);
            return VIR_VAL_SUBSTITUTED_OB;
        }
        const VirObligation *ex = &expected[found];
        matched[found] = 1;
        if ((em->assumption_mask & ~VIR_ASSUME_ALLOWED_MASK) != 0 ||
            (em->assumption_mask & ~ex->assumption_mask) != 0) {
            free(matched);
            snprintf(err_buf, err_cap,
                     "vir manifest: obligation '%s' uses unapproved assumption mask 0x%x (expected <= 0x%x)",
                     em->oid, em->assumption_mask, ex->assumption_mask);
            return VIR_VAL_UNAPPROVED_ASSUMPTION;
        }
        if (expected_mir_sha256 && expected_mir_sha256[0] &&
            strncmp(em->mir_sha256, expected_mir_sha256, 64) != 0) {
            free(matched);
            snprintf(err_buf, err_cap,
                     "vir manifest: obligation '%s' has stale MIR digest (proof evidence does not match current MIR)",
                     em->oid);
            return VIR_VAL_STALE_EVIDENCE;
        }
        if (em->kind != ex->kind || em->block_id != ex->block_id || em->inst_idx != ex->inst_idx ||
            em->op != ex->op || em->sub_op != ex->sub_op || em->bit_width != ex->bit_width ||
            em->is_signed != ex->is_signed ||
            strcmp(em->operands_sig ? em->operands_sig : "", ex->operands_sig ? ex->operands_sig : "") != 0) {
            free(matched);
            snprintf(err_buf, err_cap, "vir manifest: obligation '%s' substituted operation/operands metadata", em->oid);
            return VIR_VAL_SUBSTITUTED_OB;
        }
        if (strcmp(em->path_cond ? em->path_cond : "", ex->path_cond ? ex->path_cond : "") != 0) {
            free(matched);
            snprintf(err_buf, err_cap,
                     "vir manifest: obligation '%s' path condition mismatch (got '%s', expected '%s')",
                     em->oid, em->path_cond ? em->path_cond : "", ex->path_cond ? ex->path_cond : "");
            return VIR_VAL_PATH_COND_MISMATCH;
        }
        if (strncmp(em->state_digest, ex->state_digest, 64) != 0) {
            free(matched);
            snprintf(err_buf, err_cap, "vir manifest: obligation '%s' entry/current state digest mismatch", em->oid);
            return VIR_VAL_STATE_MISMATCH;
        }
        if (strcmp(em->predicate ? em->predicate : "", ex->predicate ? ex->predicate : "") != 0) {
            free(matched);
            snprintf(err_buf, err_cap,
                     "vir manifest: obligation '%s' predicate mismatch (got '%s', expected '%s')",
                     em->oid, em->predicate ? em->predicate : "", ex->predicate ? ex->predicate : "");
            return VIR_VAL_PREDICATE_MISMATCH;
        }
        if (require_discharged &&
            (em->status != VIR_OB_VERIFIED_CPC_ETHOS || !em->proof_digest[0])) {
            free(matched);
            snprintf(err_buf, err_cap, "vir manifest: obligation '%s' is not independently discharged (status=%d)",
                     em->oid, (int)em->status);
            return VIR_VAL_UNRESOLVED_OB;
        }
    }
    for (uint32_t k = 0; k < expected_count; ++k) {
        if (!matched[k]) {
            free(matched);
            snprintf(err_buf, err_cap, "vir manifest: missing required obligation '%s'", expected[k].oid);
            return VIR_VAL_MISSING_OB;
        }
    }
    free(matched);
    return VIR_VAL_OK;
}

static int vir_has_bv_int_conv(const char *s) {
    return s && (strstr(s, "ubv_to_int") || strstr(s, "sbv_to_int") ||
                 strstr(s, "int2bv") || strstr(s, "bv2nat"));
}

static int vir_has_quantifier(const char *s) {
    return s && (strstr(s, "(forall ") || strstr(s, "(exists "));
}

static const char *vir_select_logic_lim(const VirFunc *vf, uint32_t dlim, const char *extra_pred) {
    uint32_t n = dlim <= vf->decl_count ? dlim : vf->decl_count;
    if (vir_has_bv_int_conv(extra_pred) || vir_has_quantifier(extra_pred)) return "ALL";
    for (uint32_t i = 0; i < n; ++i)
        if (vir_has_bv_int_conv(vf->decls[i]) || vir_has_quantifier(vf->decls[i])) return "ALL";
    if (vf->mode != VIR_ARITH_MATH_INT)
        return vf->uses_arrays ? "QF_ABV" : "QF_BV";
    if (extra_pred && (strstr(extra_pred, "(* ") || strstr(extra_pred, "(div ") || strstr(extra_pred, "(mod ")))
        return "QF_NIA";
    for (uint32_t i = 0; i < n; ++i) {
        const char *d = vf->decls[i];
        if (d && (strstr(d, "(* ") || strstr(d, "(div ") || strstr(d, "(mod ")))
            return "QF_NIA";
    }
    return "QF_LIA";
}

static const char *vir_select_logic(const VirFunc *vf, const char *extra_pred) {
    return vir_select_logic_lim(vf, vf->decl_count, extra_pred);
}

char *vir_emit_smt2_obligation(Arena *arena, const VirFunc *vf, const VirObligation *ob) {
    char *buf = NULL;
    size_t sz = 0;
    FILE *f = open_memstream(&buf, &sz);
    if (!f) return arena_strdup(arena, "");
    uint32_t dlim = (ob->decl_limit > 0 && ob->decl_limit <= vf->decl_count) ? ob->decl_limit : vf->decl_count;
    if (ob->assumption_mask == VIR_ASSUME_NONE && ob->inst_idx >= 1000u && vf->req_decl_count > 0)
        dlim = vf->req_decl_count - 1u; /* check @requires definedness BEFORE asserting @requires */
    fprintf(f, "(set-logic %s)\n", vir_select_logic_lim(vf, dlim, ob->predicate));
    for (uint32_t i = 0; i < dlim; ++i)
        fprintf(f, "%s\n", vf->decls[i]);
    fprintf(f, "(assert (and %s (not %s)))\n(check-sat)\n", ob->path_cond, ob->predicate);
    fclose(f);
    char *out = arena_strdup(arena, buf);
    free(buf);
    return out;
}

int vir_verify_func_strict(Arena *arena, const MirModule *mod, const MirFunc *fn,
                           VirArithMode mode, const char *cpc_sig_path,
                           VirFunc *out_vf, char *err_buf, size_t err_cap) {
    VirFunc vf = {0};
    if (!vir_lower_func(arena, mod, fn, mode, &vf, err_buf, err_cap)) return 0;

    VirObligation *expected = NULL;
    uint32_t expected_cnt = 0;
    if (!vir_extract_expected_obligations(arena, mod, fn, mode, &expected, &expected_cnt, err_buf, err_cap))
        return 0;

    VirValidateStatus vs = vir_validate_manifest(expected, expected_cnt, vf.obs, vf.ob_count,
                                                 vf.mir_sha256, 0, err_buf, err_cap);
    if (vs != VIR_VAL_OK) return 0;

    /* §3.2 Contradictory precondition check: prove @requires is NOT identically false! */
    if (fn->requires_expr && fn->requires_expr[0]) {
        char *buf = NULL; size_t sz = 0;
        FILE *sf = open_memstream(&buf, &sz);
        if (sf) {
            fprintf(sf, "(set-logic %s)\n", vir_select_logic(&vf, NULL));
            for (uint32_t i = 0; i < vf.req_decl_count; ++i)
                fprintf(sf, "%s\n", vf.decls[i]);
            fputs("(check-sat)\n", sf);
            fclose(sf);
            WkyAletheReport srep = {0};
            char serr[512] = "";
            WkyAletheStatus sst = wky_cvc5_cpc_prove_and_check(arena, buf, cpc_sig_path, 1, &srep, serr, sizeof(serr));
            free(buf);
            if (sst == WKY_ALETHE_OK) {
                snprintf(err_buf, err_cap,
                         "vir: [contradictory_assumptions] '%s' has contradictory/unsatisfiable @requires(%s) (certified unsat)",
                         fn->name, fn->requires_expr);
                if (out_vf) *out_vf = vf;
                return 0;
            }
            if (sst != WKY_ALETHE_SAT) {
                const char *cat = (strstr(serr, "timed out") || strstr(serr, "timeout") || strstr(serr, "unknown"))
                                      ? "solver_limit" : "invalid_certificate";
                snprintf(err_buf, err_cap,
                         "vir: [%s] '%s' could not verify @requires(%s) satisfiability (fail-closed): %s",
                         cat, fn->name, fn->requires_expr, serr);
                if (out_vf) *out_vf = vf;
                return 0;
            }
        }
    }

    WkyCpcBatchItem *batch = vf.ob_count ? calloc(vf.ob_count, sizeof(*batch)) : NULL;
    char **smts = vf.ob_count ? calloc(vf.ob_count, sizeof(*smts)) : NULL;
    for (uint32_t i = 0; i < vf.ob_count; ++i) {
        smts[i] = vir_emit_smt2_obligation(arena, &vf, &vf.obs[i]);
        batch[i].smt_source = smts[i];
    }
    wky_cvc5_cpc_prove_batch(batch, vf.ob_count, cpc_sig_path, 1);
    for (uint32_t i = 0; i < vf.ob_count; ++i) {
        VirObligation *ob = &vf.obs[i];
        WkyAletheStatus st = batch[i].status;
        if (st == WKY_ALETHE_OK) {
            ob->status = VIR_OB_VERIFIED_CPC_ETHOS;
            still_sha256_hex((const unsigned char *)smts[i], strlen(smts[i]), ob->proof_digest);
        } else if (st == WKY_ALETHE_SAT) {
            ob->status = VIR_OB_REFUTED;
            snprintf(err_buf, err_cap, "vir: [false_claim] obligation '%s' refuted (abstract sat model): %s", ob->oid, ob->predicate);
            free(batch); free(smts);
            if (out_vf) *out_vf = vf;
            return 0;
        } else if (strstr(batch[i].err, "timed out") || strstr(batch[i].err, "timeout")) {
            ob->status = VIR_OB_TIMEOUT_UNRESOLVED;
            snprintf(err_buf, err_cap, "vir: [solver_limit] obligation '%s' unresolved (timeout): %s", ob->oid, batch[i].err);
            free(batch); free(smts);
            if (out_vf) *out_vf = vf;
            return 0;
        } else {
            ob->status = VIR_OB_UNKNOWN_UNRESOLVED;
            snprintf(err_buf, err_cap, "vir: [invalid_certificate] obligation '%s' unresolved: %s", ob->oid, batch[i].err);
            free(batch); free(smts);
            if (out_vf) *out_vf = vf;
            return 0;
        }
    }
    free(batch);
    free(smts);

    vs = vir_validate_manifest(expected, expected_cnt, vf.obs, vf.ob_count,
                               vf.mir_sha256, 1, err_buf, err_cap);
    if (vs == VIR_VAL_OK && fn->assurance.max_depth > 0)
        vf.depth_bound_proved = 1;
    if (out_vf) *out_vf = vf;
    return vs == VIR_VAL_OK;
}
