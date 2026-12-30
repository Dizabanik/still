#include "contract_check_internal.h"

/* Returns: 1 = verified cache HIT (and populates cand_proved & cand_proved_req), 0 = MISS, -1 = TAMPERED/CORRUPT (fail-closed). */
int vc_cache_try_load(const char *cache_dir, const char *key_hex,
                             const MirModule *mod, const MirFunc *fn,
                             uint32_t total_insts,
                             unsigned char *cand_proved,
                             unsigned char *cand_proved_req,
                             int *cand_depth_proved,
                             char proof_digest_out[65],
                             char *err_buf, size_t err_cap) {
    char path[1024];
    snprintf(path, sizeof(path), "%s/%s.wvc", cache_dir, key_hex);
    FILE *f = fopen(path, "rb");
    if (!f) return 0; /* normal cache miss */

    fseek(f, 0, SEEK_END);
    long fsz = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (fsz <= 0 || fsz > 1024 * 1024) {
        fclose(f);
        snprintf(err_buf, err_cap, "VC cache shard integrity FAILED (invalid size in '%s')", path);
        return -1;
    }
    char *raw = malloc((size_t)fsz + 1);
    if (!raw) { fclose(f); return 0; }
    size_t got = fread(raw, 1, (size_t)fsz, f);
    fclose(f);
    raw[got] = '\0';

    /* Locate `mac=` line at end and authenticate all preceding bytes + key_hex. */
    char *mac_line = strstr(raw, "\nmac=");
    if (!mac_line) {
        free(raw);
        snprintf(err_buf, err_cap, "VC cache shard integrity FAILED (missing MAC in '%s')", path);
        return -1;
    }
    size_t payload_len = (size_t)(mac_line - raw) + 1; /* include trailing '\n' before mac= */
    char file_mac[128] = "";
    {
        const char *mp = mac_line + 5;
        size_t mi = 0;
        while (mp[mi] && mp[mi] != '\n' && mp[mi] != '\r' && mi + 1 < sizeof(file_mac)) {
            file_mac[mi] = mp[mi];
            mi++;
        }
        file_mac[mi] = '\0';
    }
    if (!is_valid_hex64(file_mac)) {
        free(raw);
        snprintf(err_buf, err_cap, "VC cache shard integrity FAILED (malformed MAC in '%s')", path);
        return -1;
    }
    char *auth_buf = malloc(payload_len + 65);
    if (!auth_buf) { free(raw); return 0; }
    memcpy(auth_buf, raw, payload_len);
    memcpy(auth_buf + payload_len, key_hex, 64);
    char expect_mac[65];
    still_sha256_hex((const unsigned char *)auth_buf, payload_len + 64, expect_mac);
    free(auth_buf);
    if (strcmp(expect_mac, file_mac) != 0) {
        free(raw);
        snprintf(err_buf, err_cap,
                 "VC cache shard integrity FAILED (MAC mismatch / tampered shard '%s')", path);
        return -1;
    }

    /* Parse and cross-check every pinned field. */
    raw[payload_len] = '\0';
    const char *expect_mode = mod->strict_cert ? "cvc5_cpc_ethos" : "z3_qfbv";
    const char *expect_abi = vc_host_abi_id(mod);
    int expect_draft = (mod->draft_mode || fn->assurance.is_draft) ? 1 : 0;
    int expect_vall = mod->verify_all ? 1 : 0;
    uint32_t expect_taint = mir_func_taint_mask(mod, fn);
    uint32_t expect_eff = mir_func_effect_mask(mod, fn);
    int saw_hdr = 0, saw_key = 0, saw_mode = 0, saw_ver = 0, saw_cpc = 0, saw_cpc_sig = 0;
    int saw_edition = 0, saw_abi = 0, saw_draft = 0, saw_vall = 0, saw_taint = 0, saw_eff = 0;
    int saw_status = 0, saw_func = 0, saw_insts = 0, saw_mask = 0, saw_req_mask = 0, saw_proof = 0;
    int saw_depth = 0;
    if (cand_depth_proved) *cand_depth_proved = 0;
    uint32_t expected_mask_bytes = (total_insts + 7u) / 8u;
    if (cand_proved && total_insts) memset(cand_proved, 0, total_insts);
    if (cand_proved_req && total_insts) memset(cand_proved_req, 0, total_insts);

    char *cur = raw;
    while (*cur) {
        char *nl = strchr(cur, '\n');
        if (nl) *nl = '\0';
        if (!strcmp(cur, "wky_vc_shard v4")) {
            saw_hdr = 1;
        } else if (!strncmp(cur, "edition=", 8)) {
            if (strcmp(cur + 8, WKY_SEMANTIC_EDITION) != 0) goto tamper;
            saw_edition = 1;
        } else if (!strncmp(cur, "abi=", 4)) {
            if (strcmp(cur + 4, expect_abi) != 0) goto tamper;
            saw_abi = 1;
        } else if (!strncmp(cur, "draft=", 6)) {
            if ((int)strtol(cur + 6, NULL, 10) != expect_draft) goto tamper;
            saw_draft = 1;
        } else if (!strncmp(cur, "verify_all=", 11)) {
            if ((int)strtol(cur + 11, NULL, 10) != expect_vall) goto tamper;
            saw_vall = 1;
        } else if (!strncmp(cur, "fn_taint=", 9)) {
            if ((uint32_t)strtoul(cur + 9, NULL, 0) != expect_taint) goto tamper;
            saw_taint = 1;
        } else if (!strncmp(cur, "fn_eff=", 7)) {
            if ((uint32_t)strtoul(cur + 7, NULL, 0) != expect_eff) goto tamper;
            saw_eff = 1;
        } else if (!strncmp(cur, "cpc_sig=", 8)) {
            if (strcmp(cur + 8, WKY_CPC_SIG_SHA256) != 0) goto tamper;
            saw_cpc_sig = 1;
        } else if (!strncmp(cur, "depth_proved=", 13)) {
            if (cand_depth_proved) *cand_depth_proved = (strcmp(cur + 13, "1") == 0);
            if (strcmp(cur + 13, "0") != 0 && strcmp(cur + 13, "1") != 0) goto tamper;
            saw_depth = 1;
        } else if (!strncmp(cur, "key=", 4)) {
            if (strcmp(cur + 4, key_hex) != 0) goto tamper;
            saw_key = 1;
        } else if (!strncmp(cur, "mode=", 5)) {
            if (strcmp(cur + 5, expect_mode) != 0) goto tamper;
            saw_mode = 1;
        } else if (!strncmp(cur, "checker_ver=", 12)) {
            if ((uint32_t)strtoul(cur + 12, NULL, 10) != WKY_MIR_CHECKER_VERSION) goto tamper;
            saw_ver = 1;
        } else if (!strncmp(cur, "cpc_tree=", 9)) {
            if (strcmp(cur + 9, WKY_CPC_TREE_SHA256) != 0) goto tamper;
            saw_cpc = 1;
        } else if (!strncmp(cur, "status=", 7)) {
            if (strcmp(cur + 7, "OK") != 0) goto tamper;
            saw_status = 1;
        } else if (!strncmp(cur, "func=", 5)) {
            if (strcmp(cur + 5, fn->name) != 0) goto tamper;
            saw_func = 1;
        } else if (!strncmp(cur, "total_insts=", 12)) {
            if ((uint32_t)strtoul(cur + 12, NULL, 10) != total_insts) goto tamper;
            saw_insts = 1;
        } else if (!strncmp(cur, "proof_digest=", 13)) {
            if (!is_valid_hex64(cur + 13)) goto tamper;
            if (proof_digest_out) {
                memcpy(proof_digest_out, cur + 13, 64);
                proof_digest_out[64] = '\0';
            }
            saw_proof = 1;
        } else if (!strncmp(cur, "trap_free_hex=", 14)) {
            const char *hx = cur + 14;
            if (strlen(hx) != (size_t)expected_mask_bytes * 2u) goto tamper;
            for (uint32_t bi = 0; bi < expected_mask_bytes; ++bi) {
                int hi = hex_nibble(hx[bi * 2]);
                int lo = hex_nibble(hx[bi * 2 + 1]);
                if (hi < 0 || lo < 0) goto tamper;
                unsigned char byte_val = (unsigned char)((hi << 4) | lo);
                for (uint32_t bit = 0; bit < 8; ++bit) {
                    uint32_t idx = bi * 8u + bit;
                    if (idx < total_insts && cand_proved && (byte_val & (1u << bit)))
                        cand_proved[idx] = 1;
                }
            }
            saw_mask = 1;
        } else if (!strncmp(cur, "req_free_hex=", 13)) {
            const char *hx = cur + 13;
            if (strlen(hx) != (size_t)expected_mask_bytes * 2u) goto tamper;
            for (uint32_t bi = 0; bi < expected_mask_bytes; ++bi) {
                int hi = hex_nibble(hx[bi * 2]);
                int lo = hex_nibble(hx[bi * 2 + 1]);
                if (hi < 0 || lo < 0) goto tamper;
                unsigned char byte_val = (unsigned char)((hi << 4) | lo);
                for (uint32_t bit = 0; bit < 8; ++bit) {
                    uint32_t idx = bi * 8u + bit;
                    if (idx < total_insts && cand_proved_req && (byte_val & (1u << bit)))
                        cand_proved_req[idx] = 1;
                }
            }
            saw_req_mask = 1;
        }
        if (!nl) break;
        cur = nl + 1;
    }

    free(raw);
    if (!saw_hdr || !saw_key || !saw_mode || !saw_ver || !saw_cpc || !saw_cpc_sig ||
        !saw_edition || !saw_abi || !saw_draft || !saw_vall || !saw_taint || !saw_eff ||
        !saw_status || !saw_func || !saw_insts || !saw_mask || !saw_req_mask || !saw_proof || !saw_depth) {
        snprintf(err_buf, err_cap, "VC cache shard integrity FAILED (incomplete fields in '%s')", path);
        return -1;
    }
    return 1;

tamper:
    free(raw);
    snprintf(err_buf, err_cap,
             "VC cache shard integrity FAILED (field mismatch / tampered shard '%s')", path);
    return -1;
}

int vc_cache_save(const char *cache_dir, const char *key_hex,
                         const MirModule *mod, const MirFunc *fn,
                         uint32_t total_insts,
                         const unsigned char *cand_proved,
                         const unsigned char *cand_proved_req,
                         int depth_proved,
                         const char proof_digest[65]) {
    if (!vc_mkdir_p(cache_dir)) return 0;
    const char *mode_s = mod->strict_cert ? "cvc5_cpc_ethos" : "z3_qfbv";
    uint32_t mask_bytes = (total_insts + 7u) / 8u;
    char *mask_hex = malloc((size_t)mask_bytes * 2u + 1u);
    char *req_hex = malloc((size_t)mask_bytes * 2u + 1u);
    if (!mask_hex || !req_hex) { free(mask_hex); free(req_hex); return 0; }
    static const char hex[] = "0123456789abcdef";
    int allow_flags = (!mod->draft_mode && !fn->assurance.is_draft);
    for (uint32_t bi = 0; bi < mask_bytes; ++bi) {
        unsigned char b = 0, rb = 0;
        if (allow_flags) {
            for (uint32_t bit = 0; bit < 8; ++bit) {
                uint32_t idx = bi * 8u + bit;
                if (idx < total_insts) {
                    if (cand_proved && cand_proved[idx]) b |= (unsigned char)(1u << bit);
                    if (cand_proved_req && cand_proved_req[idx]) rb |= (unsigned char)(1u << bit);
                }
            }
        }
        mask_hex[bi * 2]     = hex[(b >> 4) & 0xF];
        mask_hex[bi * 2 + 1] = hex[b & 0xF];
        req_hex[bi * 2]      = hex[(rb >> 4) & 0xF];
        req_hex[bi * 2 + 1]  = hex[rb & 0xF];
    }
    mask_hex[mask_bytes * 2u] = '\0';
    req_hex[mask_bytes * 2u] = '\0';

    char *payload = NULL;
    size_t psz = 0;
    FILE *pf = open_memstream(&payload, &psz);
    if (!pf) { free(mask_hex); free(req_hex); return 0; }
    fprintf(pf,
            "wky_vc_shard v4\n"
            "key=%s\n"
            "mode=%s\n"
            "edition=%s\n"
            "abi=%s\n"
            "draft=%d\n"
            "verify_all=%d\n"
            "fn_taint=0x%x\n"
            "fn_eff=0x%x\n"
            "checker_ver=%u\n"
            "cpc_sig=%s\n"
            "cpc_tree=%s\n"
            "status=OK\n"
            "func=%s\n"
            "total_insts=%u\n"
            "trap_free_hex=%s\n"
            "req_free_hex=%s\n"
            "depth_proved=%d\n"
            "proof_digest=%s\n",
            key_hex, mode_s, WKY_SEMANTIC_EDITION, vc_host_abi_id(mod),
            (mod->draft_mode || fn->assurance.is_draft) ? 1 : 0,
            mod->verify_all ? 1 : 0,
            mir_func_taint_mask(mod, fn),
            mir_func_effect_mask(mod, fn),
            WKY_MIR_CHECKER_VERSION, WKY_CPC_SIG_SHA256, WKY_CPC_TREE_SHA256,
            fn->name, total_insts, mask_hex, req_hex, depth_proved ? 1 : 0, proof_digest);
    fclose(pf);
    free(mask_hex);
    free(req_hex);

    char *auth_buf = malloc(psz + 65);
    if (!auth_buf) { free(payload); return 0; }
    memcpy(auth_buf, payload, psz);
    memcpy(auth_buf + psz, key_hex, 64);
    char mac_hex[65];
    still_sha256_hex((const unsigned char *)auth_buf, psz + 64, mac_hex);
    free(auth_buf);

    char final_path[1024], tmp_path[1100];
    snprintf(final_path, sizeof(final_path), "%s/%s.wvc", cache_dir, key_hex);
    snprintf(tmp_path, sizeof(tmp_path), "%s/.%s.tmp.%ld", cache_dir, key_hex, (long)getpid());
    FILE *wf = fopen(tmp_path, "wb");
    if (!wf) { free(payload); return 0; }
    int ok = (fwrite(payload, 1, psz, wf) == psz) &&
             (fprintf(wf, "mac=%s\n", mac_hex) > 0);
    if (fclose(wf) != 0) ok = 0;
    free(payload);
    if (!ok) { unlink(tmp_path); return 0; }
    if (rename(tmp_path, final_path) != 0) { unlink(tmp_path); return 0; }
    return 1;
}

char *dx_to_smt_str(Arena *arena, const DxNode *n,
                           const DxSubst *substs, uint32_t subst_cnt) {
    char *buf = NULL;
    size_t sz = 0;
    FILE *mf = open_memstream(&buf, &sz);
    if (!mf) return "false";
    dx_emit_smt(mf, n, "v_", substs, subst_cnt);
    fclose(mf);
    char *res = arena_strdup(arena, buf);
    free(buf);
    return res;
}

char *dx_to_smt_measure66_str(Arena *arena, const DxNode *n,
                                     const DxSubst *substs, uint32_t subst_cnt) {
    char *buf = NULL;
    size_t sz = 0;
    FILE *mf = open_memstream(&buf, &sz);
    if (!mf) return "(_ bv0 66)";
    dx_emit_smt_measure66(mf, n, "v_", substs, subst_cnt);
    fclose(mf);
    char *res = arena_strdup(arena, buf);
    free(buf);
    return res;
}

static int dx_refs_all_bound_rec(const DxNode *n, const DxSubst *substs, uint32_t subst_cnt,
                                 const char **bound, uint32_t bcnt) {
    if (!n) return 1;
    if (n->kind == DX_VAR && !n->is_raw_smt && n->name) {
        for (uint32_t i = 0; i < bcnt; ++i)
            if (!strcmp(bound[i], n->name)) return 1;
        for (uint32_t s = 0; s < subst_cnt; ++s)
            if (!strcmp(substs[s].name, n->name)) return 1;
        return 0;
    }
    if (n->kind == DX_FIELD && n->flat_sym) {
        for (uint32_t s = 0; s < subst_cnt; ++s)
            if (!strcmp(substs[s].name, n->flat_sym)) return 1;
        return 0;
    }
    if (n->kind == DX_FORALL || n->kind == DX_EXISTS) {
        if (!dx_refs_all_bound_rec(n->cond, substs, subst_cnt, bound, bcnt)) return 0;
        if (!dx_refs_all_bound_rec(n->lhs, substs, subst_cnt, bound, bcnt)) return 0;
        if (bcnt >= 64u) return 0;
        const char *nb[64];
        if (bcnt) memcpy(nb, bound, sizeof(*nb) * bcnt);
        nb[bcnt] = n->name;
        return dx_refs_all_bound_rec(n->rhs, substs, subst_cnt, nb, bcnt + 1u);
    }
    return dx_refs_all_bound_rec(n->cond, substs, subst_cnt, bound, bcnt) &&
           dx_refs_all_bound_rec(n->lhs, substs, subst_cnt, bound, bcnt) &&
           dx_refs_all_bound_rec(n->rhs, substs, subst_cnt, bound, bcnt);
}

int dx_refs_all_bound(const DxNode *n, const DxSubst *substs, uint32_t subst_cnt) {
    return dx_refs_all_bound_rec(n, substs, subst_cnt, NULL, 0);
}

void qavec_push(QuantAssumVec *v, QuantAssum qa) {
    if (v->count == v->cap) {
        uint32_t nc = v->cap ? v->cap * 2 : 8;
        QuantAssum *ni = realloc(v->items, sizeof(*ni) * nc);
        if (!ni) abort();
        v->items = ni;
        v->cap = nc;
    }
    v->items[v->count++] = qa;
}

DxSubst *clone_substs_arena(Arena *arena, const DxSubst *src, uint32_t cnt) {
    if (!cnt) return NULL;
    DxSubst *dst = arena_alloc(arena, sizeof(*dst) * cnt);
    for (uint32_t i = 0; i < cnt; ++i) {
        dst[i].name = src[i].name;
        if (src[i].expr) {
            DxNode *cp = arena_alloc(arena, sizeof(*cp));
            *cp = *src[i].expr;
            dst[i].expr = cp;
        } else {
            dst[i].expr = NULL;
        }
    }
    return dst;
}

static void collect_dx_idx_rec(Arena *arena, const DxNode *n,
                               const DxSubst *substs, uint32_t subst_cnt,
                               const char **bound, uint32_t bcnt,
                               StrVec *terms) {
    if (!n || terms->count >= 24u) return;
    if (n->kind == DX_FORALL || n->kind == DX_EXISTS) {
        collect_dx_idx_rec(arena, n->cond, substs, subst_cnt, bound, bcnt, terms);
        collect_dx_idx_rec(arena, n->lhs, substs, subst_cnt, bound, bcnt, terms);
        if (bcnt < 64u) {
            const char *nb[64];
            if (bcnt) memcpy(nb, bound, sizeof(*nb) * bcnt);
            nb[bcnt] = n->name;
            collect_dx_idx_rec(arena, n->rhs, substs, subst_cnt, nb, bcnt + 1u, terms);
        }
        return;
    }
    if (n->kind == DX_INDEX && n->rhs) {
        int mentions_bound = 0;
        if (bcnt > 0) {
            const char *refs[32]; uint32_t rc = 0;
            dx_collect_all_refs(n->rhs, refs, &rc, 32);
            for (uint32_t r = 0; r < rc && !mentions_bound; ++r)
                for (uint32_t b = 0; b < bcnt; ++b)
                    if (!strcmp(refs[r], bound[b])) { mentions_bound = 1; break; }
        }
        if (!mentions_bound && n->rhs->sort.kind != DX_SORT_INT) {
            char *buf = NULL; size_t sz = 0;
            FILE *mf = open_memstream(&buf, &sz);
            if (mf) {
                DxSort u64s = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
                dx_emit_smt_as(mf, n->rhs, u64s, "v_", substs, subst_cnt);
                fclose(mf);
                char *idx_s = arena_strdup(arena, buf);
                strvec_push_unique(terms, idx_s);
                if (n->lhs && n->lhs->kind == DX_VAR && !n->lhs->is_raw_smt && n->lhs->name) {
                    for (uint32_t si = 0; si < subst_cnt; ++si) {
                        if (!strcmp(substs[si].name, n->lhs->name) && substs[si].expr &&
                            substs[si].expr->arr_base_off) {
                            strvec_push_unique(terms,
                                fmt_arena(arena, "(bvadd %s %s)", substs[si].expr->arr_base_off, idx_s));
                            break;
                        }
                    }
                }
                free(buf);
            }
        }
    }
    collect_dx_idx_rec(arena, n->cond, substs, subst_cnt, bound, bcnt, terms);
    collect_dx_idx_rec(arena, n->lhs, substs, subst_cnt, bound, bcnt, terms);
    collect_dx_idx_rec(arena, n->rhs, substs, subst_cnt, bound, bcnt, terms);
}

void collect_dx_index_terms(Arena *arena, const DxNode *n,
                            const DxSubst *substs, uint32_t subst_cnt,
                            StrVec *terms) {
    collect_dx_idx_rec(arena, n, substs, subst_cnt, NULL, 0, terms);
}

void emit_quant_assums_at(Arena *arena, FILE *df,
                          const QuantAssum *qas, uint32_t qa_cnt,
                          const char *const *terms, uint32_t term_cnt,
                          int expand_neighbors,
                          char *err_buf, size_t err_cap) {
    if (!qa_cnt || !term_cnt) return;
    StrVec exp = {0};
    for (uint32_t i = 0; i < term_cnt && exp.count < 256u; ++i) {
        if (!terms[i] || !terms[i][0]) continue;
        strvec_push_unique(&exp, terms[i]);
        if (expand_neighbors && i < 16u && exp.count + 2u <= 256u &&
            strncmp(terms[i], "(_ bv", 5) != 0) {
            strvec_push_unique(&exp, fmt_arena(arena, "(bvadd %s (_ bv1 64))", terms[i]));
            strvec_push_unique(&exp, fmt_arena(arena, "(bvsub %s (_ bv1 64))", terms[i]));
        }
    }
    for (int qi = (int)qa_cnt - 1; qi >= 0; --qi) {
        const QuantAssum *qa = &qas[qi];
        const char *pc = (qa->pc_sym && qa->pc_sym[0]) ? qa->pc_sym : "true";
        uint32_t cur_exp = exp.count;
        if (qa->is_vec_edit) {
            const char *lo_plus_add = fmt_arena(arena, "(bvadd %s %s)", qa->lo_sym, qa->ve_added_sym);
            for (uint32_t ti = 0; ti < cur_exp; ++ti) {
                const char *k = exp.items[ti];
                const char *in_new = fmt_arena(arena, "(bvult %s %s)", k, qa->ve_new_len_sym);
                const char *in_pre = fmt_arena(arena, "(bvult %s %s)", k, qa->lo_sym);
                const char *in_mid = fmt_arena(arena, "(bvult %s %s)", k, lo_plus_add);
                const char *src_k = (!qa->ve_insert_val && qa->src_entry_sym)
                    ? fmt_arena(arena, "(bvadd %s (bvsub %s %s))",
                                qa->src_base_off ? qa->src_base_off : "(_ bv0 64)",
                                k, qa->lo_sym)
                    : NULL;
                const char *mid_v = qa->ve_insert_val
                    ? qa->ve_insert_val
                    : (src_k ? fmt_arena(arena, "(select %s %s)", qa->src_entry_sym, src_k)
                             : fmt_arena(arena, "(select %s %s)", qa->dst_entry_sym, k));
                const char *suf_k = fmt_arena(arena, "(bvadd %s (bvsub %s %s))", qa->hi_excl_sym, k, lo_plus_add);
                const char *suf_v = fmt_arena(arena, "(select %s %s)", qa->dst_entry_sym, suf_k);
                const char *pre_v = fmt_arena(arena, "(select %s %s)", qa->dst_entry_sym, k);
                const char *rhs_v = fmt_arena(arena, "(ite %s %s (ite %s %s %s))",
                                              in_pre, pre_v, in_mid, mid_v, suf_v);
                fprintf(df, "(assert (=> (and %s %s) (= (select %s %s) %s)))\n",
                        pc, in_new, qa->dst_exit_sym, k, rhs_v);
                if (exp.count < 256u) strvec_push_unique(&exp, suf_k);
                if (src_k && exp.count < 256u) strvec_push_unique(&exp, src_k);
            }
        } else if (qa->is_sorted_arr) {
            for (uint32_t ti = 0; ti < cur_exp; ++ti) {
                const char *k = exp.items[ti];
                if (qa->dst_entry_sym) {
                    const char *out_rng = fmt_arena(arena, "(or (bvult %s %s) (bvuge %s %s))",
                                                    k, qa->lo_sym, k, qa->hi_excl_sym);
                    fprintf(df, "(assert (=> (and %s %s) (= (select %s %s) (select %s %s))))\n",
                            pc, out_rng, qa->dst_exit_sym, k, qa->dst_entry_sym, k);
                }
                const char *k1 = fmt_arena(arena, "(bvadd %s (_ bv1 64))", k);
                const char *in_pair = fmt_arena(arena, "(and (bvule %s %s) (and (bvult %s %s) (bvult %s %s)))",
                                                qa->lo_sym, k, k, qa->hi_excl_sym, k1, qa->hi_excl_sym);
                if (qa->elem_sort.kind == DX_SORT_BV) {
                    const char *le_op = qa->elem_sort.is_signed ? "bvsle" : "bvule";
                    fprintf(df, "(assert (=> (and %s %s) (%s (select %s %s) (select %s %s))))\n",
                            pc, in_pair, le_op, qa->dst_exit_sym, k, qa->dst_exit_sym, k1);
                } else if (qa->elem_sort.kind == DX_SORT_BOOL) {
                    fprintf(df, "(assert (=> (and %s %s) (=> (select %s %s) (select %s %s))))\n",
                            pc, in_pair, qa->dst_exit_sym, k, qa->dst_exit_sym, k1);
                }
            }
        } else if (qa->is_eq_arr) {
            for (uint32_t ti = 0; ti < cur_exp; ++ti) {
                const char *k = exp.items[ti];
                const char *in_rng = fmt_arena(arena, "(bvult %s %s)", k, qa->hi_excl_sym);
                const char *ak = (qa->src_base_off && strcmp(qa->src_base_off, "(_ bv0 64)") != 0)
                    ? fmt_arena(arena, "(bvadd %s %s)", qa->src_base_off, k) : k;
                const char *bk = (qa->dst_base_off && strcmp(qa->dst_base_off, "(_ bv0 64)") != 0)
                    ? fmt_arena(arena, "(bvadd %s %s)", qa->dst_base_off, k) : k;
                fprintf(df, "(assert (=> (and %s %s) (= (select %s %s) (select %s %s))))\n",
                        pc, in_rng, qa->src_entry_sym, ak, qa->dst_entry_sym, bk);
            }
        } else if (qa->is_ne_needle) {
            for (uint32_t ti = 0; ti < cur_exp; ++ti) {
                const char *k = exp.items[ti];
                const char *in_rng = fmt_arena(arena, "(bvult %s %s)", k, qa->hi_excl_sym);
                const char *ak = (qa->src_base_off && strcmp(qa->src_base_off, "(_ bv0 64)") != 0)
                    ? fmt_arena(arena, "(bvadd %s %s)", qa->src_base_off, k) : k;
                fprintf(df, "(assert (=> (and %s %s) (not (= (select %s %s) %s))))\n",
                        pc, in_rng, qa->src_entry_sym, ak, qa->val_sym);
            }
        } else if (qa->is_prefix_arr) {
            const char *eff_pc = (qa->guard_sym && strcmp(qa->guard_sym, "true") != 0)
                                     ? fmt_arena(arena, "(and %s %s)", pc, qa->guard_sym)
                                     : pc;
            for (uint32_t ti = 0; ti < cur_exp; ++ti) {
                const char *k = exp.items[ti];
                const char *in_rng = fmt_arena(arena, "(and (bvule %s %s) (bvult %s %s))",
                                               qa->lo_sym, k, k, qa->hi_excl_sym);
                if (qa->step_abs > 1u) {
                    const char *diff = qa->step_anchor_sym
                        ? fmt_arena(arena, "(bvsub %s %s)", qa->step_anchor_sym, k)
                        : fmt_arena(arena, "(bvsub %s %s)", k, qa->lo_sym);
                    in_rng = fmt_arena(arena, "(and %s (= (bvurem %s (_ bv%llu 64)) (_ bv0 64)))",
                                       in_rng, diff, (unsigned long long)qa->step_abs);
                }
                if (qa->idx_cond_op && qa->idx_cond_rhs) {
                    const char *cp = fmt_arena(arena, "(%s %s %s)", qa->idx_cond_op, k, qa->idx_cond_rhs);
                    if (qa->idx_cond_neg) cp = fmt_arena(arena, "(not %s)", cp);
                    in_rng = fmt_arena(arena, "(and %s %s)", in_rng, cp);
                }
                if (qa->non_empty_sym && qa->non_empty_sym[0]) {
                    in_rng = fmt_arena(arena, "(and %s %s)", qa->non_empty_sym, in_rng);
                }
                const char *rhs_v = NULL;
                if (qa->is_copy) {
                    const char *sk = k;
                    if (qa->src_rev_sum && qa->src_rev_sum[0]) {
                        sk = fmt_arena(arena, "(bvsub %s %s)", qa->src_rev_sum, k);
                    } else {
                        if (qa->dst_base_off && strcmp(qa->dst_base_off, "(_ bv0 64)") != 0)
                            sk = fmt_arena(arena, "(bvsub %s %s)", sk, qa->dst_base_off);
                        if (qa->src_base_off && strcmp(qa->src_base_off, "(_ bv0 64)") != 0)
                            sk = fmt_arena(arena, "(bvadd %s %s)", qa->src_base_off, sk);
                    }
                    rhs_v = fmt_arena(arena, "(select %s %s)", qa->src_entry_sym, sk);
                    if (exp.count < 256u) strvec_push_unique(&exp, sk);
                } else if (qa->is_linear_fill) {
                    const char *raw_v = fmt_arena(arena, "(bvadd %s (bvmul %s %s))",
                                                  qa->lin_offset_sym, qa->lin_slope_sym, k);
                    if (qa->lin_cast_w > 0 && qa->lin_cast_w < 64u)
                        rhs_v = fmt_arena(arena, "((_ extract %u 0) %s)", qa->lin_cast_w - 1u, raw_v);
                    else if (qa->lin_cast_w > 64u)
                        rhs_v = fmt_arena(arena, "((_ %s %u) %s)",
                                          qa->elem_sort.is_signed ? "sign_extend" : "zero_extend",
                                          qa->lin_cast_w - 64u, raw_v);
                    else
                        rhs_v = raw_v;
                } else {
                    rhs_v = qa->val_sym;
                }
                if (qa->is_partial_guard) {
                    fprintf(df, "(assert (=> (and %s %s) (= (select %s %s) %s)))\n",
                            eff_pc, in_rng, qa->dst_exit_sym, k, rhs_v);
                } else {
                    fprintf(df, "(assert (=> %s (= (select %s %s) (ite %s %s (select %s %s)))))\n",
                            eff_pc, qa->dst_exit_sym, k, in_rng, rhs_v, qa->dst_entry_sym, k);
                }
            }
        } else if (qa->node) {
            (void)dx_instantiate_forall_assume(arena, qa->node, "v_",
                                               qa->subs, qa->sub_cnt,
                                               pc, exp.items, cur_exp,
                                               df, err_buf, err_cap);
        }
    }
    strvec_free(&exp);
}

int contract_scalar_arr_info(const MirType *t, uint64_t *len_out, DxSort *elem_sort_out) {
    if (!t || t->kind != MIR_TY_ARRAY || !t->inner || t->array_len == 0)
        return 0;
    DxSort es;
    if (!contract_val_sort(t->inner, &es) ||
        (es.kind != DX_SORT_BV && es.kind != DX_SORT_BOOL && es.kind != DX_SORT_FLOAT))
        return 0;
    if (len_out) *len_out = t->array_len;
    if (elem_sort_out) *elem_sort_out = es;
    return 1;
}

int contract_arr_all_valid(const SymVal *astate, const ScalarArr *sa) {
    if (sa->is_smt_arr) return astate[sa->elem_off].valid;
    for (uint64_t k = 0; k < sa->len; ++k)
        if (!astate[sa->elem_off + k].valid) return 0;
    return 1;
}

void emit_smt_arr_sort(FILE *f, DxSort elem_sort) {
    fputs("(Array (_ BitVec 64) ", f);
    dx_emit_sort(f, elem_sort);
    fputc(')', f);
}

void emit_smt_arr_zero(FILE *f, DxSort elem_sort) {
    fputs("((as const ", f);
    emit_smt_arr_sort(f, elem_sort);
    fputs(") ", f);
    if (elem_sort.kind == DX_SORT_BV)
        fprintf(f, "(_ bv0 %u)", elem_sort.width);
    else if (elem_sort.kind == DX_SORT_BOOL)
        fputs("false", f);
    fputc(')', f);
}

void push_arr_state_subst(Arena *arena, SubstVec *sv, const char *name,
                          const SymVal *astate, const ScalarArr *sa) {
    if (sa->is_smt_arr) {
        substvec_push(sv, name, astate[sa->elem_off].sym, sa->elem_sort);
    } else {
        substvec_push_arr(sv, name,
                          clone_arr_state_syms(arena, astate, sa),
                          sa->len, sa->elem_sort);
    }
}

void push_arr_entry_subst(Arena *arena, SubstVec *sv, const char *name,
                          const ScalarArr *sa) {
    if (sa->entry_len_sym)
        substvec_push(sv, fmt_arena(arena, "%s__len", name), sa->entry_len_sym,
                      (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 1 });
    if (sa->is_smt_arr) {
        substvec_push(sv, name, sa->entry_arr_sym, sa->elem_sort);
    } else {
        substvec_push_arr(sv, name,
                          clone_arr_entry_syms(arena, sa),
                          sa->len, sa->elem_sort);
    }
}

const char *const *clone_arr_state_syms(Arena *arena, const SymVal *astate, const ScalarArr *sa) {
    const char **cp = arena_alloc(arena, sizeof(*cp) * sa->len);
    for (uint64_t k = 0; k < sa->len; ++k) cp[k] = astate[sa->elem_off + k].sym;
    return cp;
}

const char *const *clone_arr_entry_syms(Arena *arena, const ScalarArr *sa) {
    const char **cp = arena_alloc(arena, sizeof(*cp) * sa->len);
    for (uint64_t k = 0; k < sa->len; ++k) cp[k] = sa->entry_elems[k];
    return cp;
}

int build_loop_substs(Arena *arena, uint32_t lc,
                             const NaturalLoop *lp,
                             const SymVal *state,
                             const TrackedField *tfields, uint32_t tf_count,
                             const SymVal *fstate,
                             const ScalarArr *sarrs, uint32_t sa_count,
                             const SymVal *astate,
                             const DxNode *target_node,
                             SubstVec *sv_out) {
    sv_out->count = 0;
    for (uint32_t k = 0; k < lp->lvar_cnt; ++k) {
        uint32_t lid = lp->lvar_local_ids[k];
        if (lid >= lc) continue;
        int sai = find_scalar_arr(sarrs, sa_count, lid);
        if (sai >= 0) {
            if (contract_arr_all_valid(astate, &sarrs[sai])) {
                push_arr_state_subst(arena, sv_out, lp->lvars[k].name, astate, &sarrs[sai]);
            }
            if (sarrs[sai].entry_len_sym && state[lid].valid && state[lid].is_slice_len)
                substvec_push(sv_out, fmt_arena(arena, "%s__len", lp->lvars[k].name),
                              state[lid].sym, state[lid].sort);
            continue;
        }
        if (state[lid].has_vec_meta) {
            DxSort ls = { .kind = DX_SORT_BV, .width = 64, .is_signed = 1 };
            if (state[lid].vec_len)
                substvec_push(sv_out, fmt_arena(arena, "%s__len", lp->lvars[k].name),
                              state[lid].vec_len, ls);
            if (state[lid].vec_cap)
                substvec_push(sv_out, fmt_arena(arena, "%s__cap", lp->lvars[k].name),
                              state[lid].vec_cap, ls);
            continue;
        }
        if (state[lid].valid) {
            const char *cs = coerce_sym_bv(arena, state[lid], lp->lvars[k].sort);
            if (cs) substvec_push(sv_out, lp->lvars[k].name, cs, lp->lvars[k].sort);
        }
        for (uint32_t fi = 0; fi < tf_count; ++fi) {
            if (tfields[fi].local_id != lid || tfields[fi].has_elem_idx || !fstate[fi].valid) continue;
            substvec_push(sv_out,
                          fmt_arena(arena, "%s__%s", lp->lvars[k].name, tfields[fi].field_name),
                          fstate[fi].sym, tfields[fi].sort);
        }
        for (uint32_t si = 0; si < sa_count; ++si) {
            if (!sarrs[si].has_field_idx || sarrs[si].local_id != lid) continue;
            if (!contract_arr_all_valid(astate, &sarrs[si])) continue;
            push_arr_state_subst(arena, sv_out,
                                 fmt_arena(arena, "%s__%s", lp->lvars[k].name, sarrs[si].field_name),
                                 astate, &sarrs[si]);
        }
    }
    return dx_refs_all_bound(target_node, sv_out->subs, sv_out->count);
}

static int dx_node_runtime_evaluable(const DxNode *n, int depth) {
    if (!n || depth > 64) return 0;
    if (n->is_post) return 0;
    if (n->sort.kind == DX_SORT_BV && !n->is_wrap && dx_math_bv_sort(n).width >= 512u)
        return 0;
    switch (n->kind) {
    case DX_BOOL:
    case DX_INT:
    case DX_VAR:
        return 1;
    case DX_FIELD:
        return dx_node_runtime_evaluable(n->lhs, depth + 1);
    case DX_INDEX:
    case DX_FORALL:
    case DX_EXISTS:
    case DX_SEQ_EMPTY:
    case DX_SEQ_CONTENTS:
    case DX_SEQ_LEN:
    case DX_SEQ_SLICE:
    case DX_SEQ_CONCAT:
    case DX_SEQ_PUSH:
        return 0;
    case DX_ITE:
        return dx_node_runtime_evaluable(n->cond, depth + 1) &&
               dx_node_runtime_evaluable(n->lhs, depth + 1) &&
               dx_node_runtime_evaluable(n->rhs, depth + 1);
    case DX_CAST:
        if (n->sort.kind == DX_SORT_INT || (n->sort.kind == DX_SORT_BV && n->sort.width > 128u))
            return 0;
        return dx_node_runtime_evaluable(n->lhs, depth + 1);
    case DX_UNOP:
        return dx_node_runtime_evaluable(n->lhs, depth + 1);
    case DX_BINOP:
        if (!n->is_wrap && n->op >= DOP_EQ && n->op <= DOP_GE &&
            n->lhs && n->rhs &&
            (n->lhs->sort.kind == DX_SORT_BV || n->rhs->sort.kind == DX_SORT_BV) &&
            dx_math_cmp_sort(n->lhs, n->rhs).width >= 512u)
            return 0;
        if (!n->is_wrap && (n->op == DOP_DIV || n->op == DOP_MOD || n->op == DOP_MUL)) {
            DxSort ms = dx_math_bv_sort(n);
            if (ms.kind == DX_SORT_BV && ms.width > 128u) return 0;
        }
        return dx_node_runtime_evaluable(n->lhs, depth + 1) &&
               dx_node_runtime_evaluable(n->rhs, depth + 1);
    }
    return 0;
}

static int struct_inv_runtime_evaluable(Arena *arena, const MirModule *mod,
                                        const MirStruct *s, int depth) {
    if (!s || depth > 32 || s->is_opaque) return 1;
    if (s->inv_expr && s->inv_expr[0]) {
        DxVarVec vars = {0};
        for (uint32_t fi = 0; fi < s->field_count; ++fi) {
            DxSort fs;
            if (!contract_val_sort(s->fields[fi].type, &fs)) continue;
            dxvarvec_push(&vars, (DxVar){ .name = s->fields[fi].name, .sort = fs, .mir_type = s->fields[fi].type });
        }
        DxNode *inv = NULL;
        int esc = 0;
        char err[256] = "";
        int ok = dx_parse_and_check(arena, mod, s->inv_expr, vars.items, vars.count, 0, 0, 1,
                                    &inv, NULL, &esc, err, sizeof(err)) &&
                 dx_node_runtime_evaluable(inv, 0);
        free(vars.items);
        if (!ok) return 0;
    }
    for (uint32_t fi = 0; fi < s->field_count; ++fi) {
        const MirType *ft = s->fields[fi].type;
        if (ft && ft->kind == MIR_TY_STRUCT) {
            if (!struct_inv_runtime_evaluable(arena, mod, mir_find_struct(mod, ft->name), depth + 1))
                return 0;
        }
    }
    return 1;
}

int wky_mir_func_requires_is_runtime_evaluable(Arena *arena, const MirModule *mod, const MirFunc *fn) {
    if (!mod || !fn) return 1;
    if (fn->requires_expr && fn->requires_expr[0]) {
        DxVarVec vars = {0};
        for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
            DxSort ps;
            if (!contract_val_sort(fn->params[pi].type, &ps)) continue;
            dxvarvec_push(&vars, (DxVar){ .name = fn->params[pi].name, .sort = ps, .mir_type = fn->params[pi].type });
        }
        DxNode *req = NULL;
        int esc = 0;
        char err[256] = "";
        int ok = dx_parse_and_check(arena, mod, fn->requires_expr, vars.items, vars.count, 0, 0, 1,
                                    &req, NULL, &esc, err, sizeof(err)) &&
                 dx_node_runtime_evaluable(req, 0);
        free(vars.items);
        if (!ok) return 0;
    }
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        if (fn->params[pi].mode == MIR_MODE_OUT) continue;
        const MirType *pt = fn->params[pi].type;
        if (pt && (pt->kind == MIR_TY_VIEW_REF || pt->kind == MIR_TY_OWNER || pt->kind == MIR_TY_HEAP))
            pt = pt->inner;
        if (pt && pt->kind == MIR_TY_STRUCT) {
            if (!struct_inv_runtime_evaluable(arena, mod, mir_find_struct(mod, pt->name), 0))
                return 0;
        } else if (pt && pt->kind == MIR_TY_ARRAY && pt->inner && pt->inner->kind == MIR_TY_STRUCT) {
            if (mir_type_has_inv(mod, pt)) return 0;
        }
    }
    return 1;
}

static int parse_struct_inv_node(Arena *arena, const MirModule *mod, const MirStruct *s,
                                 DxNode **out, char *err_buf, size_t err_cap) {
    *out = NULL;
    if (!s || !s->inv_expr || !s->inv_expr[0] || s->is_opaque) return 1;
    DxVarVec vars = {0};
    for (uint32_t fi = 0; fi < s->field_count; ++fi) {
        DxSort fs;
        if (!contract_val_sort(s->fields[fi].type, &fs)) continue;
        dxvarvec_push(&vars, (DxVar){ .name = s->fields[fi].name, .sort = fs, .mir_type = s->fields[fi].type });
    }
    int esc = 0;
    int ok = dx_parse_and_check(arena, mod, s->inv_expr, vars.items, vars.count, 0, 0, 1,
                                out, NULL, &esc, err_buf, err_cap);
    free(vars.items);
    if (!ok) return 0;
    if (dx_has_post(*out)) {
        snprintf(err_buf, err_cap, "struct '%s' @inv(...) cannot use post(...)", s->name);
        return 0;
    }
    return 1;
}

/* Returns 1 if every applicable @inv obligation was emitted/assumed,
 * 0 if any @inv could not be statically checked/assumed (fail-closed for caller proof flag). */
int emit_local_inv(Arena *arena, const MirModule *mod, const MirFunc *fn,
                          FILE *df, Obligation **obs_p, uint32_t *ob_cnt_p, uint32_t *ob_cap_p,
                          const char *pc_sym, uint32_t lid, const MirType *ty,
                          int has_elem_idx, uint64_t elem_idx,
                          const TrackedField *tfields, uint32_t tf_count,
                          const SymVal *fstate, int is_assume,
                          uint32_t line, uint32_t col, const char *ctx_desc) {
    if (!ty || !mir_type_has_inv(mod, ty)) return 1;
    if (ty->kind == MIR_TY_VIEW_REF || ty->kind == MIR_TY_OWNER || ty->kind == MIR_TY_HEAP) {
        return emit_local_inv(arena, mod, fn, df, obs_p, ob_cnt_p, ob_cap_p, pc_sym,
                              lid, ty->inner, has_elem_idx, elem_idx, tfields, tf_count, fstate,
                              is_assume, line, col, ctx_desc);
    }
    if (ty->kind == MIR_TY_ARRAY && ty->inner && mir_type_has_inv(mod, ty->inner)) {
        if (has_elem_idx || ty->array_len > 64) {
            if (!is_assume) {
                if (*ob_cnt_p == *ob_cap_p) {
                    uint32_t nc = *ob_cap_p ? *ob_cap_p * 2 : 32;
                    Obligation *no = realloc(*obs_p, sizeof(*no) * nc);
                    if (!no) abort();
                    *obs_p = no; *ob_cap_p = nc;
                }
                (*obs_p)[(*ob_cnt_p)++] = (Obligation){
                    .pc = pc_sym, .cond = "false", .line = line, .col = col,
                    .kind = "invariant", .expr = "array element @inv",
                    .desc = fmt_arena(arena, "cannot statically verify @inv on large/nested array in %s (fail-closed)", ctx_desc),
                    .hint = "use a smaller fixed-size array (<= 64) or check invariants per element"
                };
            }
            return 0;
        }
        int all_ok = 1;
        for (uint64_t ei = 0; ei < ty->array_len; ++ei) {
            if (!emit_local_inv(arena, mod, fn, df, obs_p, ob_cnt_p, ob_cap_p, pc_sym,
                                lid, ty->inner, 1, ei, tfields, tf_count, fstate,
                                is_assume, line, col, ctx_desc))
                all_ok = 0;
        }
        return all_ok;
    }
    if (ty->kind != MIR_TY_STRUCT || !ty->name) return 1;
    const MirStruct *s = mir_find_struct(mod, ty->name);
    if (!s || s->is_opaque) return 1;
    int all_ok = 1;
    if (s->inv_expr && s->inv_expr[0]) {
        DxNode *inv_n = NULL;
        char ierr[256] = "";
        int ok = parse_struct_inv_node(arena, mod, s, &inv_n, ierr, sizeof(ierr));
        if (!ok) {
            if (!is_assume) {
                if (*ob_cnt_p == *ob_cap_p) {
                    uint32_t nc = *ob_cap_p ? *ob_cap_p * 2 : 32;
                    Obligation *no = realloc(*obs_p, sizeof(*no) * nc);
                    if (!no) abort();
                    *obs_p = no; *ob_cap_p = nc;
                }
                (*obs_p)[(*ob_cnt_p)++] = (Obligation){
                    .pc = pc_sym, .cond = "false", .line = line, .col = col,
                    .kind = "invariant", .expr = s->inv_expr,
                    .desc = fmt_arena(arena, "invalid struct '%s' @inv(%s): %s", s->name, s->inv_expr, ierr),
                    .hint = "write @inv(...) using the struct's scalar field names"
                };
            }
            return 0;
        }
        SubstVec sv = {0};
        for (uint32_t fi = 0; fi < s->field_count; ++fi) {
            int tfi = find_tracked_field_elem(tfields, tf_count, lid, fi, has_elem_idx, elem_idx);
            if (tfi >= 0 && fstate[tfi].valid) {
                substvec_push(&sv, s->fields[fi].name, fstate[tfi].sym, fstate[tfi].sort);
            }
        }
        int bound = dx_refs_all_bound(inv_n, sv.subs, sv.count);
        if (bound) {
            char *inv_smt = dx_to_smt_str(arena, inv_n, sv.subs, sv.count);
            if (is_assume) {
                fprintf(df, "(assert (=> %s %s))\n", pc_sym, inv_smt);
            } else {
                if (*ob_cnt_p == *ob_cap_p) {
                    uint32_t nc = *ob_cap_p ? *ob_cap_p * 2 : 32;
                    Obligation *no = realloc(*obs_p, sizeof(*no) * nc);
                    if (!no) abort();
                    *obs_p = no; *ob_cap_p = nc;
                }
                (*obs_p)[(*ob_cnt_p)++] = (Obligation){
                    .pc = pc_sym, .cond = inv_smt, .line = line, .col = col,
                    .kind = "invariant", .expr = s->inv_expr,
                    .desc = fmt_arena(arena, "struct '%s' invariant @inv(%s) may be violated (%s)",
                                      s->name, s->inv_expr, ctx_desc),
                    .hint = "restore or establish the struct @inv(...) before construction completes, calls, or returns"
                };
            }
        } else {
            all_ok = 0;
            if (!is_assume) {
                if (*ob_cnt_p == *ob_cap_p) {
                    uint32_t nc = *ob_cap_p ? *ob_cap_p * 2 : 32;
                    Obligation *no = realloc(*obs_p, sizeof(*no) * nc);
                    if (!no) abort();
                    *obs_p = no; *ob_cap_p = nc;
                }
                (*obs_p)[(*ob_cnt_p)++] = (Obligation){
                    .pc = pc_sym, .cond = "false", .line = line, .col = col,
                    .kind = "invariant", .expr = s->inv_expr,
                    .desc = fmt_arena(arena, "struct '%s' invariant @inv(%s) references unmodeled state (%s, fail-closed)",
                                      s->name, s->inv_expr, ctx_desc),
                    .hint = "initialize all @inv(...) fields with modeled scalar expressions"
                };
            }
        }
        substvec_free(&sv);
    }
    /* Nested struct field invariants are checked at nested FINISH_STRUCT;
     * mark all_ok = 0 when a struct contains an un-inlined nested @inv field
     * so callers keep runtime entry checks until nested field paths are flattened. */
    for (uint32_t fi = 0; fi < s->field_count; ++fi) {
        if (mir_type_has_inv(mod, s->fields[fi].type)) {
            all_ok = 0;
            break;
        }
    }
    return all_ok;
}

const char *resolve_sym_idx64(Arena *arena, uint32_t lc, const SymVal *state,
                                     const MirSymExpr *ix) {
    if (!ix) return NULL;
    if (ix->kind == MIR_SYM_CONST && ix->value >= 0)
        return fmt_arena(arena, "(_ bv%llu 64)", (unsigned long long)ix->value);
    if ((ix->kind == MIR_SYM_LOCAL || ix->kind == MIR_SYM_AFFINE) &&
        ix->local_id < lc && state[ix->local_id].valid) {
        DxSort u64s = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
        const char *isym = coerce_sym_bv(arena, state[ix->local_id], u64s);
        if (!isym) return NULL;
        if (ix->kind == MIR_SYM_AFFINE) {
            if (ix->scale != 1)
                isym = fmt_arena(arena, "(bvmul %s (_ bv%llu 64))",
                                 isym, (unsigned long long)(uint64_t)ix->scale);
            if (ix->value != 0)
                isym = fmt_arena(arena, "(bvadd %s (_ bv%llu 64))",
                                 isym, (unsigned long long)(uint64_t)ix->value);
        }
        return isym;
    }
    return NULL;
}

void check_loop_backedge(Arena *arena, const MirModule *mod, const MirFunc *fn,
                                FILE *df, Obligation **obs_p, uint32_t *ob_cnt_p, uint32_t *ob_cap_p,
                                const char *pc_sym, const NaturalLoop *blp,
                                const SymVal *state,
                                const TrackedField *tfields, uint32_t tf_count,
                                const SymVal *fstate,
                                const ScalarArr *sarrs, uint32_t sa_count,
                                const SymVal *astate,
                                const QuantAssum *qas, uint32_t qa_cnt,
                                const char *const *idx_terms, uint32_t idx_cnt,
                                uint32_t *sym_seq_p,
                                int check_total, uint32_t bln, uint32_t col,
                                char *err_buf, size_t err_cap) {
    uint32_t lc = fn->local_count;
    #define BE_PUSH_OB(cond_s, knd, ex, dsc, hnt) do { \
        fflush(df); \
        long _bep = ftell(df); \
        if (*ob_cnt_p == *ob_cap_p) { \
            uint32_t nc = *ob_cap_p ? *ob_cap_p * 2 : 32; \
            Obligation *no = realloc(*obs_p, sizeof(*no) * nc); \
            if (!no) abort(); \
            *obs_p = no; *ob_cap_p = nc; \
        } \
        (*obs_p)[(*ob_cnt_p)++] = (Obligation){ \
            .pc = pc_sym, .cond = (cond_s), .line = bln, .col = col, \
            .kind = (knd), .expr = (ex), .desc = (dsc), .hint = (hnt), \
            .decl_len = (_bep > 0) ? (size_t)_bep : 0 }; \
    } while (0)

    if (blp->kind == LOOP_ANNOTATED) {
        SubstVec bsv = {0};
        if (build_loop_substs(arena, lc, blp, state, tfields, tf_count, fstate,
                              sarrs, sa_count, astate, blp->inv_node, &bsv)) {
            if (dx_has_forall(blp->inv_node)) {
                DxQuantOblig *qobs = NULL; uint32_t qcnt = 0, qcap = 0;
                DxDefinedOb *ldefs = NULL; uint32_t ldcnt = 0, ldcap = 0;
                const char **sks = NULL; uint32_t skc = 0, skcap = 0;
                char qerr[256] = "";
                if (!dx_skolemize_forall_dyn(arena, blp->inv_node, "v_", bsv.subs, bsv.count,
                                             df, sym_seq_p, "true", &qobs, &qcnt, &qcap,
                                             &ldefs, &ldcnt, &ldcap, &sks, &skc, &skcap, qerr, sizeof(qerr))) {
                    BE_PUSH_OB("false", "loop_invariant", blp->inv_expr,
                               fmt_arena(arena, "invalid forall in loop @invariant(%s): %s", blp->inv_expr, qerr),
                               "keep forall(...) at top level, inside '&&', or on one side of '||' / implication");
                } else {
                    if (qa_cnt > 0) {
                        StrVec all_t = {0};
                        for (uint32_t si = 0; si < skc; ++si) strvec_push_unique(&all_t, sks[si]);
                        for (uint32_t ti = 0; ti < idx_cnt; ++ti) strvec_push_unique(&all_t, idx_terms[ti]);
                        collect_dx_index_terms(arena, blp->inv_node, bsv.subs, bsv.count, &all_t);
                        emit_quant_assums_at(arena, df, qas, qa_cnt, all_t.items, all_t.count, 1, err_buf, err_cap);
                        strvec_free(&all_t);
                    }
                    fflush(df);
                    long _bep = ftell(df);
                    size_t _dlen = (_bep > 0) ? (size_t)_bep : 0;
                    for (uint32_t di = 0; di < ldcnt; ++di) {
                        if (*ob_cnt_p == *ob_cap_p) {
                            uint32_t nc = *ob_cap_p ? *ob_cap_p * 2 : 32;
                            Obligation *no = realloc(*obs_p, sizeof(*no) * nc);
                            if (no) { *obs_p = no; *ob_cap_p = nc; }
                        }
                        const char *gpc = (!strcmp(ldefs[di].guard_smt, "true"))
                                              ? pc_sym : fmt_arena(arena, "(and %s %s)", pc_sym, ldefs[di].guard_smt);
                        if (*ob_cnt_p < *ob_cap_p)
                            (*obs_p)[(*ob_cnt_p)++] = (Obligation){
                                .pc = gpc, .cond = ldefs[di].smt_pred, .line = bln, .col = col,
                                .kind = ldefs[di].kind, .expr = blp->inv_expr,
                                .desc = fmt_arena(arena, "%s (loop @invariant(%s))", ldefs[di].desc, blp->inv_expr),
                                .hint = "guard division/modulo/shift/index inside loop @invariant(...)",
                                .decl_len = _dlen
                            };
                    }
                    for (uint32_t qi = 0; qi < qcnt; ++qi) {
                        if (*ob_cnt_p == *ob_cap_p) {
                            uint32_t nc = *ob_cap_p ? *ob_cap_p * 2 : 32;
                            Obligation *no = realloc(*obs_p, sizeof(*no) * nc);
                            if (no) { *obs_p = no; *ob_cap_p = nc; }
                        }
                        const char *gpc = (!strcmp(qobs[qi].guard_smt, "true"))
                                              ? pc_sym : fmt_arena(arena, "(and %s %s)", pc_sym, qobs[qi].guard_smt);
                        if (*ob_cnt_p < *ob_cap_p)
                            (*obs_p)[(*ob_cnt_p)++] = (Obligation){
                                .pc = gpc, .cond = qobs[qi].cond_smt, .line = bln, .col = col,
                                .kind = "loop_invariant", .expr = blp->inv_expr,
                                .desc = fmt_arena(arena, "loop @invariant(%s) may not be preserved on back-edge", blp->inv_expr),
                                .hint = "strengthen @invariant(...) or fix loop body mutations",
                                .decl_len = _dlen
                            };
                    }
                }
                free(qobs); free(sks);
            } else {
                if (qa_cnt > 0) {
                    StrVec all_t = {0};
                    for (uint32_t ti = 0; ti < idx_cnt; ++ti) strvec_push_unique(&all_t, idx_terms[ti]);
                    collect_dx_index_terms(arena, blp->inv_node, bsv.subs, bsv.count, &all_t);
                    emit_quant_assums_at(arena, df, qas, qa_cnt, all_t.items, all_t.count, 1, err_buf, err_cap);
                    strvec_free(&all_t);
                }
                DxDefinedOb *ldefs = NULL; uint32_t ldcnt = 0;
                dx_collect_definedness(arena, blp->inv_node, "v_", bsv.subs, bsv.count, "true", &ldefs, &ldcnt);
                for (uint32_t di = 0; di < ldcnt; ++di) {
                    if (*ob_cnt_p == *ob_cap_p) {
                        uint32_t nc = *ob_cap_p ? *ob_cap_p * 2 : 32;
                        Obligation *no = realloc(*obs_p, sizeof(*no) * nc);
                        if (no) { *obs_p = no; *ob_cap_p = nc; }
                    }
                    const char *gpc = (!strcmp(ldefs[di].guard_smt, "true"))
                                          ? pc_sym : fmt_arena(arena, "(and %s %s)", pc_sym, ldefs[di].guard_smt);
                    if (*ob_cnt_p < *ob_cap_p)
                        (*obs_p)[(*ob_cnt_p)++] = (Obligation){
                            .pc = gpc, .cond = ldefs[di].smt_pred, .line = bln, .col = col,
                            .kind = ldefs[di].kind, .expr = blp->inv_expr,
                            .desc = fmt_arena(arena, "%s (loop @invariant(%s))", ldefs[di].desc, blp->inv_expr),
                            .hint = "guard division/modulo/shift/index inside loop @invariant(...)"
                        };
                }
                char *inv_b = dx_to_smt_str(arena, blp->inv_node, bsv.subs, bsv.count);
                BE_PUSH_OB(inv_b, "loop_invariant", blp->inv_expr,
                           fmt_arena(arena, "loop @invariant(%s) may not be preserved on back-edge", blp->inv_expr),
                           "strengthen @invariant(...) or fix loop body mutations");
            }
        } else {
            BE_PUSH_OB("false", "loop_invariant", blp->inv_expr,
                       fmt_arena(arena, "loop @invariant(%s) references unmodeled state on back-edge", blp->inv_expr),
                       "keep all invariant variables modeled inside the loop body");
        }
        substvec_free(&bsv);

        /* Check struct @inv on loop-modified locals before returning to loop header. */
        for (uint32_t li = 0; li < lc; ++li) {
            if (blp->mod_locals[li] && mir_type_has_inv(mod, fn->locals[li].type)) {
                (void)emit_local_inv(arena, mod, fn, df, obs_p, ob_cnt_p, ob_cap_p, pc_sym,
                                     li, fn->locals[li].type, 0, 0, tfields, tf_count, fstate,
                                     0, bln, col, "loop back-edge");
            }
        }

        if (blp->dec_tuple.count > 0) {
            int ok_dec = (blp->entry_dec_smt != NULL);
            const char **back_smts = arena_alloc(arena, sizeof(const char *) * blp->dec_tuple.count);
            for (uint32_t di = 0; di < blp->dec_tuple.count && ok_dec; ++di) {
                SubstVec dsv = {0};
                if (!blp->entry_dec_smt[di] ||
                    !build_loop_substs(arena, lc, blp, state, tfields, tf_count, fstate,
                                       sarrs, sa_count, astate, blp->dec_tuple.nodes[di], &dsv)) {
                    ok_dec = 0;
                } else {
                    back_smts[di] = dx_to_smt_measure66_str(arena, blp->dec_tuple.nodes[di],
                                                            dsv.subs, dsv.count);
                }
                substvec_free(&dsv);
            }
            if (!ok_dec) {
                BE_PUSH_OB("false", "termination", blp->dec_expr,
                           fmt_arena(arena, "loop @decreases(%s) could not be evaluated (fail-closed)", blp->dec_expr),
                           "ensure all variables in @decreases(...) are modeled integers");
            } else {
                for (uint32_t di = 0; di < blp->dec_tuple.count; ++di) {
                    BE_PUSH_OB(fmt_arena(arena, "(bvsge %s (_ bv0 66))", blp->entry_dec_smt[di]),
                               "termination", blp->dec_expr,
                               fmt_arena(arena, "loop @decreases(%s) may be negative", blp->dec_expr),
                               "ensure the termination measure is >= 0 on every iteration");
                    BE_PUSH_OB(fmt_arena(arena, "(bvsge %s (_ bv0 66))", back_smts[di]),
                               "termination", blp->dec_expr,
                               fmt_arena(arena, "loop @decreases(%s) becomes negative after iteration", blp->dec_expr),
                               "ensure the termination measure stays >= 0 after each iteration");
                }
                const char *lex_lt = build_lex_lt_smt(arena, back_smts, blp->entry_dec_smt, blp->dec_tuple.count);
                BE_PUSH_OB(lex_lt, "termination", blp->dec_expr,
                           fmt_arena(arena, "loop @decreases(%s) does not strictly decrease", blp->dec_expr),
                           "ensure each loop iteration strictly decreases the @decreases(...) measure lexicographically");
            }
            (void)err_buf; (void)err_cap;
            return;
        }
    }
    if ((blp->kind == LOOP_CANONICAL || (blp->kind == LOOP_ANNOTATED && blp->is_canon_total_ok)) &&
        check_total && blp->canon_iv_entry_sym &&
        blp->iv_local < lc && state[blp->iv_local].valid) {
        DxSort ivs = state[blp->iv_local].sort;
        if (ivs.kind == DX_SORT_BV && ivs.width > 0 && ivs.width < 66) {
            const char *ext = ivs.is_signed ? "sign_extend" : "zero_extend";
            uint32_t d = 66u - ivs.width;
            BE_PUSH_OB(fmt_arena(arena, "(%s ((_ %s %u) %s) ((_ %s %u) %s))",
                                 blp->step_const < 0 ? "bvslt" : "bvsgt",
                                 ext, d, state[blp->iv_local].sym, ext, d, blp->canon_iv_entry_sym),
                       "termination", "iv increases without wraparound",
                       "counted loop induction variable may wrap around under @total",
                       "bound the loop range so the step cannot overflow");
        }
    }
    #undef BE_PUSH_OB
}

void emit_ob_decls_slice(FILE *f, const char *decls_and_defs,
                                size_t full_len, size_t decl_len, int tighten_bv) {
    size_t use_len = (decl_len > 0 && decl_len <= full_len) ? decl_len : full_len;
    if (tighten_bv && use_len >= 20 && !strncmp(decls_and_defs, "(set-logic QF_UFBV)\n", 20)) {
        char *tmp = malloc(use_len + 1u);
        if (tmp) {
            memcpy(tmp, decls_and_defs, use_len);
            tmp[use_len] = '\0';
            if (!strstr(tmp + 20, "(declare-fun ") &&
                !strstr(tmp + 20, "FloatingPoint") &&
                !strstr(tmp + 20, "Array") &&
                !strstr(tmp + 20, " Int") &&
                !strstr(tmp + 20, "bv2nat") &&
                !strstr(tmp + 20, "ubv_to_int") &&
                !strstr(tmp + 20, "sbv_to_int") &&
                !strstr(tmp + 20, "int2bv") &&
                !strstr(tmp + 20, "fp.")) {
                fputs("(set-logic QF_BV)\n", f);
                fwrite(tmp + 20, 1, use_len - 20, f);
                free(tmp);
                return;
            }
            free(tmp);
        }
    }
    fwrite(decls_and_defs, 1, use_len, f);
}

