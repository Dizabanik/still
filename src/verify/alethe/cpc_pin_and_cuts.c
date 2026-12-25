#include "alethe_internal.h"

int wky_cpc_verify_sig_pin(const char *cpc_sig_path,
                           char root_hex_out[65],
                           char tree_hex_out[65],
                           char *err_buf, size_t err_cap) {
    if (!cpc_sig_path || !*cpc_sig_path) {
        snprintf(err_buf, err_cap, "CPC signature pin FAILED: empty Cpc.eo path");
        return 0;
    }
    char root_real[PATH_MAX];
    if (!realpath(cpc_sig_path, root_real)) {
        snprintf(err_buf, err_cap, "CPC signature pin FAILED: cannot resolve '%s'", cpc_sig_path);
        return 0;
    }
    CpcWalkState st;
    memset(&st, 0, sizeof(st));
    snprintf(st.root_dir, sizeof(st.root_dir), "%s", root_real);
    char *sl = strrchr(st.root_dir, '/');
    if (!sl) {
        snprintf(err_buf, err_cap, "CPC signature pin FAILED: malformed path '%s'", root_real);
        return 0;
    }
    *sl = '\0';
    st.root_dir_len = strlen(st.root_dir);

    int ok = cpc_walk_file(&st, root_real, err_buf, err_cap);
    if (!ok) {
        for (size_t i = 0; i < st.count; ++i) {
            free(st.items[i].real_path);
            free(st.items[i].rel_path);
        }
        return 0;
    }

    char root_hex[65];
    memcpy(root_hex, st.items[0].sha256, 65);
    qsort(st.items, st.count, sizeof(st.items[0]), cpc_entry_cmp);

    char *manifest = NULL;
    size_t msz = 0;
    FILE *mf = open_memstream(&manifest, &msz);
    if (!mf) {
        for (size_t i = 0; i < st.count; ++i) {
            free(st.items[i].real_path);
            free(st.items[i].rel_path);
        }
        snprintf(err_buf, err_cap, "CPC signature pin FAILED: open_memstream error");
        return 0;
    }
    for (size_t i = 0; i < st.count; ++i) {
        fprintf(mf, "%s:%s\n", st.items[i].rel_path, st.items[i].sha256);
        free(st.items[i].real_path);
        free(st.items[i].rel_path);
    }
    fclose(mf);

    char tree_hex[65];
    still_sha256_hex((const unsigned char *)manifest, msz, tree_hex);
    free(manifest);

    if (root_hex_out) memcpy(root_hex_out, root_hex, 65);
    if (tree_hex_out) memcpy(tree_hex_out, tree_hex, 65);

    if (strcmp(root_hex, WKY_CPC_SIG_SHA256) != 0) {
        snprintf(err_buf, err_cap,
                 "CPC signature Cpc.eo digest TAMPERED (expected %.16s..., got %.16s...)",
                 WKY_CPC_SIG_SHA256, root_hex);
        return 0;
    }
    if (strcmp(tree_hex, WKY_CPC_TREE_SHA256) != 0) {
        snprintf(err_buf, err_cap,
                 "CPC signature transitive include tree TAMPERED (expected %.16s..., got %.16s...)",
                 WKY_CPC_TREE_SHA256, tree_hex);
        return 0;
    }
    if (!check_lockfile_cpc_pin(root_hex, tree_hex, err_buf, err_cap))
        return 0;
    return 1;
}

WkyAletheStatus wky_ethos_verify_cpc_tlimit(const char *smt_problem_path,
                                                    const char *proof_path,
                                                    const char *cpc_sig_path,
                                                    int require_ethos,
                                                    unsigned tlimit_ms,
                                                    WkyAletheReport *report_out,
                                                    char *err_buf, size_t err_cap) {
    WkyAletheReport rep;
    memset(&rep, 0, sizeof(rep));
    if (!smt_problem_path || !proof_path) {
        snprintf(err_buf, err_cap, "CPC verification requires both SMT reference and proof paths");
        return WKY_ALETHE_MALFORMED;
    }
    if (!tool_on_path("ethos")) {
        if (report_out) *report_out = rep;
        if (require_ethos) {
            snprintf(err_buf, err_cap,
                     "ethos binary not found on PATH (required for certified CPC proof checking; fail-closed)");
            return WKY_ALETHE_TOOL_MISSING;
        }
        return WKY_ALETHE_OK;
    }
    char sig_buf[1280];
    if (!wky_cpc_find_sig_path(cpc_sig_path, sig_buf, sizeof(sig_buf))) {
        if (report_out) *report_out = rep;
        snprintf(err_buf, err_cap,
                 "CPC signature Cpc.eo not found (set WKY_ETHOS_CPC_SIG or init submodule third_party/cvc5)");
        return WKY_ALETHE_TOOL_MISSING;
    }
    /* Verify cryptographic pin of Cpc.eo + all transitively included .eo files BEFORE invoking ethos. */
    if (!wky_cpc_verify_sig_pin(sig_buf, NULL, NULL, err_buf, err_cap)) {
        if (report_out) *report_out = rep;
        return WKY_ALETHE_CARCARA_REJECTED;
    }
    char inc_arg[1344], ref_arg[1344];
    snprintf(inc_arg, sizeof(inc_arg), "--include=%s", sig_buf);
    snprintf(ref_arg, sizeof(ref_arg), "--reference=%s", smt_problem_path);
    char *argv[] = {
        "ethos", inc_arg, ref_arg, "--require-proof-of-false",
        (char *)proof_path, NULL
    };
    char *cout = NULL;
    int rc = -1;
    int timed_out = 0;
    unsigned ethos_tlimit_ms = tlimit_ms ? tlimit_ms : 15000u;
    if (!tlimit_ms) {
        const char *tl_env = getenv("WKY_CVC5_TLIMIT_MS");
        if (tl_env && *tl_env) {
            unsigned long v = strtoul(tl_env, NULL, 10);
            if (v >= 10 && v <= 120000) ethos_tlimit_ms = (unsigned)v;
        }
    }
    rep.carcara_invoked = 1;
    if (!run_cmd_capture_dyn_timeout(argv, ethos_tlimit_ms, &cout, &rc, &timed_out) || !cout) {
        if (report_out) *report_out = rep;
        snprintf(err_buf, err_cap, "failed invoking ethos");
        return WKY_ALETHE_CARCARA_REJECTED;
    }
    if (timed_out) {
        if (report_out) *report_out = rep;
        snprintf(err_buf, err_cap,
                 "ethos CPC checker timed out (%u ms) under --strict-cert (fail-closed; simplify wide BV ops or route via @proof_shard(lean))",
                 ethos_tlimit_ms);
        free(cout);
        return WKY_ALETHE_CARCARA_REJECTED;
    }
    const char *st = cout;
    while (*st && isspace((unsigned char)*st)) st++;
    int is_correct = 0;
    if (rc == 0 && !strncmp(st, "correct", 7)) {
        const char *rest = st + 7;
        while (*rest && isspace((unsigned char)*rest)) rest++;
        is_correct = (*rest == '\0');
    }
    int is_incomplete = (strstr(cout, "incomplete") != NULL);
    if (!is_correct || is_incomplete) {
        if (is_incomplete) rep.trust_count = 1;
        if (report_out) *report_out = rep;
        snprintf(err_buf, err_cap,
                 "ethos CPC check REJECTED proof (rc=%d, must be exact 'correct'): %.240s",
                 rc, cout);
        free(cout);
        return is_incomplete ? WKY_ALETHE_TRUST_FORBIDDEN : WKY_ALETHE_CARCARA_REJECTED;
    }
    free(cout);
    rep.carcara_passed = 1;
    if (report_out) *report_out = rep;
    return WKY_ALETHE_OK;
}

WkyAletheStatus wky_ethos_verify_cpc(const char *smt_problem_path,
                                     const char *proof_path,
                                     const char *cpc_sig_path,
                                     int require_ethos,
                                     WkyAletheReport *report_out,
                                     char *err_buf, size_t err_cap) {
    return wky_ethos_verify_cpc_tlimit(smt_problem_path, proof_path, cpc_sig_path,
                                       require_ethos, 0u, report_out, err_buf, err_cap);
}




static void smt_cmd_vec_push(SmtCmdVec *v, SmtCmd c) {
    if (v->count == v->cap) {
        uint32_t nc = v->cap ? v->cap * 2u : 32u;
        SmtCmd *ni = realloc(v->items, sizeof(*ni) * nc);
        if (!ni) return;
        v->items = ni;
        v->cap = nc;
    }
    v->items[v->count++] = c;
}

uint64_t monotonic_ms_now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000ULL + (uint64_t)ts.tv_nsec / 1000000ULL;
}

int parse_smt_top_commands(const char *src, SmtCmdVec *out) {
    memset(out, 0, sizeof(*out));
    const char *p = src;
    while (*p) {
        skip_ws_cmt(&p);
        if (!*p) break;
        if (*p != '(') { free(out->items); memset(out, 0, sizeof(*out)); return 0; }
        const char *cs = p;
        if (!skip_sexpr(&p)) { free(out->items); memset(out, 0, sizeof(*out)); return 0; }
        const char *ce = p;
        SmtCmd cmd;
        memset(&cmd, 0, sizeof(cmd));
        cmd.start = cs;
        cmd.len = (size_t)(ce - cs);
        cmd.kind = SCMD_OTHER;

        const char *q = cs + 1;
        char kw[64];
        if (read_atom(NULL, &q, kw, sizeof(kw))) {
            if (!strcmp(kw, "set-logic")) {
                cmd.kind = SCMD_SET_LOGIC;
                read_atom(NULL, &q, cmd.name, sizeof(cmd.name));
            } else if (!strcmp(kw, "check-sat")) {
                cmd.kind = SCMD_CHECK_SAT;
            } else if (!strcmp(kw, "assert")) {
                skip_ws_cmt(&q);
                const char *bs = q;
                if (skip_sexpr(&q)) {
                    cmd.kind = SCMD_ASSERT;
                    cmd.body_start = bs;
                    cmd.body_len = (size_t)(q - bs);
                }
            } else if (!strcmp(kw, "declare-const")) {
                if (read_atom(NULL, &q, cmd.name, sizeof(cmd.name))) {
                    skip_ws_cmt(&q);
                    const char *ss = q;
                    if (skip_sexpr(&q)) {
                        cmd.kind = SCMD_DECL_CONST;
                        cmd.sort_start = ss;
                        cmd.sort_len = (size_t)(q - ss);
                    }
                }
            } else if (!strcmp(kw, "declare-fun")) {
                if (read_atom(NULL, &q, cmd.name, sizeof(cmd.name))) {
                    skip_ws_cmt(&q);
                    if (q[0] == '(') {
                        const char *as = q;
                        if (skip_sexpr(&q)) {
                            size_t al = (size_t)(q - as);
                            skip_ws_cmt(&q);
                            const char *ss = q;
                            if (skip_sexpr(&q)) {
                                cmd.kind = SCMD_DECL_FUN;
                                cmd.args_start = as;
                                cmd.args_len = al;
                                cmd.sort_start = ss;
                                cmd.sort_len = (size_t)(q - ss);
                            }
                        }
                    }
                }
            } else if (!strcmp(kw, "define-fun")) {
                if (read_atom(NULL, &q, cmd.name, sizeof(cmd.name))) {
                    skip_ws_cmt(&q);
                    if (q[0] == '(') {
                        const char *as = q;
                        if (skip_sexpr(&q)) {
                            const char *aq = as + 1;
                            skip_ws_cmt(&aq);
                            if (*aq == ')') {
                                skip_ws_cmt(&q);
                                const char *ss = q;
                                if (skip_sexpr(&q)) {
                                    const char *se = q;
                                    skip_ws_cmt(&q);
                                    const char *bs = q;
                                    if (skip_sexpr(&q)) {
                                        cmd.kind = SCMD_DEF_FUN0;
                                        cmd.sort_start = ss;
                                        cmd.sort_len = (size_t)(se - ss);
                                        cmd.body_start = bs;
                                        cmd.body_len = (size_t)(q - bs);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        smt_cmd_vec_push(out, cmd);
    }
    return 1;
}

static void mark_sym_refs(const char *s, size_t len, SmtCmdVec *cmds) {
    size_t i = 0;
    while (i < len) {
        char c = s[i];
        if (c == ';') { while (i < len && s[i] != '\n') i++; continue; }
        if (c == '"') {
            i++;
            while (i < len && s[i] != '"') {
                if (s[i] == '\\' && i + 1 < len) i++;
                i++;
            }
            if (i < len) i++;
            continue;
        }
        if (c == '|') {
            size_t st = ++i;
            while (i < len && s[i] != '|') i++;
            size_t sl = i - st;
            for (uint32_t k = 0; k < cmds->count; ++k) {
                if (!cmds->items[k].keep &&
                    (cmds->items[k].kind == SCMD_DECL_CONST ||
                     cmds->items[k].kind == SCMD_DECL_FUN ||
                     cmds->items[k].kind == SCMD_DEF_FUN0) &&
                    strlen(cmds->items[k].name) == sl && !memcmp(cmds->items[k].name, s + st, sl))
                    cmds->items[k].keep = 1;
            }
            if (i < len) i++;
            continue;
        }
        if (isspace((unsigned char)c) || c == '(' || c == ')') { i++; continue; }
        size_t st = i;
        while (i < len && !isspace((unsigned char)s[i]) && s[i] != '(' && s[i] != ')' && s[i] != ';') i++;
        size_t sl = i - st;
        if (sl == 0 || sl >= 128) continue;
        for (uint32_t k = 0; k < cmds->count; ++k) {
            if (!cmds->items[k].keep &&
                (cmds->items[k].kind == SCMD_DECL_CONST ||
                 cmds->items[k].kind == SCMD_DECL_FUN ||
                 cmds->items[k].kind == SCMD_DEF_FUN0) &&
                strlen(cmds->items[k].name) == sl && !memcmp(cmds->items[k].name, s + st, sl))
                cmds->items[k].keep = 1;
        }
    }
}

char *smt_prune_dead_defs(const char *src) {
    SmtCmdVec cmds;
    if (!parse_smt_top_commands(src, &cmds) || cmds.count == 0) {
        free(cmds.items);
        return NULL;
    }
    int has_other = 0;
    for (uint32_t i = 0; i < cmds.count; ++i) {
        SmtCmdKind k = cmds.items[i].kind;
        if (k == SCMD_SET_LOGIC || k == SCMD_ASSERT || k == SCMD_CHECK_SAT) {
            cmds.items[i].keep = 1;
        } else if (k == SCMD_OTHER) {
            cmds.items[i].keep = 1;
            has_other = 1;
        }
    }
    if (has_other) {
        /* Conservatively mark all symbols referenced inside opaque commands. */
        for (uint32_t i = 0; i < cmds.count; ++i)
            if (cmds.items[i].kind == SCMD_OTHER)
                mark_sym_refs(cmds.items[i].start, cmds.items[i].len, &cmds);
    }
    for (uint32_t i = 0; i < cmds.count; ++i) {
        if (cmds.items[i].kind == SCMD_ASSERT)
            mark_sym_refs(cmds.items[i].body_start, cmds.items[i].body_len, &cmds);
    }
    /* Fixed-point reverse closure over referenced 0-ary define-funs. */
    int changed = 1;
    while (changed) {
        changed = 0;
        for (int i = (int)cmds.count - 1; i >= 0; --i) {
            if (cmds.items[i].keep && cmds.items[i].kind == SCMD_DEF_FUN0) {
                uint32_t before = 0;
                for (uint32_t j = 0; j < cmds.count; ++j) if (cmds.items[j].keep) before++;
                mark_sym_refs(cmds.items[i].body_start, cmds.items[i].body_len, &cmds);
                uint32_t after = 0;
                for (uint32_t j = 0; j < cmds.count; ++j) if (cmds.items[j].keep) after++;
                if (after != before) changed = 1;
            }
        }
    }
    int dropped = 0;
    for (uint32_t i = 0; i < cmds.count; ++i)
        if (!cmds.items[i].keep) { dropped = 1; break; }
    if (!dropped) {
        free(cmds.items);
        return NULL;
    }
    char *out = NULL;
    size_t osz = 0;
    FILE *f = open_memstream(&out, &osz);
    if (!f) { free(cmds.items); return NULL; }
    for (uint32_t i = 0; i < cmds.count; ++i) {
        if (!cmds.items[i].keep) continue;
        fwrite(cmds.items[i].start, 1, cmds.items[i].len, f);
        fputc('\n', f);
    }
    fclose(f);
    free(cmds.items);
    return out;
}

static char *smt_build_subset_query_n(const SmtCmdVec *cmds, const char *logic,
                                      const char *const *prems, const size_t *plens, uint32_t nprems,
                                      const char *goal, size_t gl) {
    SmtCmdVec copy;
    copy.count = cmds->count;
    copy.cap = cmds->count;
    copy.items = malloc(sizeof(SmtCmd) * (cmds->count ? cmds->count : 1u));
    if (!copy.items) return NULL;
    memcpy(copy.items, cmds->items, sizeof(SmtCmd) * cmds->count);
    for (uint32_t i = 0; i < copy.count; ++i) copy.items[i].keep = 0;
    for (uint32_t i = 0; i < nprems; ++i) {
        if (prems[i] && plens[i]) mark_sym_refs(prems[i], plens[i], &copy);
    }
    mark_sym_refs(goal, gl, &copy);
    int changed = 1;
    while (changed) {
        changed = 0;
        for (int i = (int)copy.count - 1; i >= 0; --i) {
            if (copy.items[i].keep && copy.items[i].kind == SCMD_DEF_FUN0) {
                uint32_t before = 0;
                for (uint32_t j = 0; j < copy.count; ++j) if (copy.items[j].keep) before++;
                mark_sym_refs(copy.items[i].body_start, copy.items[i].body_len, &copy);
                uint32_t after = 0;
                for (uint32_t j = 0; j < copy.count; ++j) if (copy.items[j].keep) after++;
                if (after != before) changed = 1;
            }
        }
    }
    char *out = NULL;
    size_t osz = 0;
    FILE *f = open_memstream(&out, &osz);
    if (!f) { free(copy.items); return NULL; }
    fprintf(f, "(set-logic %s)\n", logic);
    for (uint32_t i = 0; i < copy.count; ++i) {
        if (!copy.items[i].keep) continue;
        if (copy.items[i].kind != SCMD_DECL_CONST &&
            copy.items[i].kind != SCMD_DECL_FUN &&
            copy.items[i].kind != SCMD_DEF_FUN0) continue;
        fwrite(copy.items[i].start, 1, copy.items[i].len, f);
        fputc('\n', f);
    }
    if (nprems == 0) {
        fputs("(assert (not ", f);
        fwrite(goal, 1, gl, f);
        fputs("))\n(check-sat)\n", f);
    } else {
        fputs("(assert (and", f);
        for (uint32_t i = 0; i < nprems; ++i) {
            if (prems[i] && plens[i]) {
                fputc(' ', f);
                fwrite(prems[i], 1, plens[i], f);
            }
        }
        fputs(" (not ", f);
        fwrite(goal, 1, gl, f);
        fputs(")))\n(check-sat)\n", f);
    }
    fclose(f);
    free(copy.items);
    return out;
}

static char *smt_build_subset_query(const SmtCmdVec *cmds, const char *logic,
                                    const char *a1, size_t l1,
                                    const char *a2, size_t l2,
                                    const char *goal, size_t gl) {
    const char *ps[2] = { a1, a2 };
    size_t ls[2] = { l1, l2 };
    return smt_build_subset_query_n(cmds, logic, ps, ls, 2u, goal, gl);
}

int parse_sexpr_head_args(const char *s, size_t len,
                                 char *head_out, size_t hcap,
                                 const char **a0, size_t *l0,
                                 const char **a1, size_t *l1,
                                 int *nargs_out) {
    while (len && isspace((unsigned char)*s)) { s++; len--; }
    while (len && isspace((unsigned char)s[len - 1])) len--;
    if (len < 2 || s[0] != '(' || s[len - 1] != ')') return 0;
    const char *p = s + 1;
    const char *end = s + len - 1;
    char *tmp = malloc(len + 1);
    if (!tmp) return 0;
    memcpy(tmp, p, (size_t)(end - p));
    tmp[end - p] = '\0';
    const char *q = tmp;
    if (!read_atom(NULL, &q, head_out, hcap)) { free(tmp); return 0; }
    int n = 0;
    const char *sa0 = NULL, *sa1 = NULL;
    size_t sl0 = 0, sl1 = 0;
    for (;;) {
        skip_ws_cmt(&q);
        if (!*q) break;
        const char *st = q;
        if (!skip_sexpr(&q)) { free(tmp); return 0; }
        if (n == 0) { sa0 = s + 1 + (st - tmp); sl0 = (size_t)(q - st); }
        else if (n == 1) { sa1 = s + 1 + (st - tmp); sl1 = (size_t)(q - st); }
        n++;
    }
    free(tmp);
    if (a0) *a0 = sa0;
    if (l0) *l0 = sl0;
    if (a1) *a1 = sa1;
    if (l1) *l1 = sl1;
    if (nargs_out) *nargs_out = n;
    return 1;
}




static void collect_pos_facts(const SmtCmdVec *cmds, const char *s, size_t len,
                              int depth, FactSet *fs) {
    if (depth > 24 || fs->ocnt >= 256 || fs->ecnt >= 256) return;
    while (len && isspace((unsigned char)*s)) { s++; len--; }
    while (len && isspace((unsigned char)s[len - 1])) len--;
    if (len == 0) return;
    if (s[0] != '(') {
        /* Expand 0-ary define-fun alias. */
        if (len < 128) {
            for (uint32_t i = 0; i < cmds->count; ++i) {
                if (cmds->items[i].kind == SCMD_DEF_FUN0 &&
                    strlen(cmds->items[i].name) == len &&
                    !memcmp(cmds->items[i].name, s, len)) {
                    collect_pos_facts(cmds, cmds->items[i].body_start, cmds->items[i].body_len,
                                      depth + 1, fs);
                    break;
                }
            }
        }
        return;
    }
    char head[64];
    const char *a0 = NULL, *a1 = NULL;
    size_t l0 = 0, l1 = 0;
    int na = 0;
    if (!parse_sexpr_head_args(s, len, head, sizeof(head), &a0, &l0, &a1, &l1, &na)) return;
    if (!strcmp(head, "and")) {
        char *tmp = malloc(len + 1);
        if (!tmp) return;
        memcpy(tmp, s + 1, len - 2);
        tmp[len - 2] = '\0';
        const char *q = tmp;
        char dummy[64];
        if (read_atom(NULL, &q, dummy, sizeof(dummy))) {
            for (;;) {
                skip_ws_cmt(&q);
                if (!*q) break;
                const char *st = q;
                if (!skip_sexpr(&q)) break;
                collect_pos_facts(cmds, s + 1 + (st - tmp), (size_t)(q - st), depth + 1, fs);
            }
        }
        free(tmp);
        return;
    }
    int dom = 0, swap = 0;
    if (na == 2) {
        if (!strcmp(head, "=")) {
            if (l0 > 0 && l0 < 96 && l1 > 0 && l1 < 96) {
                if (fs->ecnt == fs->ecap) {
                    uint32_t nc = fs->ecap ? fs->ecap * 2u : 32u;
                    EqFact *ne = realloc(fs->eqs, sizeof(*ne) * nc);
                    if (!ne) return;
                    fs->eqs = ne; fs->ecap = nc;
                }
                EqFact ef;
                memcpy(ef.lhs, a0, l0); ef.lhs[l0] = '\0';
                memcpy(ef.rhs, a1, l1); ef.rhs[l1] = '\0';
                fs->eqs[fs->ecnt++] = ef;
            }
            return;
        }
        if (!strcmp(head, "bvule")) { dom = 1; swap = 0; }
        else if (!strcmp(head, "bvuge")) { dom = 1; swap = 1; }
        else if (!strcmp(head, "bvsle")) { dom = 2; swap = 0; }
        else if (!strcmp(head, "bvsge")) { dom = 2; swap = 1; }
        else if (!strcmp(head, "<=")) { dom = 3; swap = 0; }
        else if (!strcmp(head, ">=")) { dom = 3; swap = 1; }
    } else if (na == 1 && !strcmp(head, "not")) {
        const char *cur = a0;
        size_t clen = l0;
        int ex_d = 0;
        while (ex_d < 8 && clen > 0 && clen < 128) {
            while (clen && isspace((unsigned char)*cur)) { cur++; clen--; }
            while (clen && isspace((unsigned char)cur[clen - 1])) clen--;
            if (clen == 0 || cur[0] != '(') {
                int found = 0;
                for (uint32_t i = 0; i < cmds->count; ++i) {
                    if (cmds->items[i].kind == SCMD_DEF_FUN0 &&
                        strlen(cmds->items[i].name) == clen &&
                        !memcmp(cmds->items[i].name, cur, clen)) {
                        cur = cmds->items[i].body_start;
                        clen = cmds->items[i].body_len;
                        found = 1;
                        break;
                    }
                }
                if (!found) break;
                ex_d++;
                continue;
            }
            break;
        }
        char ih[64];
        const char *ia0 = NULL, *ia1 = NULL;
        size_t il0 = 0, il1 = 0;
        int ina = 0;
        if (parse_sexpr_head_args(cur, clen, ih, sizeof(ih), &ia0, &il0, &ia1, &il1, &ina) && ina == 2) {
            if (!strcmp(ih, "bvult")) { dom = 1; swap = 1; }
            else if (!strcmp(ih, "bvugt")) { dom = 1; swap = 0; }
            else if (!strcmp(ih, "bvslt")) { dom = 2; swap = 1; }
            else if (!strcmp(ih, "bvsgt")) { dom = 2; swap = 0; }
            else if (!strcmp(ih, "<")) { dom = 3; swap = 1; }
            else if (!strcmp(ih, ">")) { dom = 3; swap = 0; }
            a0 = ia0; l0 = il0; a1 = ia1; l1 = il1;
        }
    }
    if (dom && l0 > 0 && l0 < 64 && l1 > 0 && l1 < 64) {
        if (fs->ocnt == fs->ocap) {
            uint32_t nc = fs->ocap ? fs->ocap * 2u : 32u;
            OrderFact *no = realloc(fs->orders, sizeof(*no) * nc);
            if (!no) return;
            fs->orders = no; fs->ocap = nc;
        }
        OrderFact of;
        of.dom = dom;
        const char *ls = swap ? a1 : a0; size_t ll = swap ? l1 : l0;
        const char *rs = swap ? a0 : a1; size_t rl = swap ? l0 : l1;
        memcpy(of.lhs, ls, ll); of.lhs[ll] = '\0';
        memcpy(of.rhs, rs, rl); of.rhs[rl] = '\0';
        of.expr = s;
        of.len = len;
        fs->orders[fs->ocnt++] = of;
    }
}

static int has_eq_fact(const FactSet *fs, const char *a, const char *b) {
    for (uint32_t i = 0; i < fs->ecnt; ++i) {
        if ((!strcmp(fs->eqs[i].lhs, a) && !strcmp(fs->eqs[i].rhs, b)) ||
            (!strcmp(fs->eqs[i].lhs, b) && !strcmp(fs->eqs[i].rhs, a)))
            return 1;
    }
    return 0;
}

int smt_contains_tok(const char *s, const char *tok) {
    size_t tl = strlen(tok);
    const char *p = s;
    while ((p = strstr(p, tok)) != NULL) {
        char prev = (p == s) ? ' ' : p[-1];
        char next = p[tl];
        int p_sep = isspace((unsigned char)prev) || prev == '(' || prev == ')';
        int n_sep = (next == '\0') || isspace((unsigned char)next) || next == '(' || next == ')';
        if (p_sep && n_sep) return 1;
        p += tl;
    }
    return 0;
}

int smt_has_expensive_op(const char *s) {
    return smt_contains_tok(s, "bvmul") || smt_contains_tok(s, "bvudiv") ||
           smt_contains_tok(s, "bvurem") || smt_contains_tok(s, "bvsdiv") ||
           smt_contains_tok(s, "bvsrem") || smt_contains_tok(s, "*");
}


char *smt_add_certified_antisym_cuts(const char *src,
                                            const char *cpc_sig_path,
                                            int require_external,
                                            uint64_t deadline_ms) {
    SmtCmdVec cmds;
    if (!parse_smt_top_commands(src, &cmds) || cmds.count == 0) {
        free(cmds.items);
        return NULL;
    }
    const char *logic = "QF_BV";
    FactSet fs;
    memset(&fs, 0, sizeof(fs));
    for (uint32_t i = 0; i < cmds.count; ++i) {
        if (cmds.items[i].kind == SCMD_SET_LOGIC && cmds.items[i].name[0])
            logic = cmds.items[i].name;
        else if (cmds.items[i].kind == SCMD_ASSERT)
            collect_pos_facts(&cmds, cmds.items[i].body_start, cmds.items[i].body_len, 0, &fs);
    }
    char cuts[8][224];
    uint32_t cut_cnt = 0;
    for (uint32_t i = 0; i < fs.ocnt && cut_cnt < 8u; ++i) {
        if (!strcmp(fs.orders[i].lhs, fs.orders[i].rhs)) continue;
        if (has_eq_fact(&fs, fs.orders[i].lhs, fs.orders[i].rhs)) continue;
        for (uint32_t j = i + 1; j < fs.ocnt; ++j) {
            if (fs.orders[j].dom != fs.orders[i].dom) continue;
            if (!strcmp(fs.orders[i].lhs, fs.orders[j].rhs) &&
                !strcmp(fs.orders[i].rhs, fs.orders[j].lhs)) {
                char goal[224];
                snprintf(goal, sizeof(goal), "(= %s %s)", fs.orders[i].lhs, fs.orders[i].rhs);
                int dup = 0;
                for (uint32_t k = 0; k < cut_cnt; ++k) if (!strcmp(cuts[k], goal)) { dup = 1; break; }
                if (dup) break;
                uint64_t now = monotonic_ms_now();
                if (now >= deadline_ms) break;
                unsigned rem = (unsigned)(deadline_ms - now);
                if (rem < 100u) break;
                if (rem > 2000u) rem = 2000u;
                char *qsub = smt_build_subset_query(&cmds, logic,
                                                    fs.orders[i].expr, fs.orders[i].len,
                                                    fs.orders[j].expr, fs.orders[j].len,
                                                    goal, strlen(goal));
                if (!qsub) break;
                char cerr[256] = "";
                WkyAletheReport rep;
                WkyAletheStatus st = wky_cvc5_cpc_prove_and_check_raw(qsub, cpc_sig_path,
                                                                      require_external, rem,
                                                                      &rep, cerr, sizeof(cerr));
                free(qsub);
                if (st == WKY_ALETHE_OK) {
                    snprintf(cuts[cut_cnt++], sizeof(cuts[0]), "%s", goal);
                }
                break;
            }
        }
    }
    free(fs.orders);
    free(fs.eqs);
    if (cut_cnt == 0) {
        free(cmds.items);
        return NULL;
    }
    char *out = NULL;
    size_t osz = 0;
    FILE *f = open_memstream(&out, &osz);
    if (!f) { free(cmds.items); return NULL; }
    int inserted = 0;
    for (uint32_t i = 0; i < cmds.count; ++i) {
        if (cmds.items[i].kind == SCMD_CHECK_SAT && !inserted) {
            for (uint32_t k = 0; k < cut_cnt; ++k)
                fprintf(f, "(assert %s)\n", cuts[k]);
            inserted = 1;
        }
        fwrite(cmds.items[i].start, 1, cmds.items[i].len, f);
        fputc('\n', f);
    }
    if (!inserted) {
        for (uint32_t k = 0; k < cut_cnt; ++k)
            fprintf(f, "(assert %s)\n", cuts[k]);
    }
    fclose(f);
    free(cmds.items);
    return out;
}




void fmt_u128(unsigned __int128 v, char buf[48]) {
    if (v == 0) { buf[0] = '0'; buf[1] = '\0'; return; }
    char tmp[48];
    int i = 0;
    while (v > 0) {
        tmp[i++] = (char)('0' + (int)(v % 10u));
        v /= 10u;
    }
    for (int j = 0; j < i; ++j) buf[j] = tmp[i - 1 - j];
    buf[i] = '\0';
}

unsigned __int128 pow2_u128(uint32_t w) {
    if (w >= 128u) return 0;
    return ((unsigned __int128)1) << w;
}

unsigned __int128 bv_max_u128(uint32_t w) {
    if (w >= 128u) return ~(unsigned __int128)0;
    return (((unsigned __int128)1) << w) - 1u;
}

void fmt_pow2(uint32_t w, char buf[48]) {
    if (w == 128u) {
        strcpy(buf, "340282366920938463463374607431768211456");
        return;
    }
    fmt_u128(pow2_u128(w), buf);
}

void b2i_add_sym_ex(B2ICtx *ctx, const char *name, B2ISort s,
                           const char *raw_body, size_t raw_body_len) {
    for (uint32_t i = 0; i < ctx->scnt; ++i) {
        if (!strcmp(ctx->syms[i].name, name)) { ctx->ok = 0; return; }
    }
    if (ctx->scnt == ctx->scap) {
        uint32_t nc = ctx->scap ? ctx->scap * 2u : 32u;
        B2ISym *ns = realloc(ctx->syms, sizeof(*ns) * nc);
        if (!ns) { ctx->ok = 0; return; }
        ctx->syms = ns; ctx->scap = nc;
    }
    snprintf(ctx->syms[ctx->scnt].name, sizeof(ctx->syms[0].name), "%s", name);
    ctx->syms[ctx->scnt].sort = s;
    ctx->syms[ctx->scnt].raw_body = raw_body;
    ctx->syms[ctx->scnt].raw_body_len = raw_body_len;
    ctx->scnt++;
}

void b2i_add_sym(B2ICtx *ctx, const char *name, B2ISort s) {
    b2i_add_sym_ex(ctx, name, s, NULL, 0);
}

const B2ISym *b2i_find_sym(const B2ICtx *ctx, const char *name) {
    for (uint32_t i = 0; i < ctx->scnt; ++i)
        if (!strcmp(ctx->syms[i].name, name)) return &ctx->syms[i];
    return NULL;
}

int parse_bv_const_u128(const char *s, size_t len, unsigned __int128 *val_out, uint32_t *width_out) {
    while (len && isspace((unsigned char)*s)) { s++; len--; }
    while (len && isspace((unsigned char)s[len - 1])) len--;
    if (len < 3) return 0;
    if (!strncmp(s, "#x", 2) && (len - 2) * 4u <= 127u) {
        unsigned __int128 v = 0;
        for (size_t i = 2; i < len; ++i) {
            char ch = s[i];
            unsigned d = (ch >= '0' && ch <= '9') ? (unsigned)(ch - '0') :
                         (ch >= 'a' && ch <= 'f') ? (unsigned)(ch - 'a' + 10) :
                         (ch >= 'A' && ch <= 'F') ? (unsigned)(ch - 'A' + 10) : 99u;
            if (d == 99u) return 0;
            v = (v << 4) | d;
        }
        *val_out = v;
        *width_out = (uint32_t)((len - 2) * 4u);
        return 1;
    }
    if (!strncmp(s, "#b", 2) && (len - 2) <= 127u) {
        unsigned __int128 v = 0;
        for (size_t i = 2; i < len; ++i) {
            if (s[i] != '0' && s[i] != '1') return 0;
            v = (v << 1) | (unsigned)(s[i] - '0');
        }
        *val_out = v;
        *width_out = (uint32_t)(len - 2);
        return 1;
    }
    if (s[0] != '(' || s[len - 1] != ')') return 0;
    char *buf = malloc(len + 1);
    if (!buf) return 0;
    memcpy(buf, s + 1, len - 2);
    buf[len - 2] = '\0';
    const char *q = buf;
    char head[16], op[64], n1[32];
    int ok = 0;
    if (read_atom(NULL, &q, head, sizeof(head)) && !strcmp(head, "_") &&
        read_atom(NULL, &q, op, sizeof(op)) && read_atom(NULL, &q, n1, sizeof(n1))) {
        skip_ws_cmt(&q);
        if (*q == '\0' && !strncmp(op, "bv", 2) && op[2] != '\0') {
            char *endp = NULL;
            unsigned long w = strtoul(n1, &endp, 10);
            if (endp && *endp == '\0' && w >= 1ul && w <= 256ul) {
                unsigned __int128 v = 0;
                unsigned __int128 max_u128 = ~(unsigned __int128)0;
                int digits_ok = 1;
                for (const char *d = op + 2; *d; ++d) {
                    if (!isdigit((unsigned char)*d)) { digits_ok = 0; break; }
                    unsigned dig = (unsigned)(*d - '0');
                    if (v > (max_u128 - dig) / 10u) { digits_ok = 0; break; }
                    v = v * 10u + dig;
                }
                if (digits_ok && (w >= 128ul || v < pow2_u128((uint32_t)w))) {
                    *val_out = v;
                    *width_out = (uint32_t)w;
                    ok = 1;
                }
            }
        }
    }
    free(buf);
    return ok;
}

typedef struct {
    char key[128];
    uint32_t width;
    int has_uub;
    unsigned __int128 uub;
    const char *uub_expr;
    size_t uub_len;
    int has_nonneg;
    const char *nn_expr;
    size_t nn_len;
    int has_sub;
    unsigned __int128 sub;
    const char *sub_expr;
    size_t sub_len;
    int has_nz;
    const char *nz_expr;
    size_t nz_len;
} BvBoundEntry;

typedef struct {
    BvBoundEntry *items;
    uint32_t count, cap;
} BvBoundSet;

static BvBoundEntry *bv_bound_get(BvBoundSet *bs, const char *s, size_t len, uint32_t width) {
    while (len && isspace((unsigned char)*s)) { s++; len--; }
    while (len && isspace((unsigned char)s[len - 1])) len--;
    if (len == 0 || len >= 128 || width == 0 || width > 127) return NULL;
    for (uint32_t i = 0; i < bs->count; ++i) {
        if (bs->items[i].width == width && strlen(bs->items[i].key) == len &&
            !memcmp(bs->items[i].key, s, len))
            return &bs->items[i];
    }
    if (bs->count == bs->cap) {
        uint32_t nc = bs->cap ? bs->cap * 2u : 32u;
        BvBoundEntry *ni = realloc(bs->items, sizeof(*ni) * nc);
        if (!ni) return NULL;
        bs->items = ni;
        bs->cap = nc;
    }
    BvBoundEntry *e = &bs->items[bs->count++];
    memset(e, 0, sizeof(*e));
    memcpy(e->key, s, len);
    e->key[len] = '\0';
    e->width = width;
    return e;
}

static uint32_t min_bit_width_u128(unsigned __int128 v) {
    uint32_t k = 0;
    while (v > 0) { v >>= 1; k++; }
    return k;
}

static int parse_zext_term(const char *s, size_t len, uint32_t *ext_out,
                           const char **arg_out, size_t *alen_out) {
    while (len && isspace((unsigned char)*s)) { s++; len--; }
    while (len && isspace((unsigned char)s[len - 1])) len--;
    if (len < 6 || s[0] != '(' || s[len - 1] != ')') return 0;
    char *tmp = malloc(len + 1);
    if (!tmp) return 0;
    memcpy(tmp, s + 1, len - 2);
    tmp[len - 2] = '\0';
    const char *q = tmp;
    skip_ws_cmt(&q);
    if (*q != '(') { free(tmp); return 0; }
    const char *op_s = q;
    if (!skip_sexpr(&q)) { free(tmp); return 0; }
    size_t op_l = (size_t)(q - op_s);
    skip_ws_cmt(&q);
    const char *arg_s = q;
    if (!skip_sexpr(&q)) { free(tmp); return 0; }
    size_t arg_l = (size_t)(q - arg_s);
    skip_ws_cmt(&q);
    int ok = 0;
    unsigned long k = 0;
    if (*q == '\0' && op_l < 64) {
        char optxt[64];
        memcpy(optxt, op_s, op_l); optxt[op_l] = '\0';
        if (sscanf(optxt, "(_ zero_extend %lu)", &k) == 1 && k >= 1ul && k <= 127ul) {
            *ext_out = (uint32_t)k;
            *arg_out = s + 1 + (arg_s - tmp);
            *alen_out = arg_l;
            ok = 1;
        }
    }
    free(tmp);
    return ok;
}

static void collect_bv_bounds(const SmtCmdVec *cmds, const char *s, size_t len,
                              int depth, BvBoundSet *bs) {
    if (depth > 24 || bs->count >= 256) return;
    while (len && isspace((unsigned char)*s)) { s++; len--; }
    while (len && isspace((unsigned char)s[len - 1])) len--;
    if (len == 0) return;
    if (s[0] != '(') {
        if (len < 128) {
            for (uint32_t i = 0; i < cmds->count; ++i) {
                if (cmds->items[i].kind == SCMD_DEF_FUN0 &&
                    strlen(cmds->items[i].name) == len &&
                    !memcmp(cmds->items[i].name, s, len)) {
                    collect_bv_bounds(cmds, cmds->items[i].body_start, cmds->items[i].body_len,
                                      depth + 1, bs);
                    break;
                }
            }
        }
        return;
    }
    char head[64];
    const char *a0 = NULL, *a1 = NULL;
    size_t l0 = 0, l1 = 0;
    int na = 0;
    if (!parse_sexpr_head_args(s, len, head, sizeof(head), &a0, &l0, &a1, &l1, &na)) return;
    if (!strcmp(head, "and")) {
        char *tmp = malloc(len + 1);
        if (!tmp) return;
        memcpy(tmp, s + 1, len - 2);
        tmp[len - 2] = '\0';
        const char *q = tmp;
        char dummy[64];
        if (read_atom(NULL, &q, dummy, sizeof(dummy))) {
            for (;;) {
                skip_ws_cmt(&q);
                if (!*q) break;
                const char *st = q;
                if (!skip_sexpr(&q)) break;
                collect_bv_bounds(cmds, s + 1 + (st - tmp), (size_t)(q - st), depth + 1, bs);
            }
        }
        free(tmp);
        return;
    }
    const char *ih = head;
    int negated = 0;
    const char *expr_s = s;
    size_t expr_l = len;
    if (!strcmp(head, "not") && na == 1) {
        const char *cur = a0; size_t clen = l0;
        for (int ex = 0; ex < 8 && clen > 0 && clen < 128; ++ex) {
            while (clen && isspace((unsigned char)*cur)) { cur++; clen--; }
            while (clen && isspace((unsigned char)cur[clen - 1])) clen--;
            if (clen == 0 || cur[0] != '(') {
                int found = 0;
                for (uint32_t i = 0; i < cmds->count; ++i) {
                    if (cmds->items[i].kind == SCMD_DEF_FUN0 &&
                        strlen(cmds->items[i].name) == clen &&
                        !memcmp(cmds->items[i].name, cur, clen)) {
                        cur = cmds->items[i].body_start; clen = cmds->items[i].body_len;
                        found = 1; break;
                    }
                }
                if (!found) break;
            } else break;
        }
        char ih_buf[64];
        if (!parse_sexpr_head_args(cur, clen, ih_buf, sizeof(ih_buf), &a0, &l0, &a1, &l1, &na))
            return;
        ih = ih_buf;
        negated = 1;
    }
    if (na != 2) return;
    unsigned __int128 c0 = 0, c1 = 0;
    uint32_t w0 = 0, w1 = 0;
    int is_c0 = parse_bv_const_u128(a0, l0, &c0, &w0);
    int is_c1 = parse_bv_const_u128(a1, l1, &c1, &w1);
    if (is_c0 == is_c1) return;
    const char *xs = is_c1 ? a0 : a1;
    size_t xl = is_c1 ? l0 : l1;
    unsigned __int128 cv = is_c1 ? c1 : c0;
    uint32_t w = is_c1 ? w1 : w0;
    unsigned __int128 half = pow2_u128(w - 1u);

    if (!negated && !strcmp(ih, "=")) {
        BvBoundEntry *e = bv_bound_get(bs, xs, xl, w);
        if (!e) return;
        if (!e->has_uub || cv < e->uub) {
            e->has_uub = 1; e->uub = cv; e->uub_expr = expr_s; e->uub_len = expr_l;
        }
        if (cv < half) { e->has_nonneg = 1; e->nn_expr = expr_s; e->nn_len = expr_l; }
        if (cv != 0) { e->has_nz = 1; e->nz_expr = expr_s; e->nz_len = expr_l; }
        return;
    }
    if (!negated && !strcmp(ih, "distinct") && cv == 0) {
        BvBoundEntry *e = bv_bound_get(bs, xs, xl, w);
        if (e && !e->has_nz) { e->has_nz = 1; e->nz_expr = expr_s; e->nz_len = expr_l; }
        return;
    }
    /* Normalize relation so it reads (x OP cv). */
    const char *op = ih;
    if (negated) {
        if (!strcmp(ih, "bvult")) op = "bvuge";
        else if (!strcmp(ih, "bvule")) op = "bvugt";
        else if (!strcmp(ih, "bvugt")) op = "bvule";
        else if (!strcmp(ih, "bvuge")) op = "bvult";
        else if (!strcmp(ih, "bvslt")) op = "bvsge";
        else if (!strcmp(ih, "bvsle")) op = "bvsgt";
        else if (!strcmp(ih, "bvsgt")) op = "bvsle";
        else if (!strcmp(ih, "bvsge")) op = "bvslt";
        else return;
    }
    if (is_c0) {
        if (!strcmp(op, "bvult")) op = "bvugt";
        else if (!strcmp(op, "bvule")) op = "bvuge";
        else if (!strcmp(op, "bvugt")) op = "bvult";
        else if (!strcmp(op, "bvuge")) op = "bvule";
        else if (!strcmp(op, "bvslt")) op = "bvsgt";
        else if (!strcmp(op, "bvsle")) op = "bvsge";
        else if (!strcmp(op, "bvsgt")) op = "bvslt";
        else if (!strcmp(op, "bvsge")) op = "bvsle";
        else return;
    }
    BvBoundEntry *e = bv_bound_get(bs, xs, xl, w);
    if (!e) return;
    if (!strcmp(op, "bvule")) {
        if (!e->has_uub || cv < e->uub) { e->has_uub = 1; e->uub = cv; e->uub_expr = expr_s; e->uub_len = expr_l; }
    } else if (!strcmp(op, "bvult") && cv > 0) {
        unsigned __int128 ub = cv - 1u;
        if (!e->has_uub || ub < e->uub) { e->has_uub = 1; e->uub = ub; e->uub_expr = expr_s; e->uub_len = expr_l; }
    } else if (!strcmp(op, "bvugt")) {
        if (!e->has_nz) { e->has_nz = 1; e->nz_expr = expr_s; e->nz_len = expr_l; }
    } else if (!strcmp(op, "bvuge") && cv > 0) {
        if (!e->has_nz) { e->has_nz = 1; e->nz_expr = expr_s; e->nz_len = expr_l; }
    } else if (!strcmp(op, "bvsge") && (cv == 0 || cv < half)) {
        if (!e->has_nonneg) { e->has_nonneg = 1; e->nn_expr = expr_s; e->nn_len = expr_l; }
        if (cv > 0 && cv < half && !e->has_nz) { e->has_nz = 1; e->nz_expr = expr_s; e->nz_len = expr_l; }
    } else if (!strcmp(op, "bvsgt") && (cv == 0 || cv < half || cv == bv_max_u128(w))) {
        if (!e->has_nonneg) { e->has_nonneg = 1; e->nn_expr = expr_s; e->nn_len = expr_l; }
        if (cv < half && !e->has_nz) { e->has_nz = 1; e->nz_expr = expr_s; e->nz_len = expr_l; }
    } else if (!strcmp(op, "bvsle") && cv < half) {
        if (!e->has_sub || cv < e->sub) { e->has_sub = 1; e->sub = cv; e->sub_expr = expr_s; e->sub_len = expr_l; }
    } else if (!strcmp(op, "bvslt") && cv > 0 && cv <= half) {
        unsigned __int128 ub = cv - 1u;
        if (!e->has_sub || ub < e->sub) { e->has_sub = 1; e->sub = ub; e->sub_expr = expr_s; e->sub_len = expr_l; }
    }
}

typedef struct {
    char **items;
    uint32_t count, cap;
} CutList;

static int cut_list_has(const CutList *cl, const char *s) {
    for (uint32_t i = 0; i < cl->count; ++i)
        if (!strcmp(cl->items[i], s)) return 1;
    return 0;
}

static void cut_list_add(CutList *cl, const char *s) {
    if (cut_list_has(cl, s)) return;
    if (cl->count == cl->cap) {
        uint32_t nc = cl->cap ? cl->cap * 2u : 16u;
        char **ni = realloc(cl->items, sizeof(*ni) * nc);
        if (!ni) return;
        cl->items = ni;
        cl->cap = nc;
    }
    cl->items[cl->count++] = strdup(s);
}

static int certify_cut(const SmtCmdVec *cmds, const char *logic,
                       const char *const *prems, const size_t *plens, uint32_t nprems,
                       const char *goal, const char *cpc_sig_path,
                       int require_external, uint64_t deadline_ms) {
    uint64_t now = monotonic_ms_now();
    if (now >= deadline_ms) return 0;
    unsigned rem = (unsigned)(deadline_ms - now);
    if (rem < 150u) return 0;
    if (rem > 2500u) rem = 2500u;
    char *qsub = smt_build_subset_query_n(cmds, logic, prems, plens, nprems, goal, strlen(goal));
    if (!qsub) return 0;
    char cerr[256] = "";
    WkyAletheReport rep;
    WkyAletheStatus st = wky_cvc5_cpc_prove_and_check_raw(qsub, cpc_sig_path,
                                                          require_external, rem,
                                                          &rep, cerr, sizeof(cerr));
    free(qsub);
    return st == WKY_ALETHE_OK;
}

static const BvBoundEntry *bv_bound_find(const BvBoundSet *bs, const char *s, size_t len) {
    while (len && isspace((unsigned char)*s)) { s++; len--; }
    while (len && isspace((unsigned char)s[len - 1])) len--;
    if (len == 0 || len >= 128) return NULL;
    for (uint32_t i = 0; i < bs->count; ++i) {
        if (strlen(bs->items[i].key) == len && !memcmp(bs->items[i].key, s, len))
            return &bs->items[i];
    }
    return NULL;
}

static int find_pos_bvult_conjunct(const SmtCmdVec *cmds, const char *s, size_t len,
                                   const char *var_tok, int depth,
                                   const char **out_expr, size_t *out_len) {
    if (depth > 16) return 0;
    while (len && isspace((unsigned char)*s)) { s++; len--; }
    while (len && isspace((unsigned char)s[len - 1])) len--;
    if (len < 3 || s[0] != '(') return 0;
    char head[32] = "";
    const char *a0 = NULL, *a1 = NULL;
    size_t l0 = 0, l1 = 0;
    int na = 0;
    if (!parse_sexpr_head_args(s, len, head, sizeof(head), &a0, &l0, &a1, &l1, &na))
        return 0;
    if (!strcmp(head, "bvult") && na == 2) {
        size_t vl = strlen(var_tok);
        if (l0 == vl && !memcmp(a0, var_tok, vl)) {
            *out_expr = s;
            *out_len = len;
            return 1;
        }
        return 0;
    }
    if (!strcmp(head, "and")) {
        const char *p = s + 1;
        skip_ws_cmt(&p);
        while (*p && !isspace((unsigned char)*p) && *p != ')') p++;
        const char *end = s + len - 1;
        while (p < end) {
            skip_ws_cmt(&p);
            if (p >= end || *p == ')') break;
            const char *st = p;
            if (!skip_sexpr(&p)) break;
            if (find_pos_bvult_conjunct(cmds, st, (size_t)(p - st), var_tok, depth + 1, out_expr, out_len))
                return 1;
        }
        return 0;
    }
    if (na == 0 && len < 128) {
        return 0;
    }
    return 0;
}

static int find_bvult_for_var(const SmtCmdVec *cmds, const char *var_tok,
                              const char **out_expr, size_t *out_len) {
    /* First search direct asserts, then unwind 0-ary Bool define-funs referenced by asserts. */
    for (uint32_t i = 0; i < cmds->count; ++i) {
        if (cmds->items[i].kind != SCMD_ASSERT) continue;
        if (find_pos_bvult_conjunct(cmds, cmds->items[i].body_start, cmds->items[i].body_len,
                                    var_tok, 0, out_expr, out_len))
            return 1;
    }
    /* Follow 0-ary Bool define-fun aliases in asserts (e.g. _e26 -> _linv23 -> _e14 -> _s13). */
    for (uint32_t i = 0; i < cmds->count; ++i) {
        if (cmds->items[i].kind != SCMD_DEF_FUN0) continue;
        if (cmds->items[i].sort_len != 4 || memcmp(cmds->items[i].sort_start, "Bool", 4) != 0)
            continue;
        if (find_pos_bvult_conjunct(cmds, cmds->items[i].body_start, cmds->items[i].body_len,
                                    var_tok, 0, out_expr, out_len)) {
            /* Only accept if this define-fun is itself positively asserted (directly or via and-chain). */
            const char *dname = cmds->items[i].name;
            for (uint32_t j = 0; j < cmds->count; ++j) {
                if (cmds->items[j].kind != SCMD_ASSERT) continue;
                const char *ab = cmds->items[j].body_start;
                size_t al = cmds->items[j].body_len;
                /* Quick syntactic reachability check within 12 steps via queue. */
                const char *q[32];
                uint32_t qh = 0, qt = 0;
                int hit = 0;
                /* Walk top-level positive conjuncts of assert j and follow Bool def names. */
                const char *stack_s[64];
                size_t stack_l[64];
                int sp = 0;
                stack_s[sp] = ab; stack_l[sp] = al; sp++;
                while (sp > 0 && qt < 32 && !hit) {
                    const char *cs = stack_s[--sp];
                    size_t cl = stack_l[sp];
                    while (cl && isspace((unsigned char)*cs)) { cs++; cl--; }
                    while (cl && isspace((unsigned char)cs[cl - 1])) cl--;
                    if (cl == 0) continue;
                    if (cs[0] == '(') {
                        char hd[32] = "";
                        const char *x0 = NULL, *x1 = NULL;
                        size_t xl0 = 0, xl1 = 0;
                        int na = 0;
                        if (parse_sexpr_head_args(cs, cl, hd, sizeof(hd), &x0, &xl0, &x1, &xl1, &na) &&
                            !strcmp(hd, "and")) {
                            const char *p = cs + 1;
                            skip_ws_cmt(&p);
                            while (*p && !isspace((unsigned char)*p) && *p != ')') p++;
                            const char *end = cs + cl - 1;
                            while (p < end && sp < 64) {
                                skip_ws_cmt(&p);
                                if (p >= end || *p == ')') break;
                                const char *st = p;
                                if (!skip_sexpr(&p)) break;
                                stack_s[sp] = st; stack_l[sp] = (size_t)(p - st); sp++;
                            }
                        }
                    } else if (cl < 128) {
                        if (cl == strlen(dname) && !memcmp(cs, dname, cl)) { hit = 1; break; }
                        for (uint32_t k = 0; k < cmds->count; ++k) {
                            if (cmds->items[k].kind == SCMD_DEF_FUN0 &&
                                strlen(cmds->items[k].name) == cl &&
                                !memcmp(cmds->items[k].name, cs, cl) &&
                                cmds->items[k].sort_len == 4 &&
                                !memcmp(cmds->items[k].sort_start, "Bool", 4)) {
                                int dup = 0;
                                for (uint32_t qi = 0; qi < qt; ++qi)
                                    if (!strcmp(q[qi], cmds->items[k].name)) { dup = 1; break; }
                                if (!dup && sp < 64 && qt < 32) {
                                    q[qt++] = cmds->items[k].name;
                                    stack_s[sp] = cmds->items[k].body_start;
                                    stack_l[sp] = cmds->items[k].body_len;
                                    sp++;
                                }
                                break;
                            }
                        }
                    }
                }
                (void)qh;
                if (hit) {
                    /* Re-bind out_expr to the exact asserted define-fun name if needed,
                     * or better, return the full positive bvult conjunct which is valid
                     * since dname itself is a positive conjunct of assert j! */
                    return 1;
                }
            }
        }
    }
    return 0;
}

static void try_add_zext_mul_add1_cut(const SmtCmdVec *cmds, const char *logic,
                                      uint32_t e,
                                      const char *xs, size_t xsl,
                                      const char *xy, size_t xyl,
                                      CutList *cuts,
                                      const char *cpc_sig_path, int require_external,
                                      uint64_t deadline_ms) {
    if (xsl == 0 || xsl >= 120 || xyl == 0 || xyl >= 120) return;
    /* Find 0-ary define-fun `xs = (bvadd A (_ bv1 W))`. */
    const char *body = NULL;
    size_t blen = 0;
    uint32_t w = 0;
    for (uint32_t i = 0; i < cmds->count; ++i) {
        if (cmds->items[i].kind != SCMD_DEF_FUN0) continue;
        if (strlen(cmds->items[i].name) == xsl && !memcmp(cmds->items[i].name, xs, xsl)) {
            body = cmds->items[i].body_start;
            blen = cmds->items[i].body_len;
            unsigned long sw = 0;
            char stmp[64];
            size_t sl = cmds->items[i].sort_len;
            if (sl < sizeof(stmp)) {
                memcpy(stmp, cmds->items[i].sort_start, sl);
                stmp[sl] = '\0';
                if (sscanf(stmp, "(_ BitVec %lu)", &sw) == 1 && sw >= 1ul && sw <= 64ul)
                    w = (uint32_t)sw;
            }
            break;
        }
    }
    if (!body || w == 0 || w + e > 128u) return;
    char hd[32] = "";
    const char *a0 = NULL, *a1 = NULL;
    size_t l0 = 0, l1 = 0;
    int na = 0;
    if (!parse_sexpr_head_args(body, blen, hd, sizeof(hd), &a0, &l0, &a1, &l1, &na) ||
        strcmp(hd, "bvadd") != 0 || na != 2 || l0 == 0 || l0 >= 96)
        return;
    unsigned __int128 cval = 0;
    uint32_t cw = 0;
    if (!parse_bv_const_u128(a1, l1, &cval, &cw) || cval != 1 || cw != w)
        return;
    char avar[96];
    memcpy(avar, a0, l0);
    avar[l0] = '\0';
    const char *prem = NULL;
    size_t pl = 0;
    if (!find_bvult_for_var(cmds, avar, &prem, &pl))
        return;
    uint32_t tw = w + e;
    char c0[384], c1[512];
    snprintf(c0, sizeof(c0),
             "(= ((_ zero_extend %u) %.*s) (bvadd ((_ zero_extend %u) %s) (_ bv1 %u)))",
             e, (int)xsl, xs, e, avar, tw);
    snprintf(c1, sizeof(c1),
             "(= (bvmul (bvadd ((_ zero_extend %u) %s) (_ bv1 %u)) ((_ zero_extend %u) %.*s)) "
             "(bvadd (bvmul ((_ zero_extend %u) %s) ((_ zero_extend %u) %.*s)) ((_ zero_extend %u) %.*s)))",
             e, avar, tw, e, (int)xyl, xy,
             e, avar, e, (int)xyl, xy, e, (int)xyl, xy);
    char c2[640];
    snprintf(c2, sizeof(c2),
             "(let ((_wky_ca ((_ zero_extend %u) %.*s)) "
             "(_wky_cb (bvadd ((_ zero_extend %u) %s) (_ bv1 %u))) "
             "(_wky_cz ((_ zero_extend %u) %.*s))) "
             "(=> (= _wky_ca _wky_cb) (= (bvmul _wky_ca _wky_cz) (bvmul _wky_cb _wky_cz))))",
             e, (int)xsl, xs, e, avar, tw, e, (int)xyl, xy);
    if (cut_list_has(cuts, c2)) return;
    const char *p0[1] = { prem };
    size_t pl0[1] = { pl };
    int v0 = cut_list_has(cuts, c0) || certify_cut(cmds, logic, p0, pl0, 1u, c0, cpc_sig_path, require_external, deadline_ms);
    if (v0) {
        cut_list_add(cuts, c0);
        if (certify_cut(cmds, logic, NULL, NULL, 0u, c1, cpc_sig_path, require_external, deadline_ms)) {
            cut_list_add(cuts, c1);
            /* Certify the universal congruence schema on fresh constants (avoids bit-blasting
             * define-fun expansion of xs), valid for every instantiation (_wky_ca, _wky_cb, _wky_cz). */
            char cg_q[320];
            snprintf(cg_q, sizeof(cg_q),
                     "(set-logic %s)\n"
                     "(declare-const _wky_ca (_ BitVec %u))\n"
                     "(declare-const _wky_cb (_ BitVec %u))\n"
                     "(declare-const _wky_cz (_ BitVec %u))\n"
                     "(assert (not (=> (= _wky_ca _wky_cb) (= (bvmul _wky_ca _wky_cz) (bvmul _wky_cb _wky_cz)))))\n"
                     "(check-sat)\n",
                     logic, tw, tw, tw);
            uint64_t now = monotonic_ms_now();
            if (now < deadline_ms) {
                unsigned rem = (unsigned)(deadline_ms - now);
                if (rem > 2000u) rem = 2000u;
                char cerr[256] = "";
                WkyAletheReport rep;
                if (rem >= 150u &&
                    wky_cvc5_cpc_prove_and_check_raw(cg_q, cpc_sig_path, require_external,
                                                     rem, &rep, cerr, sizeof(cerr)) == WKY_ALETHE_OK) {
                    cut_list_add(cuts, c2);
                }
            }
        }
    }
}

static void scan_expr_for_bv_cuts(const SmtCmdVec *cmds, const char *logic,
                                  const BvBoundSet *bs, const char *s, size_t len,
                                  int depth, CutList *cuts,
                                  const char *cpc_sig_path, int require_external,
                                  uint64_t deadline_ms) {
    if (depth > 32 || cuts->count >= 16u || monotonic_ms_now() >= deadline_ms) return;
    while (len && isspace((unsigned char)*s)) { s++; len--; }
    while (len && isspace((unsigned char)s[len - 1])) len--;
    if (len < 3 || s[0] != '(') return;
    char head[64] = "";
    const char *a0 = NULL, *a1 = NULL;
    size_t l0 = 0, l1 = 0;
    int na = 0;
    if (parse_sexpr_head_args(s, len, head, sizeof(head), &a0, &l0, &a1, &l1, &na) && !strcmp(head, "bvmul") && na == 2) {
        uint32_t e0 = 0, e1 = 0;
        const char *x0 = NULL, *x1 = NULL;
        size_t xl0 = 0, xl1 = 0;
        if (parse_zext_term(a0, l0, &e0, &x0, &xl0) &&
            parse_zext_term(a1, l1, &e1, &x1, &xl1) && e0 == e1) {
            try_add_zext_mul_add1_cut(cmds, logic, e0, x0, xl0, x1, xl1,
                                      cuts, cpc_sig_path, require_external, deadline_ms);
            try_add_zext_mul_add1_cut(cmds, logic, e0, x1, xl1, x0, xl0,
                                      cuts, cpc_sig_path, require_external, deadline_ms);
            const BvBoundEntry *b0 = bv_bound_find(bs, x0, xl0);
            const BvBoundEntry *b1 = bv_bound_find(bs, x1, xl1);
            if (b0 && b1 && b0->width == b1->width && b0->width + e0 <= 128u) {
                uint32_t w = b0->width, tw = w + e0;
                int ok0 = (b0->has_uub || (b0->has_nonneg && b0->has_sub));
                int ok1 = (b1->has_uub || (b1->has_nonneg && b1->has_sub));
                if (ok0 && ok1) {
                    unsigned __int128 ub0 = b0->has_uub ? b0->uub : b0->sub;
                    if (b0->has_nonneg && b0->has_sub && b0->sub < ub0) ub0 = b0->sub;
                    unsigned __int128 ub1 = b1->has_uub ? b1->uub : b1->sub;
                    if (b1->has_nonneg && b1->has_sub && b1->sub < ub1) ub1 = b1->sub;
                    uint32_t k0 = min_bit_width_u128(ub0);
                    uint32_t k1 = min_bit_width_u128(ub1);
                    if (k0 < w && k1 < w && k0 + k1 < tw) {
                        char c0[384], c1[384], c2[768];
                        if (k0 == 0) snprintf(c0, sizeof(c0), "(= %.*s (_ bv0 %u))", (int)xl0, x0, w);
                        else snprintf(c0, sizeof(c0), "(= ((_ extract %u %u) %.*s) (_ bv0 %u))",
                                      w - 1u, k0, (int)xl0, x0, w - k0);
                        if (k1 == 0) snprintf(c1, sizeof(c1), "(= %.*s (_ bv0 %u))", (int)xl1, x1, w);
                        else snprintf(c1, sizeof(c1), "(= ((_ extract %u %u) %.*s) (_ bv0 %u))",
                                      w - 1u, k1, (int)xl1, x1, w - k1);
                        if (k0 + k1 == 0) snprintf(c2, sizeof(c2), "(= %.*s (_ bv0 %u))", (int)len, s, tw);
                        else snprintf(c2, sizeof(c2), "(= ((_ extract %u %u) %.*s) (_ bv0 %u))",
                                      tw - 1u, k0 + k1, (int)len, s, tw - (k0 + k1));
                        if (!cut_list_has(cuts, c2)) {
                            const char *p0[2]; size_t pl0[2]; uint32_t np0 = 0;
                            if (b0->has_uub && ub0 == b0->uub) { p0[np0] = b0->uub_expr; pl0[np0] = b0->uub_len; np0++; }
                            else { p0[np0] = b0->nn_expr; pl0[np0] = b0->nn_len; np0++; p0[np0] = b0->sub_expr; pl0[np0] = b0->sub_len; np0++; }
                            const char *p1[2]; size_t pl1[2]; uint32_t np1 = 0;
                            if (b1->has_uub && ub1 == b1->uub) { p1[np1] = b1->uub_expr; pl1[np1] = b1->uub_len; np1++; }
                            else { p1[np1] = b1->nn_expr; pl1[np1] = b1->nn_len; np1++; p1[np1] = b1->sub_expr; pl1[np1] = b1->sub_len; np1++; }
                            int v0 = cut_list_has(cuts, c0) || certify_cut(cmds, logic, p0, pl0, np0, c0, cpc_sig_path, require_external, deadline_ms);
                            if (v0) cut_list_add(cuts, c0);
                            int v1 = v0 && (cut_list_has(cuts, c1) || certify_cut(cmds, logic, p1, pl1, np1, c1, cpc_sig_path, require_external, deadline_ms));
                            if (v1) cut_list_add(cuts, c1);
                            if (v0 && v1) {
                                const char *p2[2] = { c0, c1 };
                                size_t pl2[2] = { strlen(c0), strlen(c1) };
                                if (certify_cut(cmds, logic, p2, pl2, 2u, c2, cpc_sig_path, require_external, deadline_ms))
                                    cut_list_add(cuts, c2);
                            }
                        }
                    }
                }
            }
        }
    } else if (!strcmp(head, "bvsdiv") && na == 2) {
        const BvBoundEntry *ba = bv_bound_find(bs, a0, l0);
        const BvBoundEntry *bd = bv_bound_find(bs, a1, l1);
        if (ba && bd && ba->width == bd->width && ba->width >= 2u &&
            ba->has_nonneg && bd->has_nonneg && bd->has_nz) {
            uint32_t w = ba->width;
            int has_small = (ba->has_sub && bd->has_sub &&
                             min_bit_width_u128(ba->sub) <= 12u &&
                             min_bit_width_u128(bd->sub) <= 12u);
            if (has_small) {
                uint32_t k0 = min_bit_width_u128(ba->sub);
                uint32_t k1 = min_bit_width_u128(bd->sub);
                if (k0 < w && k1 < w) {
                    char c0[384], c1[384];
                    if (k0 == 0) snprintf(c0, sizeof(c0), "(= %.*s (_ bv0 %u))", (int)l0, a0, w);
                    else snprintf(c0, sizeof(c0), "(= ((_ extract %u %u) %.*s) (_ bv0 %u))",
                                  w - 1u, k0, (int)l0, a0, w - k0);
                    if (k1 == 0) snprintf(c1, sizeof(c1), "(= %.*s (_ bv0 %u))", (int)l1, a1, w);
                    else snprintf(c1, sizeof(c1), "(= ((_ extract %u %u) %.*s) (_ bv0 %u))",
                                  w - 1u, k1, (int)l1, a1, w - k1);
                    const char *pa[2] = { ba->nn_expr, ba->sub_expr };
                    size_t pla[2] = { ba->nn_len, ba->sub_len };
                    const char *pd[2] = { bd->nn_expr, bd->sub_expr };
                    size_t pld[2] = { bd->nn_len, bd->sub_len };
                    if (!cut_list_has(cuts, c0) && certify_cut(cmds, logic, pa, pla, 2u, c0, cpc_sig_path, require_external, deadline_ms))
                        cut_list_add(cuts, c0);
                    if (!cut_list_has(cuts, c1) && certify_cut(cmds, logic, pd, pld, 2u, c1, cpc_sig_path, require_external, deadline_ms))
                        cut_list_add(cuts, c1);
                }
            }
            /* Zero-TCB sign-bit bvsdiv == bvudiv rewrite cut (0.03s in cvc5 CPC + Ethos). */
            char sa[384], sd[384], nzd[384], eqg[512];
            snprintf(sa, sizeof(sa), "(= ((_ extract %u %u) %.*s) (_ bv0 1))", w - 1u, w - 1u, (int)l0, a0);
            snprintf(sd, sizeof(sd), "(= ((_ extract %u %u) %.*s) (_ bv0 1))", w - 1u, w - 1u, (int)l1, a1);
            snprintf(nzd, sizeof(nzd), "(distinct %.*s (_ bv0 %u))", (int)l1, a1, w);
            snprintf(eqg, sizeof(eqg), "(= (bvsdiv %.*s %.*s) (bvudiv %.*s %.*s))",
                     (int)l0, a0, (int)l1, a1, (int)l0, a0, (int)l1, a1);
            if (!cut_list_has(cuts, eqg)) {
                const char *pa[1] = { ba->nn_expr }; size_t pla[1] = { ba->nn_len };
                const char *pd[1] = { bd->nn_expr }; size_t pld[1] = { bd->nn_len };
                int va = cut_list_has(cuts, sa) || certify_cut(cmds, logic, pa, pla, 1u, sa, cpc_sig_path, require_external, deadline_ms);
                if (va) cut_list_add(cuts, sa);
                int vd = va && (cut_list_has(cuts, sd) || certify_cut(cmds, logic, pd, pld, 1u, sd, cpc_sig_path, require_external, deadline_ms));
                if (vd) cut_list_add(cuts, sd);
                if (va && vd) {
                    const char *pe[3] = { sa, sd, nzd };
                    size_t ple[3] = { strlen(sa), strlen(sd), strlen(nzd) };
                    if (certify_cut(cmds, logic, pe, ple, 3u, eqg, cpc_sig_path, require_external, deadline_ms))
                        cut_list_add(cuts, eqg);
                }
            }
        }
    }
    char *tmp = malloc(len + 1);
    if (!tmp) return;
    memcpy(tmp, s + 1, len - 2);
    tmp[len - 2] = '\0';
    const char *q = tmp;
    if (skip_sexpr(&q)) {
        for (;;) {
            skip_ws_cmt(&q);
            if (!*q) break;
            const char *st = q;
            if (!skip_sexpr(&q)) break;
            scan_expr_for_bv_cuts(cmds, logic, bs, s + 1 + (st - tmp), (size_t)(q - st),
                                  depth + 1, cuts, cpc_sig_path, require_external, deadline_ms);
        }
    }
    free(tmp);
}

char *smt_add_certified_bv_cuts(const char *src,
                                const char *cpc_sig_path,
                                int require_external,
                                uint64_t deadline_ms) {
    SmtCmdVec cmds;
    if (!parse_smt_top_commands(src, &cmds) || cmds.count == 0) {
        free(cmds.items);
        return NULL;
    }
    const char *logic = "QF_BV";
    BvBoundSet bs;
    memset(&bs, 0, sizeof(bs));
    for (uint32_t i = 0; i < cmds.count; ++i) {
        if (cmds.items[i].kind == SCMD_SET_LOGIC && cmds.items[i].name[0])
            logic = cmds.items[i].name;
        else if (cmds.items[i].kind == SCMD_ASSERT)
            collect_bv_bounds(&cmds, cmds.items[i].body_start, cmds.items[i].body_len, 0, &bs);
    }
    if (strcmp(logic, "QF_BV") != 0 && strcmp(logic, "QF_UFBV") != 0) {
        free(bs.items);
        free(cmds.items);
        return NULL;
    }
    CutList cuts;
    memset(&cuts, 0, sizeof(cuts));
    for (uint32_t i = 0; i < cmds.count; ++i) {
        if (cmds.items[i].kind == SCMD_DEF_FUN0 || cmds.items[i].kind == SCMD_ASSERT) {
            scan_expr_for_bv_cuts(&cmds, logic, &bs, cmds.items[i].body_start, cmds.items[i].body_len,
                                  0, &cuts, cpc_sig_path, require_external, deadline_ms);
        }
    }
    free(bs.items);
    if (cuts.count == 0) {
        free(cuts.items);
        free(cmds.items);
        return NULL;
    }
    char *out = NULL;
    size_t osz = 0;
    FILE *f = open_memstream(&out, &osz);
    if (!f) {
        for (uint32_t k = 0; k < cuts.count; ++k) free(cuts.items[k]);
        free(cuts.items);
        free(cmds.items);
        return NULL;
    }
    int inserted = 0;
    for (uint32_t i = 0; i < cmds.count; ++i) {
        if (cmds.items[i].kind == SCMD_CHECK_SAT && !inserted) {
            for (uint32_t k = 0; k < cuts.count; ++k)
                fprintf(f, "(assert %s)\n", cuts.items[k]);
            inserted = 1;
        }
        fwrite(cmds.items[i].start, 1, cmds.items[i].len, f);
        fputc('\n', f);
    }
    if (!inserted) {
        for (uint32_t k = 0; k < cuts.count; ++k)
            fprintf(f, "(assert %s)\n", cuts.items[k]);
    }
    fclose(f);
    for (uint32_t k = 0; k < cuts.count; ++k) free(cuts.items[k]);
    free(cuts.items);
    free(cmds.items);
    return out;
}

