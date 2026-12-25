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
                    (cmds->items[k].kind == SCMD_DECL_CONST || cmds->items[k].kind == SCMD_DEF_FUN0) &&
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
                (cmds->items[k].kind == SCMD_DECL_CONST || cmds->items[k].kind == SCMD_DEF_FUN0) &&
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

static char *smt_build_subset_query(const SmtCmdVec *cmds, const char *logic,
                                    const char *a1, size_t l1,
                                    const char *a2, size_t l2,
                                    const char *goal, size_t gl) {
    SmtCmdVec copy;
    copy.count = cmds->count;
    copy.cap = cmds->count;
    copy.items = malloc(sizeof(SmtCmd) * (cmds->count ? cmds->count : 1u));
    if (!copy.items) return NULL;
    memcpy(copy.items, cmds->items, sizeof(SmtCmd) * cmds->count);
    for (uint32_t i = 0; i < copy.count; ++i) copy.items[i].keep = 0;
    mark_sym_refs(a1, l1, &copy);
    mark_sym_refs(a2, l2, &copy);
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
        if (copy.items[i].kind != SCMD_DECL_CONST && copy.items[i].kind != SCMD_DEF_FUN0) continue;
        fwrite(copy.items[i].start, 1, copy.items[i].len, f);
        fputc('\n', f);
    }
    fputs("(assert (and ", f);
    fwrite(a1, 1, l1, f);
    fputc(' ', f);
    fwrite(a2, 1, l2, f);
    fputs(" (not ", f);
    fwrite(goal, 1, gl, f);
    fputs(")))\n(check-sat)\n", f);
    fclose(f);
    free(copy.items);
    return out;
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

