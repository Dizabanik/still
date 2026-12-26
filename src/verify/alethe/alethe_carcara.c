#include "alethe_internal.h"



void skip_ws_cmt(const char **p) {
    while (**p) {
        if (isspace((unsigned char)**p)) { (*p)++; continue; }
        if (**p == ';') {
            while (**p && **p != '\n') (*p)++;
            continue;
        }
        break;
    }
}

int read_atom(Arena *arena, const char **p, char *buf, size_t cap) {
    skip_ws_cmt(p);
    if (!**p) return 0;
    if (**p == '|' ) {
        (*p)++;
        size_t i = 0;
        while (**p && **p != '|') {
            if (i + 1 < cap) buf[i++] = **p;
            (*p)++;
        }
        if (**p != '|') return 0;
        (*p)++;
        buf[i] = '\0';
        return 1;
    }
    if (**p == '"') {
        (*p)++;
        size_t i = 0;
        while (**p && **p != '"') {
            if (**p == '\\' && (*p)[1]) { (*p)++; }
            if (i + 1 < cap) buf[i++] = **p;
            (*p)++;
        }
        if (**p != '"') return 0;
        (*p)++;
        buf[i] = '\0';
        return 1;
    }
    size_t i = 0;
    while (**p && !isspace((unsigned char)**p) && **p != '(' && **p != ')' && **p != ';') {
        if (i + 1 < cap) buf[i++] = **p;
        (*p)++;
    }
    buf[i] = '\0';
    (void)arena;
    return i > 0;
}

int skip_sexpr(const char **p) {
    skip_ws_cmt(p);
    if (!**p) return 0;
    if (**p == '(') {
        int depth = 1;
        (*p)++;
        while (**p && depth > 0) {
            if (**p == ';') { while (**p && **p != '\n') (*p)++; continue; }
            if (**p == '"') {
                (*p)++;
                while (**p && **p != '"') {
                    if (**p == '\\' && (*p)[1]) (*p)++;
                    (*p)++;
                }
                if (**p != '"') return 0;
                (*p)++;
                continue;
            }
            if (**p == '|') {
                (*p)++;
                while (**p && **p != '|') (*p)++;
                if (**p != '|') return 0;
                (*p)++;
                continue;
            }
            if (**p == '(') depth++;
            else if (**p == ')') depth--;
            (*p)++;
        }
        return depth == 0;
    }
    char tmp[128];
    return read_atom(NULL, p, tmp, sizeof(tmp));
}

static int is_forbidden_alethe_rule(const char *rule) {
    if (!rule) return 1;
    /* Strict zero-TRUST policy: reject trust, hole, unchecked lia_generic,
     * sorry, oracle, unknown, and trust_* / cvc5_trust* rules. */
    return !strcmp(rule, "trust") ||
           !strcmp(rule, "hole") ||
           !strcmp(rule, "lia_generic") ||
           !strcmp(rule, "sorry") ||
           !strcmp(rule, "oracle") ||
           !strcmp(rule, "unknown") ||
           !strncmp(rule, "trust_", 6) ||
           !strncmp(rule, "cvc5_trust", 10);
}

static int find_tool_on_path(const char *name, char *out_buf, size_t out_cap) {
    const char *path = getenv("PATH");
    if (!path || !name) return 0;
    char *dup = strdup(path);
    if (!dup) return 0;
    char *savep = NULL;
    char *tok = strtok_r(dup, ":", &savep);
    while (tok) {
        char full[1024];
        snprintf(full, sizeof(full), "%s/%s", tok, name);
        if (access(full, X_OK) == 0) {
            if (out_buf && out_cap) snprintf(out_buf, out_cap, "%s", full);
            free(dup);
            return 1;
        }
        tok = strtok_r(NULL, ":", &savep);
    }
    free(dup);
    return 0;
}

int tool_on_path(const char *name) {
    return find_tool_on_path(name, NULL, 0);
}

static int spawn_capture(char *const argv[], pid_t *pid, int *read_fd) {
    // Serialize setup and spawn so parallel proof workers cannot inherit each other's pipes.
    static pthread_mutex_t spawn_lock = PTHREAD_MUTEX_INITIALIZER;
    int pipefd[2];
    pthread_mutex_lock(&spawn_lock);
    if (pipe(pipefd) != 0) {
        pthread_mutex_unlock(&spawn_lock);
        return 0;
    }

    posix_spawn_file_actions_t fa;
    int sr = fcntl(pipefd[0], F_SETFD, FD_CLOEXEC);
    if (!sr) sr = fcntl(pipefd[1], F_SETFD, FD_CLOEXEC);
    if (!sr) sr = posix_spawn_file_actions_init(&fa);
    if (!sr) {
        sr = posix_spawn_file_actions_adddup2(&fa, pipefd[1], STDOUT_FILENO);
        if (!sr) sr = posix_spawn_file_actions_adddup2(&fa, pipefd[1], STDERR_FILENO);
        if (!sr) sr = posix_spawn_file_actions_addclose(&fa, pipefd[0]);
        if (!sr) sr = posix_spawn_file_actions_addclose(&fa, pipefd[1]);
        if (!sr) sr = posix_spawnp(pid, argv[0], &fa, NULL, argv, environ);
        posix_spawn_file_actions_destroy(&fa);
    }
    close(pipefd[1]);
    pthread_mutex_unlock(&spawn_lock);
    if (sr != 0) {
        close(pipefd[0]);
        return 0;
    }
    *read_fd = pipefd[0];
    return 1;
}

static int run_cmd_capture(char *const argv[], char *out, size_t out_cap, int *exit_code) {
    int fd;
    pid_t pid;
    if (!spawn_capture(argv, &pid, &fd)) return 0;
    size_t total = 0;
    ssize_t n;
    while (total + 1 < out_cap && (n = read(fd, out + total, out_cap - 1 - total)) > 0)
        total += (size_t)n;
    out[total] = '\0';
    close(fd);
    int status = 0;
    while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
    if (exit_code) *exit_code = WIFEXITED(status) ? WEXITSTATUS(status) : -1;
    return 1;
}

static int is_empty_clause_sexpr(const char *s) {
    if (!s || *s != '(') return 0;
    s++;
    while (*s && isspace((unsigned char)*s)) s++;
    if (s[0] != 'c' || s[1] != 'l') return 0;
    s += 2;
    while (*s && isspace((unsigned char)*s)) s++;
    return *s == ')';
}

static int scan_alethe_commands(Arena *arena, const char **pp, int depth,
                                WkyAletheReport *rep, int *saw_empty_clause,
                                int *saw_unsat, char *err_buf, size_t err_cap) {
    const char *p = *pp;
    while (1) {
        skip_ws_cmt(&p);
        if (!*p) break;
        if (*p == ')') {
            if (depth > 0) { *pp = p; return 1; }
            snprintf(err_buf, err_cap, "unexpected ')' in Alethe proof");
            return 0;
        }
        if (*p != '(') {
            char atom[128];
            if (!read_atom(arena, &p, atom, sizeof(atom))) {
                snprintf(err_buf, err_cap, "malformed token in Alethe proof");
                return 0;
            }
            if (!strcmp(atom, "unsat") && saw_unsat) *saw_unsat = 1;
            continue;
        }
        /* Allow cvc5's outer wrapper `( (assume ...) (step ...) ... )` */
        p++; /* consume '(' */
        skip_ws_cmt(&p);
        if (*p == '(' && depth == 0) {
            if (!scan_alethe_commands(arena, &p, depth + 1, rep,
                                      saw_empty_clause, saw_unsat, err_buf, err_cap))
                return 0;
            skip_ws_cmt(&p);
            if (*p != ')') {
                snprintf(err_buf, err_cap, "expected ')' closing wrapped Alethe proof");
                return 0;
            }
            p++;
            continue;
        }
        char head[128];
        if (!read_atom(arena, &p, head, sizeof(head))) {
            snprintf(err_buf, err_cap, "malformed command list in Alethe proof");
            return 0;
        }
        if (!strcmp(head, "assume")) {
            rep->assume_count++;
            if (!skip_sexpr(&p) || !skip_sexpr(&p)) {
                snprintf(err_buf, err_cap, "malformed (assume ...) command");
                return 0;
            }
        } else if (!strcmp(head, "step")) {
            rep->step_count++;
            char id[128];
            if (!read_atom(arena, &p, id, sizeof(id))) {
                snprintf(err_buf, err_cap, "malformed (step ...) id");
                return 0;
            }
            skip_ws_cmt(&p);
            const char *cl_start = p;
            if (!skip_sexpr(&p)) {
                snprintf(err_buf, err_cap, "malformed (step ...) clause");
                return 0;
            }
            if ((depth == 0 || depth == 1) && saw_empty_clause && is_empty_clause_sexpr(cl_start))
                *saw_empty_clause = 1;
            while (1) {
                skip_ws_cmt(&p);
                if (!*p) {
                    snprintf(err_buf, err_cap, "unterminated (step ...) in Alethe proof");
                    return 0;
                }
                if (*p == ')') break;
                if (*p == ':') {
                    char kw[128];
                    if (!read_atom(arena, &p, kw, sizeof(kw))) {
                        snprintf(err_buf, err_cap, "malformed keyword in (step ...)");
                        return 0;
                    }
                    if (!strcmp(kw, ":rule")) {
                        char rule[128];
                        if (!read_atom(arena, &p, rule, sizeof(rule))) {
                            snprintf(err_buf, err_cap, "missing rule name after :rule");
                            return 0;
                        }
                        if (is_forbidden_alethe_rule(rule)) {
                            rep->trust_count++;
                            if (!rep->first_bad_rule)
                                rep->first_bad_rule = arena_strdup(arena, rule);
                        }
                    } else if (!strcmp(kw, ":premises") || !strcmp(kw, ":args")) {
                        if (!skip_sexpr(&p)) {
                            snprintf(err_buf, err_cap, "malformed %s list in (step ...)", kw);
                            return 0;
                        }
                    }
                } else {
                    if (!skip_sexpr(&p)) {
                        snprintf(err_buf, err_cap, "malformed operand in (step ...)");
                        return 0;
                    }
                }
            }
        } else if (!strcmp(head, "anchor")) {
            /* Consume anchor header kwargs (`:step <id>`, `:args (...)`), then
             * recurse into nested commands so hidden `:rule trust` steps inside
             * anchors are ALWAYS detected. */
            while (1) {
                skip_ws_cmt(&p);
                if (!*p) {
                    snprintf(err_buf, err_cap, "unterminated (anchor ...) in Alethe proof");
                    return 0;
                }
                if (*p == ')') break;
                if (*p == ':') {
                    char kw[128];
                    if (!read_atom(arena, &p, kw, sizeof(kw)) || !skip_sexpr(&p)) {
                        snprintf(err_buf, err_cap, "malformed keyword arg in (anchor ...)");
                        return 0;
                    }
                    continue;
                }
                if (!scan_alethe_commands(arena, &p, depth + 1, rep,
                                          saw_empty_clause, saw_unsat, err_buf, err_cap))
                    return 0;
            }
        } else if (!strcmp(head, "define-fun") || !strcmp(head, "declare-const") ||
                   !strcmp(head, "declare-fun")) {
            while (1) {
                skip_ws_cmt(&p);
                if (!*p || *p == ')') break;
                if (!skip_sexpr(&p)) {
                    snprintf(err_buf, err_cap, "malformed declaration in Alethe proof");
                    return 0;
                }
            }
        } else {
            while (1) {
                skip_ws_cmt(&p);
                if (!*p || *p == ')') break;
                if (!skip_sexpr(&p)) {
                    snprintf(err_buf, err_cap, "malformed command '%s' in Alethe proof", head);
                    return 0;
                }
            }
        }
        skip_ws_cmt(&p);
        if (*p != ')') {
            snprintf(err_buf, err_cap, "expected ')' closing Alethe command");
            return 0;
        }
        p++;
    }
    *pp = p;
    return 1;
}

WkyAletheStatus wky_alethe_verify_proof(Arena *arena,
                                        const char *smt_problem_path,
                                        const char *proof_path,
                                        const char *proof_text,
                                        int require_carcara,
                                        WkyAletheReport *report_out,
                                        char *err_buf, size_t err_cap) {
    WkyAletheReport rep;
    memset(&rep, 0, sizeof(rep));
    if (!proof_text && !proof_path) {
        snprintf(err_buf, err_cap, "no Alethe proof provided");
        return WKY_ALETHE_MALFORMED;
    }
    char *loaded = NULL;
    const char *src = proof_text;
    if (!src) {
        loaded = read_file(proof_path);
        src = loaded;
    }

    /* Built-in strict zero-TRUST Alethe S-expression scanner (recursive over anchors). */
    const char *p = src;
    int saw_empty_clause = 0;
    int saw_unsat = 0;
    if (!scan_alethe_commands(arena, &p, 0, &rep, &saw_empty_clause, &saw_unsat,
                              err_buf, err_cap)) {
        free(loaded);
        if (report_out) *report_out = rep;
        return WKY_ALETHE_MALFORMED;
    }
    free(loaded);

    if (rep.trust_count > 0) {
        if (report_out) *report_out = rep;
        snprintf(err_buf, err_cap,
                 "Alethe proof REJECTED: contains %u forbidden trust/unverified step(s) (first: '%s')",
                 rep.trust_count, rep.first_bad_rule ? rep.first_bad_rule : "trust");
        return WKY_ALETHE_TRUST_FORBIDDEN;
    }
    if (rep.step_count == 0 || !saw_empty_clause) {
        (void)saw_unsat;
        if (report_out) *report_out = rep;
        snprintf(err_buf, err_cap,
                 "Alethe proof REJECTED: missing derivation of empty clause `(cl)`");
        return WKY_ALETHE_MALFORMED;
    }

    /* Invoke external Carcara (Rust, strict zero-TRUST mode) when available.
     * Real Carcara uses `carcara check --strict-parsing <proof> <problem>`
     * (without --ignore-unknown-rules), and returns exit 0 with stdout "holey"
     * if holes/lia_generic are present — so we explicitly require "valid" and
     * reject "holey", "invalid", or "trust". */
    if (proof_path && smt_problem_path && tool_on_path("carcara")) {
        char cout[8192];
        int rc = -1;
        char *argv[] = {
            "carcara", "check", "--strict-parsing",
            (char *)proof_path, (char *)smt_problem_path, NULL
        };
        rep.carcara_invoked = 1;
        if (!run_cmd_capture(argv, cout, sizeof(cout), &rc) || rc != 0) {
            if (report_out) *report_out = rep;
            snprintf(err_buf, err_cap,
                     "carcara check --strict-parsing REJECTED proof (rc=%d): %.240s", rc, cout);
            return WKY_ALETHE_CARCARA_REJECTED;
        }
        const char *st = cout;
        while (*st && isspace((unsigned char)*st)) st++;
        int is_valid = 0;
        if (!strncmp(st, "valid", 5)) {
            const char *rest = st + 5;
            while (*rest && isspace((unsigned char)*rest)) rest++;
            is_valid = (*rest == '\0');
        }
        if (!is_valid || strstr(cout, "holey") || strstr(cout, "invalid")) {
            if (report_out) *report_out = rep;
            snprintf(err_buf, err_cap,
                     "carcara check --strict-parsing did not return clean 'valid' status: %.240s",
                     cout);
            return WKY_ALETHE_CARCARA_REJECTED;
        }
        rep.carcara_passed = 1;
    } else if (require_carcara) {
        if (report_out) *report_out = rep;
        snprintf(err_buf, err_cap,
                 "carcara binary not found on PATH (required for --require-carcara; fail-closed)");
        return WKY_ALETHE_TOOL_MISSING;
    }

    if (report_out) *report_out = rep;
    return WKY_ALETHE_OK;
}

int run_cmd_capture_dyn_timeout(char *const argv[], unsigned timeout_ms,
                                       char **out_ptr, int *exit_code, int *timed_out) {
    *out_ptr = NULL;
    if (timed_out) *timed_out = 0;
    int fd;
    pid_t pid;
    if (!spawn_capture(argv, &pid, &fd)) return 0;

    int fl = fcntl(fd, F_GETFL, 0);
    if (fl >= 0) fcntl(fd, F_SETFL, fl | O_NONBLOCK);

    size_t cap = 65536, total = 0;
    char *buf = malloc(cap);
    if (!buf) { kill(pid, SIGKILL); close(fd); waitpid(pid, NULL, 0); return 0; }

    struct timespec ts_start;
    clock_gettime(CLOCK_MONOTONIC, &ts_start);
    int did_timeout = 0;
    for (;;) {
        int wait_ms = -1;
        if (timeout_ms > 0) {
            struct timespec now;
            clock_gettime(CLOCK_MONOTONIC, &now);
            int64_t elapsed = (int64_t)(now.tv_sec - ts_start.tv_sec) * 1000LL +
                              (int64_t)(now.tv_nsec - ts_start.tv_nsec) / 1000000LL;
            if (elapsed >= (int64_t)timeout_ms) {
                did_timeout = 1;
                kill(pid, SIGKILL);
                break;
            }
            wait_ms = (int)((int64_t)timeout_ms - elapsed);
        }
        struct pollfd pfd = { .fd = fd, .events = POLLIN | POLLHUP };
        int pr = poll(&pfd, 1, wait_ms);
        if (pr == 0) {
            did_timeout = 1;
            kill(pid, SIGKILL);
            break;
        }
        if (pr < 0) {
            if (errno == EINTR) continue;
            break;
        }
        ssize_t n = read(fd, buf + total, cap - 1 - total);
        if (n > 0) {
            total += (size_t)n;
            if (total + 1 >= cap) {
                cap *= 2;
                char *nb = realloc(buf, cap);
                if (!nb) { kill(pid, SIGKILL); free(buf); close(fd); waitpid(pid, NULL, 0); return 0; }
                buf = nb;
            }
        } else if (n == 0) {
            break;
        } else if (errno != EAGAIN && errno != EINTR) {
            break;
        }
    }
    buf[total] = '\0';
    close(fd);
    int status = 0;
    while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
    if (timed_out) *timed_out = did_timeout;
    if (exit_code) *exit_code = (!did_timeout && WIFEXITED(status)) ? WEXITSTATUS(status) : -1;
    *out_ptr = buf;
    return 1;
}

int run_cmd_capture_dyn(char *const argv[], char **out_ptr, int *exit_code) {
    return run_cmd_capture_dyn_timeout(argv, 0, out_ptr, exit_code, NULL);
}

WkyAletheStatus wky_cvc5_prove_and_check(Arena *arena,
                                         const char *smt_source,
                                         int require_external,
                                         WkyAletheReport *report_out,
                                         char *err_buf, size_t err_cap) {
    if (!tool_on_path("cvc5")) {
        snprintf(err_buf, err_cap,
                 "cvc5 binary not found on PATH (required for certified Alethe proof generation; fail-closed)");
        return WKY_ALETHE_TOOL_MISSING;
    }
    char prob_path[] = "/tmp/wky_prob_XXXXXX";
    char proof_path[] = "/tmp/wky_prf_XXXXXX";
    int fd1 = mkstemp(prob_path);
    int fd2 = mkstemp(proof_path);
    if (fd1 < 0 || fd2 < 0) {
        if (fd1 >= 0) { close(fd1); unlink(prob_path); }
        if (fd2 >= 0) { close(fd2); unlink(proof_path); }
        snprintf(err_buf, err_cap, "failed creating temp files for cvc5");
        return WKY_ALETHE_MALFORMED;
    }
    /* Keep prob_path strictly clean SMT-LIB2 (no set-option/get-proof) so Carcara parses it. */
    FILE *pf = fdopen(fd1, "w");
    if (!pf) {
        close(fd1); close(fd2); unlink(prob_path); unlink(proof_path);
        return WKY_ALETHE_MALFORMED;
    }
    fputs(smt_source, pf);
    fclose(pf);
    close(fd2);

    char *out = NULL;
    int rc = -1;
    char *argv[] = {
        "cvc5", "--tlimit=15000", "--produce-proofs", "--dump-proofs",
        "--proof-format-mode=alethe", "--proof-granularity=dsl-rewrite",
        "--proof-alethe-res-pivots", prob_path, NULL
    };
    int ran = run_cmd_capture_dyn(argv, &out, &rc);
    if (!ran || !out) {
        unlink(prob_path); unlink(proof_path);
        snprintf(err_buf, err_cap, "failed executing cvc5");
        return WKY_ALETHE_CARCARA_REJECTED;
    }
    if (rc == 0 && !strncmp(out, "sat", 3) && (out[3] == '\0' || isspace((unsigned char)out[3]))) {
        free(out);
        unlink(prob_path); unlink(proof_path);
        return WKY_ALETHE_SAT;
    }
    if (rc != 0 || strncmp(out, "unsat", 5) != 0) {
        snprintf(err_buf, err_cap, "cvc5 did not prove unsat (rc=%d): %.240s", rc, out);
        free(out);
        unlink(prob_path); unlink(proof_path);
        return WKY_ALETHE_CARCARA_REJECTED;
    }
    /* Strip leading `unsat\n` line before writing Alethe proof for Carcara. */
    const char *prf_body = strchr(out, '\n');
    prf_body = prf_body ? (prf_body + 1) : (out + 5);
    FILE *wf = fopen(proof_path, "w");
    if (!wf) {
        free(out);
        unlink(prob_path); unlink(proof_path);
        return WKY_ALETHE_MALFORMED;
    }
    fputs(prf_body, wf);
    fclose(wf);
    WkyAletheStatus st = wky_alethe_verify_proof(arena, prob_path, proof_path, prf_body,
                                                 require_external, report_out, err_buf, err_cap);
    free(out);
    unlink(prob_path);
    unlink(proof_path);
    return st;
}

int wky_cpc_find_sig_path(const char *explicit_path, char *out_buf, size_t out_cap) {
    if (explicit_path && *explicit_path) {
        if (access(explicit_path, R_OK) == 0) {
            snprintf(out_buf, out_cap, "%s", explicit_path);
            return 1;
        }
        return 0;
    }
    const char *env_p = getenv("WKY_ETHOS_CPC_SIG");
    if (env_p && *env_p && access(env_p, R_OK) == 0) {
        snprintf(out_buf, out_cap, "%s", env_p);
        return 1;
    }
    /* Resolve relative to ethos binary location on PATH (works from any cwd!). */
    char ethos_bin[1024];
    if (find_tool_on_path("ethos", ethos_bin, sizeof(ethos_bin))) {
        char *sl = strrchr(ethos_bin, '/');
        if (sl) {
            *sl = '\0';
            char cand[1280];
            snprintf(cand, sizeof(cand), "%s/../cvc5/proofs/eo/cpc/Cpc.eo", ethos_bin);
            if (access(cand, R_OK) == 0) { snprintf(out_buf, out_cap, "%s", cand); return 1; }
            snprintf(cand, sizeof(cand), "%s/../cvc5-cpc/proofs/eo/cpc/Cpc.eo", ethos_bin);
            if (access(cand, R_OK) == 0) { snprintf(out_buf, out_cap, "%s", cand); return 1; }
            snprintf(cand, sizeof(cand), "%s/cpc/Cpc.eo", ethos_bin);
            if (access(cand, R_OK) == 0) { snprintf(out_buf, out_cap, "%s", cand); return 1; }
        }
    }
    static const char *const defaults[] = {
        "third_party/cvc5/proofs/eo/cpc/Cpc.eo",
        "third_party/ethos/cvc5-cpc/proofs/eo/cpc/Cpc.eo",
        "/usr/local/share/cvc5/proofs/eo/cpc/Cpc.eo",
        "/opt/homebrew/share/cvc5/proofs/eo/cpc/Cpc.eo",
        NULL
    };
    for (int i = 0; defaults[i]; ++i) {
        if (access(defaults[i], R_OK) == 0) {
            snprintf(out_buf, out_cap, "%s", defaults[i]);
            return 1;
        }
    }
    return 0;
}



static int cpc_hash_file(const char *path, char out_hex[65], char **text_out) {
    FILE *f = fopen(path, "rb");
    if (!f) return 0;
    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return 0; }
    long sz = ftell(f);
    if (sz < 0 || fseek(f, 0, SEEK_SET) != 0) { fclose(f); return 0; }
    char *buf = malloc((size_t)sz + 1);
    if (!buf) { fclose(f); return 0; }
    size_t got = sz ? fread(buf, 1, (size_t)sz, f) : 0;
    fclose(f);
    if (sz && got != (size_t)sz) { free(buf); return 0; }
    buf[sz] = '\0';
    still_sha256_hex((const unsigned char *)buf, (size_t)sz, out_hex);
    if (text_out) *text_out = buf;
    else free(buf);
    return 1;
}

int cpc_walk_file(CpcWalkState *st, const char *path, char *err_buf, size_t err_cap) {
    char real_p[PATH_MAX];
    if (!realpath(path, real_p)) {
        snprintf(err_buf, err_cap, "CPC signature pin FAILED: unreadable include '%s'", path);
        return 0;
    }
    if (strncmp(real_p, st->root_dir, st->root_dir_len) != 0 ||
        real_p[st->root_dir_len] != '/') {
        snprintf(err_buf, err_cap,
                 "CPC signature pin FAILED: include '%s' escapes signature root '%s'",
                 real_p, st->root_dir);
        return 0;
    }
    for (size_t i = 0; i < st->count; ++i) {
        if (!strcmp(st->items[i].real_path, real_p)) return 1;
    }
    if (st->count >= 256) {
        snprintf(err_buf, err_cap, "CPC signature pin FAILED: too many transitive includes (>256)");
        return 0;
    }
    char sha[65];
    char *text = NULL;
    if (!cpc_hash_file(real_p, sha, &text)) {
        snprintf(err_buf, err_cap, "CPC signature pin FAILED: could not read '%s'", real_p);
        return 0;
    }
    CpcFileEntry *e = &st->items[st->count++];
    e->real_path = strdup(real_p);
    e->rel_path = strdup(real_p + st->root_dir_len + 1);
    memcpy(e->sha256, sha, 65);
    if (!e->real_path || !e->rel_path) {
        free(text);
        snprintf(err_buf, err_cap, "CPC signature pin FAILED: out of memory");
        return 0;
    }

    char cur_dir[PATH_MAX];
    snprintf(cur_dir, sizeof(cur_dir), "%s", real_p);
    char *sl = strrchr(cur_dir, '/');
    if (sl) *sl = '\0';

    /* Scan Eunoia `(include "<rel>")` directives while skipping `;` comments and unrelated strings. */
    const char *p = text;
    while (*p) {
        if (*p == ';') {
            while (*p && *p != '\n') p++;
            continue;
        }
        if (*p == '"') {
            p++;
            while (*p && *p != '"') {
                if (*p == '\\' && p[1]) p += 2;
                else p++;
            }
            if (*p == '"') p++;
            continue;
        }
        if (*p == '(') {
            const char *q = p + 1;
            skip_ws_cmt(&q);
            if (!strncmp(q, "include", 7) &&
                (isspace((unsigned char)q[7]) || q[7] == ';' || q[7] == '"')) {
                q += 7;
                skip_ws_cmt(&q);
                if (*q == '"') {
                    q++;
                    char inc[PATH_MAX];
                    size_t il = 0;
                    while (*q && *q != '"') {
                        if (*q == '\\' && q[1]) q++;
                        if (il + 1 < sizeof(inc)) inc[il++] = *q;
                        q++;
                    }
                    inc[il] = '\0';
                    if (*q == '"') q++;
                    skip_ws_cmt(&q);
                    if (*q == ')' && il > 0) {
                        char child[PATH_MAX * 2];
                        if (inc[0] == '/')
                            snprintf(child, sizeof(child), "%s", inc);
                        else
                            snprintf(child, sizeof(child), "%s/%s", cur_dir, inc);
                        if (!cpc_walk_file(st, child, err_buf, err_cap)) {
                            free(text);
                            return 0;
                        }
                        p = q + 1;
                        continue;
                    }
                }
            }
        }
        p++;
    }
    free(text);
    return 1;
}

int cpc_entry_cmp(const void *a, const void *b) {
    const CpcFileEntry *ea = (const CpcFileEntry *)a;
    const CpcFileEntry *eb = (const CpcFileEntry *)b;
    return strcmp(ea->rel_path, eb->rel_path);
}

int check_lockfile_cpc_pin(const char *root_hex, const char *tree_hex,
                                  char *err_buf, size_t err_cap) {
    const char *lp = getenv("WKY_TOOLS_LOCK");
    if (!lp || !*lp) lp = "scripts/verify_tools.lock";
    if (access(lp, R_OK) != 0) return 1;
    FILE *f = fopen(lp, "r");
    if (!f) return 1;
    char line[512];
    int ok = 1;
    while (fgets(line, sizeof(line), f)) {
        const char *k1 = strstr(line, "cpc_sig_sha256");
        const char *k2 = strstr(line, "cpc_tree_sha256");
        if (k1 || k2) {
            const char *q1 = strchr(k1 ? k1 : k2, '"');
            const char *q2 = q1 ? strchr(q1 + 1, '"') : NULL;
            if (q1 && q2 && (size_t)(q2 - q1 - 1) == 64) {
                char pinned[65];
                memcpy(pinned, q1 + 1, 64);
                pinned[64] = '\0';
                const char *actual = k1 ? root_hex : tree_hex;
                if (strcmp(pinned, actual) != 0) {
                    snprintf(err_buf, err_cap,
                             "CPC signature pin FAILED: %s in '%s' does not match runtime digest (lock=%.16s..., actual=%.16s...)",
                             k1 ? "cpc_sig_sha256" : "cpc_tree_sha256",
                             lp, pinned, actual);
                    ok = 0;
                    break;
                }
            }
        }
    }
    fclose(f);
    return ok;
}

