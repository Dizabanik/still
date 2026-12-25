#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#include "still/alethe_carcara.h"
#include "still/driver.h"
#include "still/mir.h"
#include "support/sha256.h"
#include <ctype.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <poll.h>
#include <signal.h>
#include <spawn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

extern char **environ;

static void skip_ws_cmt(const char **p) {
    while (**p) {
        if (isspace((unsigned char)**p)) { (*p)++; continue; }
        if (**p == ';') {
            while (**p && **p != '\n') (*p)++;
            continue;
        }
        break;
    }
}

static int read_atom(Arena *arena, const char **p, char *buf, size_t cap) {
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

static int skip_sexpr(const char **p) {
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
    char *tok = strtok(dup, ":");
    while (tok) {
        char full[1024];
        snprintf(full, sizeof(full), "%s/%s", tok, name);
        if (access(full, X_OK) == 0) {
            if (out_buf && out_cap) snprintf(out_buf, out_cap, "%s", full);
            free(dup);
            return 1;
        }
        tok = strtok(NULL, ":");
    }
    free(dup);
    return 0;
}

static int tool_on_path(const char *name) {
    return find_tool_on_path(name, NULL, 0);
}

static int run_cmd_capture(char *const argv[], char *out, size_t out_cap, int *exit_code) {
    int pipefd[2];
    if (pipe(pipefd) != 0) return 0;
    posix_spawn_file_actions_t fa;
    posix_spawn_file_actions_init(&fa);
    posix_spawn_file_actions_adddup2(&fa, pipefd[1], STDOUT_FILENO);
    posix_spawn_file_actions_adddup2(&fa, pipefd[1], STDERR_FILENO);
    posix_spawn_file_actions_addclose(&fa, pipefd[0]);
    posix_spawn_file_actions_addclose(&fa, pipefd[1]);
    pid_t pid;
    int sr = posix_spawnp(&pid, argv[0], &fa, NULL, argv, environ);
    posix_spawn_file_actions_destroy(&fa);
    close(pipefd[1]);
    if (sr != 0) { close(pipefd[0]); return 0; }
    size_t total = 0;
    ssize_t n;
    while (total + 1 < out_cap && (n = read(pipefd[0], out + total, out_cap - 1 - total)) > 0)
        total += (size_t)n;
    out[total] = '\0';
    close(pipefd[0]);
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

static int run_cmd_capture_dyn_timeout(char *const argv[], unsigned timeout_ms,
                                       char **out_ptr, int *exit_code, int *timed_out) {
    *out_ptr = NULL;
    if (timed_out) *timed_out = 0;
    int pipefd[2];
    if (pipe(pipefd) != 0) return 0;
    posix_spawn_file_actions_t fa;
    posix_spawn_file_actions_init(&fa);
    posix_spawn_file_actions_adddup2(&fa, pipefd[1], STDOUT_FILENO);
    posix_spawn_file_actions_adddup2(&fa, pipefd[1], STDERR_FILENO);
    posix_spawn_file_actions_addclose(&fa, pipefd[0]);
    posix_spawn_file_actions_addclose(&fa, pipefd[1]);
    pid_t pid;
    int sr = posix_spawnp(&pid, argv[0], &fa, NULL, argv, environ);
    posix_spawn_file_actions_destroy(&fa);
    close(pipefd[1]);
    if (sr != 0) { close(pipefd[0]); return 0; }

    int fl = fcntl(pipefd[0], F_GETFL, 0);
    if (fl >= 0) fcntl(pipefd[0], F_SETFL, fl | O_NONBLOCK);

    size_t cap = 65536, total = 0;
    char *buf = malloc(cap);
    if (!buf) { kill(pid, SIGKILL); close(pipefd[0]); waitpid(pid, NULL, 0); return 0; }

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
        struct pollfd pfd = { .fd = pipefd[0], .events = POLLIN | POLLHUP };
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
        ssize_t n = read(pipefd[0], buf + total, cap - 1 - total);
        if (n > 0) {
            total += (size_t)n;
            if (total + 1 >= cap) {
                cap *= 2;
                char *nb = realloc(buf, cap);
                if (!nb) { kill(pid, SIGKILL); free(buf); close(pipefd[0]); waitpid(pid, NULL, 0); return 0; }
                buf = nb;
            }
        } else if (n == 0) {
            break;
        } else if (errno != EAGAIN && errno != EINTR) {
            break;
        }
    }
    buf[total] = '\0';
    close(pipefd[0]);
    int status = 0;
    while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
    if (timed_out) *timed_out = did_timeout;
    if (exit_code) *exit_code = (!did_timeout && WIFEXITED(status)) ? WEXITSTATUS(status) : -1;
    *out_ptr = buf;
    return 1;
}

static int run_cmd_capture_dyn(char *const argv[], char **out_ptr, int *exit_code) {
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

typedef struct {
    char *real_path;
    char *rel_path;
    char sha256[65];
} CpcFileEntry;

typedef struct {
    CpcFileEntry items[256];
    size_t count;
    char root_dir[PATH_MAX];
    size_t root_dir_len;
} CpcWalkState;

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

static int cpc_walk_file(CpcWalkState *st, const char *path, char *err_buf, size_t err_cap) {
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

static int cpc_entry_cmp(const void *a, const void *b) {
    const CpcFileEntry *ea = (const CpcFileEntry *)a;
    const CpcFileEntry *eb = (const CpcFileEntry *)b;
    return strcmp(ea->rel_path, eb->rel_path);
}

static int check_lockfile_cpc_pin(const char *root_hex, const char *tree_hex,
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

static WkyAletheStatus wky_ethos_verify_cpc_tlimit(const char *smt_problem_path,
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

/* =========================================================================
 * Certified CPC Proof Optimizations
 *   1. Dead `declare-const` / 0-ary `define-fun` pruning (equisatisfiable).
 *   2. Zero-TCB antisymmetry equality cuts (Cut + Weakening rule: each
 *      candidate `(= A B)` is independently certified from its 2 ordering
 *      conjuncts by cvc5 CPC + Ethos before being asserted into the query).
 *   3. Exact total-bijection `QF_BV -> QF_LIA/QF_NIA` accelerator (strict
 *      allowlist covering pure BV arithmetic/comparisons/extends/ite;
 *      disable via `WKY_NO_BV_TO_INT=1`; SAT always confirmed on raw QF_BV).
 * ========================================================================= */

typedef enum {
    SCMD_SET_LOGIC = 0,
    SCMD_DECL_CONST,
    SCMD_DEF_FUN0,
    SCMD_ASSERT,
    SCMD_CHECK_SAT,
    SCMD_OTHER
} SmtCmdKind;

typedef struct {
    SmtCmdKind kind;
    const char *start;
    size_t len;
    char name[128];
    const char *sort_start;
    size_t sort_len;
    const char *body_start;
    size_t body_len;
    int keep;
} SmtCmd;

typedef struct {
    SmtCmd *items;
    uint32_t count;
    uint32_t cap;
} SmtCmdVec;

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

static uint64_t monotonic_ms_now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000ULL + (uint64_t)ts.tv_nsec / 1000000ULL;
}

static int parse_smt_top_commands(const char *src, SmtCmdVec *out) {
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

static char *smt_prune_dead_defs(const char *src) {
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

static int parse_sexpr_head_args(const char *s, size_t len,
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

typedef struct {
    int dom; /* 1=bv_u, 2=bv_s, 3=int */
    char lhs[96];
    char rhs[96];
    const char *expr;
    size_t len;
} OrderFact;

typedef struct {
    char lhs[96];
    char rhs[96];
} EqFact;

typedef struct {
    OrderFact *orders;
    uint32_t ocnt, ocap;
    EqFact *eqs;
    uint32_t ecnt, ecap;
} FactSet;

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

static int smt_contains_tok(const char *s, const char *tok) {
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

static int smt_has_expensive_op(const char *s) {
    return smt_contains_tok(s, "bvmul") || smt_contains_tok(s, "bvudiv") ||
           smt_contains_tok(s, "bvurem") || smt_contains_tok(s, "bvsdiv") ||
           smt_contains_tok(s, "bvsrem") || smt_contains_tok(s, "*");
}

static WkyAletheStatus wky_cvc5_cpc_prove_and_check_raw(const char *smt_source,
                                                        const char *cpc_sig_path,
                                                        int require_external,
                                                        unsigned tlimit_ms,
                                                        WkyAletheReport *report_out,
                                                        char *err_buf, size_t err_cap);

static char *smt_add_certified_antisym_cuts(const char *src,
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

/* ---- Exact total-bijection QF_BV -> QF_LIA/QF_NIA translator ---- */

typedef struct {
    int is_bool; /* 1=Bool, 0=BV(width) */
    uint32_t width;
    int is_const;
    unsigned __int128 cval;
    unsigned __int128 max_val;
} B2ISort;

typedef struct {
    char name[128];
    B2ISort sort;
    const char *raw_body;
    size_t raw_body_len;
} B2ISym;

typedef struct {
    B2ISym *syms;
    uint32_t scnt, scap;
    int signed_widths[128];
    int signed_mode; /* 1 = centered [-2^(w-1), 2^(w-1)-1] bijection (pure signed queries) */
    int has_nonlinear;
    int ok;
} B2ICtx;

static void fmt_u128(unsigned __int128 v, char buf[48]) {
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

static unsigned __int128 pow2_u128(uint32_t w) {
    if (w >= 128u) return 0;
    return ((unsigned __int128)1) << w;
}

static unsigned __int128 bv_max_u128(uint32_t w) {
    if (w >= 128u) return ~(unsigned __int128)0;
    return (((unsigned __int128)1) << w) - 1u;
}

static void fmt_pow2(uint32_t w, char buf[48]) {
    if (w == 128u) {
        strcpy(buf, "340282366920938463463374607431768211456");
        return;
    }
    fmt_u128(pow2_u128(w), buf);
}

static void b2i_add_sym_ex(B2ICtx *ctx, const char *name, B2ISort s,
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

static void b2i_add_sym(B2ICtx *ctx, const char *name, B2ISort s) {
    b2i_add_sym_ex(ctx, name, s, NULL, 0);
}

static const B2ISym *b2i_find_sym(const B2ICtx *ctx, const char *name) {
    for (uint32_t i = 0; i < ctx->scnt; ++i)
        if (!strcmp(ctx->syms[i].name, name)) return &ctx->syms[i];
    return NULL;
}

static int b2i_parse_sort(const char *s, size_t len, B2ISort *out) {
    memset(out, 0, sizeof(*out));
    while (len && isspace((unsigned char)*s)) { s++; len--; }
    while (len && isspace((unsigned char)s[len - 1])) len--;
    if (len == 4 && !memcmp(s, "Bool", 4)) {
        out->is_bool = 1;
        return 1;
    }
    char *tmp = malloc(len + 1);
    if (!tmp) return 0;
    memcpy(tmp, s, len); tmp[len] = '\0';
    unsigned long w = 0;
    int ok = (sscanf(tmp, "(_ BitVec %lu)", &w) == 1 && w >= 1ul && w <= 128ul);
    free(tmp);
    if (!ok) return 0;
    out->is_bool = 0;
    out->width = (uint32_t)w;
    out->max_val = bv_max_u128((uint32_t)w);
    return 1;
}

static int b2i_match_ext_call(const char *s, size_t len, int *is_signed_out,
                              unsigned long *k_out, const char **arg_out, size_t *alen_out) {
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
    if (*q != '\0' || op_l >= 96) { free(tmp); return 0; }
    char optxt[96];
    memcpy(optxt, op_s, op_l); optxt[op_l] = '\0';
    unsigned long k = 0;
    int sgn = -1;
    if (sscanf(optxt, "(_ sign_extend %lu)", &k) == 1) sgn = 1;
    else if (sscanf(optxt, "(_ zero_extend %lu)", &k) == 1) sgn = 0;
    if (sgn < 0) { free(tmp); return 0; }
    *is_signed_out = sgn;
    *k_out = k;
    *arg_out = s + 1 + (arg_s - tmp);
    *alen_out = arg_l;
    free(tmp);
    return 1;
}

static int b2i_same_trimmed(const char *a, size_t al, const char *b, size_t bl) {
    while (al && isspace((unsigned char)*a)) { a++; al--; }
    while (al && isspace((unsigned char)a[al - 1])) al--;
    while (bl && isspace((unsigned char)*b)) { b++; bl--; }
    while (bl && isspace((unsigned char)b[bl - 1])) bl--;
    return al == bl && !memcmp(a, b, al);
}

static char *b2i_tr_expr(B2ICtx *ctx, const char *s, size_t len, int depth, B2ISort *sort_out);

/* Match exact canonical BV mul-no-overflow check:
 *   (= (bvmul ((_ {sign,zero}_extend W) A) ((_ {sign,zero}_extend W) B))
 *      ((_ {sign,zero}_extend W) (bvmul A B)))   [or alias / swapped]
 * and emit exact non-wrapping Int range predicate. */
static char *b2i_try_mul_no_ovf(B2ICtx *ctx, const char *lhs, size_t llen,
                                const char *rhs, size_t rlen, int depth, B2ISort *sort_out) {
    for (int side = 0; side < 2; ++side) {
        const char *m_expr = side ? rhs : lhs; size_t m_len = side ? rlen : llen;
        const char *e_expr = side ? lhs : rhs; size_t e_len = side ? llen : rlen;
        char mh[32];
        const char *ma0 = NULL, *ma1 = NULL; size_t ml0 = 0, ml1 = 0; int mna = 0;
        if (!parse_sexpr_head_args(m_expr, m_len, mh, sizeof(mh), &ma0, &ml0, &ma1, &ml1, &mna) ||
            mna != 2 || strcmp(mh, "bvmul"))
            continue;
        int s0 = 0, s1 = 0, se = 0;
        unsigned long k0 = 0, k1 = 0, ke = 0;
        const char *a0 = NULL, *a1 = NULL, *ae = NULL; size_t al0 = 0, al1 = 0, ale = 0;
        if (!b2i_match_ext_call(ma0, ml0, &s0, &k0, &a0, &al0) ||
            !b2i_match_ext_call(ma1, ml1, &s1, &k1, &a1, &al1) ||
            !b2i_match_ext_call(e_expr, e_len, &se, &ke, &ae, &ale))
            continue;
        if (s0 != s1 || s0 != se || k0 != k1 || k0 != ke || k0 < 1ul || k0 > 64ul)
            continue;
        /* Follow 0-ary define-fun alias on `ae` (e.g. `_t0 = (bvmul A B)`). */
        const char *c_expr = ae; size_t c_len = ale;
        for (int ad = 0; ad < 4; ++ad) {
            while (c_len && isspace((unsigned char)*c_expr)) { c_expr++; c_len--; }
            while (c_len && isspace((unsigned char)c_expr[c_len - 1])) c_len--;
            if (c_len == 0 || c_len >= 128 || c_expr[0] == '(') break;
            char aname[128]; memcpy(aname, c_expr, c_len); aname[c_len] = '\0';
            const B2ISym *sym = b2i_find_sym(ctx, aname);
            if (!sym || !sym->raw_body) break;
            c_expr = sym->raw_body; c_len = sym->raw_body_len;
        }
        char ch[32];
        const char *ca0 = NULL, *ca1 = NULL; size_t cl0 = 0, cl1 = 0; int cna = 0;
        if (!parse_sexpr_head_args(c_expr, c_len, ch, sizeof(ch), &ca0, &cl0, &ca1, &cl1, &cna) ||
            cna != 2 || strcmp(ch, "bvmul"))
            continue;
        int match = (b2i_same_trimmed(a0, al0, ca0, cl0) && b2i_same_trimmed(a1, al1, ca1, cl1)) ||
                    (b2i_same_trimmed(a0, al0, ca1, cl1) && b2i_same_trimmed(a1, al1, ca0, cl0));
        if (!match) continue;
        B2ISort sa, sb;
        char *ta = b2i_tr_expr(ctx, a0, al0, depth + 1, &sa);
        char *tb = b2i_tr_expr(ctx, a1, al1, depth + 1, &sb);
        if (!ta || !tb || !ctx->ok) {
            free(ta); free(tb);
            ctx->ok = 0;
            return NULL;
        }
        if (sa.is_bool || sb.is_bool || sa.width != sb.width || sa.width != k0) {
            free(ta); free(tb);
            return NULL;
        }
        uint32_t w = sa.width;
        if (!sa.is_const && !sb.is_const) ctx->has_nonlinear = 1;
        char *out = NULL; size_t osz = 0;
        FILE *f = open_memstream(&out, &osz);
        if (!f) { free(ta); free(tb); ctx->ok = 0; return NULL; }
        if (se) {
            char hb[48]; fmt_pow2(w - 1u, hb);
            if (ctx->signed_mode) {
                fprintf(f, "(and (<= (- 0 %s) (* %s %s)) (< (* %s %s) %s))",
                        hb, ta, tb, ta, tb, hb);
            } else {
                ctx->signed_widths[w] = 1;
                fprintf(f, "(and (<= (- 0 %s) (* (_wky_s%u %s) (_wky_s%u %s))) (< (* (_wky_s%u %s) (_wky_s%u %s)) %s))",
                        hb, w, ta, w, tb, w, ta, w, tb, hb);
            }
        } else {
            char mb[48]; fmt_pow2(w, mb);
            fprintf(f, "(< (* %s %s) %s)", ta, tb, mb);
        }
        fclose(f);
        free(ta); free(tb);
        *sort_out = (B2ISort){ .is_bool = 1 };
        return out;
    }
    return NULL;
}

static char *b2i_fmt_const(const B2ICtx *ctx, unsigned __int128 v, uint32_t w) {
    char nbuf[48];
    if (ctx->signed_mode && w >= 1u && w <= 128u) {
        unsigned __int128 half = pow2_u128(w - 1u);
        if (v >= half) {
            unsigned __int128 mag = (w == 128u) ? ((~v) + 1u) : (pow2_u128(w) - v);
            fmt_u128(mag, nbuf);
            char *out = malloc(strlen(nbuf) + 8);
            if (!out) return NULL;
            sprintf(out, "(- %s)", nbuf);
            return out;
        }
    }
    fmt_u128(v, nbuf);
    return strdup(nbuf);
}

static char *b2i_tr_expr(B2ICtx *ctx, const char *s, size_t len, int depth, B2ISort *sort_out) {
    if (!ctx->ok || depth > 64) { ctx->ok = 0; return NULL; }
    while (len && isspace((unsigned char)*s)) { s++; len--; }
    while (len && isspace((unsigned char)s[len - 1])) len--;
    if (len == 0) { ctx->ok = 0; return NULL; }

    if (s[0] != '(') {
        char atom[128];
        if (len >= sizeof(atom)) { ctx->ok = 0; return NULL; }
        memcpy(atom, s, len); atom[len] = '\0';
        if (!strcmp(atom, "true") || !strcmp(atom, "false")) {
            *sort_out = (B2ISort){ .is_bool = 1, .is_const = 1, .cval = (!strcmp(atom, "true") ? 1u : 0u) };
            return strdup(atom);
        }
        if (!strncmp(atom, "#x", 2) && len > 2 && (len - 2) * 4u <= 127u) {
            unsigned __int128 v = 0;
            for (size_t i = 2; i < len; ++i) {
                char ch = atom[i];
                unsigned d = (ch >= '0' && ch <= '9') ? (unsigned)(ch - '0') :
                             (ch >= 'a' && ch <= 'f') ? (unsigned)(ch - 'a' + 10) :
                             (ch >= 'A' && ch <= 'F') ? (unsigned)(ch - 'A' + 10) : 99u;
                if (d == 99u) { ctx->ok = 0; return NULL; }
                v = (v << 4) | d;
            }
            uint32_t cw = (uint32_t)((len - 2) * 4u);
            *sort_out = (B2ISort){ .is_bool = 0, .width = cw, .is_const = 1, .cval = v, .max_val = v };
            return b2i_fmt_const(ctx, v, cw);
        }
        if (!strncmp(atom, "#b", 2) && len > 2 && (len - 2) <= 127u) {
            unsigned __int128 v = 0;
            for (size_t i = 2; i < len; ++i) {
                if (atom[i] != '0' && atom[i] != '1') { ctx->ok = 0; return NULL; }
                v = (v << 1) | (unsigned)(atom[i] - '0');
            }
            uint32_t cw = (uint32_t)(len - 2);
            *sort_out = (B2ISort){ .is_bool = 0, .width = cw, .is_const = 1, .cval = v, .max_val = v };
            return b2i_fmt_const(ctx, v, cw);
        }
        const B2ISym *sym = b2i_find_sym(ctx, atom);
        if (!sym) { ctx->ok = 0; return NULL; }
        *sort_out = sym->sort;
        sort_out->is_const = 0;
        return strdup(atom);
    }

    char *buf = malloc(len + 1);
    if (!buf) { ctx->ok = 0; return NULL; }
    memcpy(buf, s + 1, len - 2);
    buf[len - 2] = '\0';
    const char *q = buf;
    skip_ws_cmt(&q);
    if (*q == '\0') { free(buf); ctx->ok = 0; return NULL; }

    /* Handle indexed operator `(_ bvN W)` / `((_ zero_extend K) e)` / `((_ sign_extend K) e)`. */
    if (*q == '(') {
        const char *op_s = q;
        if (!skip_sexpr(&q)) { free(buf); ctx->ok = 0; return NULL; }
        size_t op_l = (size_t)(q - op_s);
        skip_ws_cmt(&q);
        const char *arg_s = q;
        if (!skip_sexpr(&q)) { free(buf); ctx->ok = 0; return NULL; }
        size_t arg_l = (size_t)(q - arg_s);
        skip_ws_cmt(&q);
        if (*q != '\0') { free(buf); ctx->ok = 0; return NULL; }

        char optxt[96];
        if (op_l >= sizeof(optxt)) { free(buf); ctx->ok = 0; return NULL; }
        memcpy(optxt, op_s, op_l); optxt[op_l] = '\0';
        unsigned long k = 0, hi = 0, lo = 0;
        int is_zext = (sscanf(optxt, "(_ zero_extend %lu)", &k) == 1);
        int is_sext = (!is_zext && sscanf(optxt, "(_ sign_extend %lu)", &k) == 1);
        int is_ext = (!is_zext && !is_sext && sscanf(optxt, "(_ extract %lu %lu)", &hi, &lo) == 2);
        if (!is_zext && !is_sext && !is_ext) { free(buf); ctx->ok = 0; return NULL; }
        B2ISort as;
        char *ae = b2i_tr_expr(ctx, arg_s, arg_l, depth + 1, &as);
        free(buf);
        if (!ae || as.is_bool || as.width == 0) {
            free(ae); ctx->ok = 0; return NULL;
        }
        if (is_ext) {
            if (lo > hi || hi >= as.width) { free(ae); ctx->ok = 0; return NULL; }
            uint32_t nw = (uint32_t)(hi - lo + 1ul);
            *sort_out = (B2ISort){ .is_bool = 0, .width = nw, .is_const = 0, .max_val = bv_max_u128(nw) };
            if (lo == 0 && hi == as.width - 1u) {
                sort_out->max_val = as.max_val;
                return ae;
            }
            char *out = NULL; size_t osz = 0;
            FILE *f = open_memstream(&out, &osz);
            if (!f) { free(ae); ctx->ok = 0; return NULL; }
            if (hi == as.width - 1u) {
                char lb[48]; fmt_pow2((uint32_t)lo, lb);
                fprintf(f, "(div %s %s)", ae, lb);
            } else if (lo == 0) {
                char mb[48]; fmt_pow2(nw, mb);
                fprintf(f, "(mod %s %s)", ae, mb);
            } else {
                char lb[48], mb[48];
                fmt_pow2((uint32_t)lo, lb);
                fmt_pow2(nw, mb);
                fprintf(f, "(mod (div %s %s) %s)", ae, lb, mb);
            }
            fclose(f);
            free(ae);
            return out;
        }
        if (as.width + k > 128u) {
            free(ae); ctx->ok = 0; return NULL;
        }
        uint32_t nw = as.width + (uint32_t)k;
        if (is_zext || k == 0 || (is_sext && ctx->signed_mode)) {
            *sort_out = (B2ISort){ .is_bool = 0, .width = nw, .is_const = 0, .max_val = (is_sext ? bv_max_u128(nw) : as.max_val) };
            return ae;
        }
        if (as.width >= 128u) { free(ae); ctx->ok = 0; return NULL; }
        ctx->signed_widths[as.width] = 1;
        char mbuf[48]; fmt_pow2(nw, mbuf);
        char *out = NULL; size_t osz = 0;
        FILE *f = open_memstream(&out, &osz);
        if (!f) { free(ae); ctx->ok = 0; return NULL; }
        fprintf(f, "(mod (_wky_s%u %s) %s)", as.width, ae, mbuf);
        fclose(f);
        free(ae);
        *sort_out = (B2ISort){ .is_bool = 0, .width = nw, .is_const = 0, .max_val = bv_max_u128(nw) };
        return out;
    }

    char head[64];
    if (!read_atom(NULL, &q, head, sizeof(head))) { free(buf); ctx->ok = 0; return NULL; }
    if (!strcmp(head, "_")) {
        char op[64], n1[64];
        if (!read_atom(NULL, &q, op, sizeof(op)) ||
            !read_atom(NULL, &q, n1, sizeof(n1))) {
            free(buf); ctx->ok = 0; return NULL;
        }
        skip_ws_cmt(&q);
        if (*q != '\0' || strncmp(op, "bv", 2) != 0 || op[2] == '\0') { free(buf); ctx->ok = 0; return NULL; }
        char *endp = NULL;
        unsigned long w = strtoul(n1, &endp, 10);
        if (!endp || *endp != '\0' || w < 1ul || w > 127ul) { free(buf); ctx->ok = 0; return NULL; }
        unsigned __int128 v = 0;
        unsigned __int128 max_u128 = ~(unsigned __int128)0;
        for (const char *d = op + 2; *d; ++d) {
            if (!isdigit((unsigned char)*d)) { free(buf); ctx->ok = 0; return NULL; }
            unsigned dig = (unsigned)(*d - '0');
            if (v > (max_u128 - dig) / 10u) { free(buf); ctx->ok = 0; return NULL; }
            v = v * 10u + dig;
        }
        if (w < 128u && v >= pow2_u128((uint32_t)w)) { free(buf); ctx->ok = 0; return NULL; }
        free(buf);
        *sort_out = (B2ISort){ .is_bool = 0, .width = (uint32_t)w, .is_const = 1, .cval = v, .max_val = v };
        return b2i_fmt_const(ctx, v, (uint32_t)w);
    }

    /* Collect arguments. */
    const char *asts[64];
    size_t alens[64];
    int na = 0;
    for (;;) {
        skip_ws_cmt(&q);
        if (!*q) break;
        if (na >= 64) { free(buf); ctx->ok = 0; return NULL; }
        asts[na] = q;
        if (!skip_sexpr(&q)) { free(buf); ctx->ok = 0; return NULL; }
        alens[na] = (size_t)(q - asts[na]);
        na++;
    }
    if (!strcmp(head, "=") && na == 2) {
        char *mopt = b2i_try_mul_no_ovf(ctx, asts[0], alens[0], asts[1], alens[1], depth, sort_out);
        if (mopt) {
            free(buf);
            return mopt;
        }
        if (!ctx->ok) { free(buf); return NULL; }
    }
    char *aes[64] = {0};
    B2ISort ass[64];
    for (int i = 0; i < na; ++i) {
        aes[i] = b2i_tr_expr(ctx, asts[i], alens[i], depth + 1, &ass[i]);
        if (!aes[i] || !ctx->ok) {
            for (int j = 0; j <= i; ++j) free(aes[j]);
            free(buf); ctx->ok = 0; return NULL;
        }
    }
    free(buf);

    char *out = NULL; size_t osz = 0;
    FILE *f = open_memstream(&out, &osz);
    if (!f) {
        for (int i = 0; i < na; ++i) free(aes[i]);
        ctx->ok = 0; return NULL;
    }

    int ok = 0;
    if ((!strcmp(head, "not") && na == 1 && ass[0].is_bool) ||
        ((!strcmp(head, "and") || !strcmp(head, "or") || !strcmp(head, "=>") || !strcmp(head, "xor")) && na >= 1)) {
        ok = 1;
        for (int i = 0; i < na; ++i) if (!ass[i].is_bool) ok = 0;
        if (ok) {
            fprintf(f, "(%s", head);
            for (int i = 0; i < na; ++i) fprintf(f, " %s", aes[i]);
            fputc(')', f);
            *sort_out = (B2ISort){ .is_bool = 1 };
        }
    } else if (!strcmp(head, "ite") && na == 3 && ass[0].is_bool &&
               ass[1].is_bool == ass[2].is_bool && ass[1].width == ass[2].width) {
        fprintf(f, "(ite %s %s %s)", aes[0], aes[1], aes[2]);
        unsigned __int128 mv = ass[1].max_val > ass[2].max_val ? ass[1].max_val : ass[2].max_val;
        *sort_out = (B2ISort){ .is_bool = ass[1].is_bool, .width = ass[1].width, .max_val = mv };
        ok = 1;
    } else if ((!strcmp(head, "=") || !strcmp(head, "distinct")) && na >= 2) {
        ok = 1;
        for (int i = 1; i < na; ++i)
            if (ass[i].is_bool != ass[0].is_bool || ass[i].width != ass[0].width) ok = 0;
        if (ok) {
            fprintf(f, "(%s", head);
            for (int i = 0; i < na; ++i) fprintf(f, " %s", aes[i]);
            fputc(')', f);
            *sort_out = (B2ISort){ .is_bool = 1 };
        }
    } else if (na == 2 && !ass[0].is_bool && !ass[1].is_bool && ass[0].width == ass[1].width) {
        uint32_t w = ass[0].width;
        const char *uop = !strcmp(head, "bvult") ? "<" : !strcmp(head, "bvule") ? "<=" :
                          !strcmp(head, "bvugt") ? ">" : !strcmp(head, "bvuge") ? ">=" : NULL;
        const char *sop = !strcmp(head, "bvslt") ? "<" : !strcmp(head, "bvsle") ? "<=" :
                          !strcmp(head, "bvsgt") ? ">" : !strcmp(head, "bvsge") ? ">=" : NULL;
        if (uop) {
            fprintf(f, "(%s %s %s)", uop, aes[0], aes[1]);
            *sort_out = (B2ISort){ .is_bool = 1 };
            ok = 1;
        } else if (sop && w < 128u) {
            if (ctx->signed_mode) {
                fprintf(f, "(%s %s %s)", sop, aes[0], aes[1]);
            } else {
                ctx->signed_widths[w] = 1;
                fprintf(f, "(%s (_wky_s%u %s) (_wky_s%u %s))", sop, w, aes[0], w, aes[1]);
            }
            *sort_out = (B2ISort){ .is_bool = 1 };
            ok = 1;
        } else if (!strcmp(head, "bvadd") || !strcmp(head, "bvsub") || !strcmp(head, "bvmul")) {
            char mbuf[48]; fmt_pow2(w, mbuf);
            const char *iop = !strcmp(head, "bvadd") ? "+" : !strcmp(head, "bvsub") ? "-" : "*";
            if (ctx->signed_mode) {
                char hb[48]; fmt_pow2(w - 1u, hb);
                if (!strcmp(head, "bvmul") && !ass[0].is_const && !ass[1].is_const)
                    ctx->has_nonlinear = 1;
                fprintf(f, "(- (mod (+ (%s %s %s) %s) %s) %s)", iop, aes[0], aes[1], hb, mbuf, hb);
                *sort_out = (B2ISort){ .is_bool = 0, .width = w, .max_val = bv_max_u128(w) };
                ok = 1;
            } else {
                unsigned __int128 max_w = bv_max_u128(w);
                int no_wrap = 0;
                unsigned __int128 out_max = max_w;
                if (!strcmp(head, "bvadd") && ass[0].max_val <= max_w - ass[1].max_val) {
                    no_wrap = 1;
                    out_max = ass[0].max_val + ass[1].max_val;
                } else if (!strcmp(head, "bvmul")) {
                    if (!ass[0].is_const && !ass[1].is_const) ctx->has_nonlinear = 1;
                    if (ass[0].max_val == 0 || ass[1].max_val == 0) {
                        no_wrap = 1; out_max = 0;
                    } else if (ass[0].max_val <= max_w / ass[1].max_val) {
                        no_wrap = 1; out_max = ass[0].max_val * ass[1].max_val;
                    }
                }
                if (no_wrap) fprintf(f, "(%s %s %s)", iop, aes[0], aes[1]);
                else fprintf(f, "(mod (%s %s %s) %s)", iop, aes[0], aes[1], mbuf);
                *sort_out = (B2ISort){ .is_bool = 0, .width = w, .max_val = out_max };
                ok = 1;
            }
        } else if (!strcmp(head, "bvudiv")) {
            if (!ass[1].is_const) ctx->has_nonlinear = 1;
            if (ass[1].is_const && ass[1].cval > 0) {
                fprintf(f, "(div %s %s)", aes[0], aes[1]);
                *sort_out = (B2ISort){ .is_bool = 0, .width = w, .max_val = ass[0].max_val / ass[1].cval };
            } else {
                char maxb[48]; fmt_u128(bv_max_u128(w), maxb);
                fprintf(f, "(ite (= %s 0) %s (div %s %s))", aes[1], maxb, aes[0], aes[1]);
                *sort_out = (B2ISort){ .is_bool = 0, .width = w, .max_val = bv_max_u128(w) };
            }
            ok = 1;
        } else if (!strcmp(head, "bvurem")) {
            if (!ass[1].is_const) ctx->has_nonlinear = 1;
            if (ass[1].is_const && ass[1].cval > 0) {
                fprintf(f, "(mod %s %s)", aes[0], aes[1]);
                unsigned __int128 mv = ass[0].max_val < ass[1].cval - 1u ? ass[0].max_val : ass[1].cval - 1u;
                *sort_out = (B2ISort){ .is_bool = 0, .width = w, .max_val = mv };
            } else {
                fprintf(f, "(ite (= %s 0) %s (mod %s %s))", aes[1], aes[0], aes[0], aes[1]);
                *sort_out = (B2ISort){ .is_bool = 0, .width = w, .max_val = ass[0].max_val };
            }
            ok = 1;
        }
    } else if (na == 1 && !ass[0].is_bool && !strcmp(head, "bvneg")) {
        char mbuf[48]; fmt_pow2(ass[0].width, mbuf);
        if (ctx->signed_mode) {
            char hb[48]; fmt_pow2(ass[0].width - 1u, hb);
            fprintf(f, "(- (mod (+ (- 0 %s) %s) %s) %s)", aes[0], hb, mbuf, hb);
        } else {
            fprintf(f, "(mod (- 0 %s) %s)", aes[0], mbuf);
        }
        *sort_out = (B2ISort){ .is_bool = 0, .width = ass[0].width, .max_val = bv_max_u128(ass[0].width) };
        ok = 1;
    }

    for (int i = 0; i < na; ++i) free(aes[i]);
    fclose(f);
    if (!ok) { free(out); ctx->ok = 0; return NULL; }
    return out;
}

static char *smt_bv_to_int_exact(const char *src) {
    if (strstr(src, "_wky_")) return NULL;
    SmtCmdVec cmds;
    if (!parse_smt_top_commands(src, &cmds) || cmds.count == 0) {
        free(cmds.items);
        return NULL;
    }
    B2ICtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.ok = 1;
    int has_sgn = smt_contains_tok(src, "bvslt") || smt_contains_tok(src, "bvsle") ||
                  smt_contains_tok(src, "bvsgt") || smt_contains_tok(src, "bvsge") ||
                  smt_contains_tok(src, "sign_extend");
    int has_uns = smt_contains_tok(src, "bvult") || smt_contains_tok(src, "bvule") ||
                  smt_contains_tok(src, "bvugt") || smt_contains_tok(src, "bvuge") ||
                  smt_contains_tok(src, "bvudiv") || smt_contains_tok(src, "bvurem") ||
                  smt_contains_tok(src, "zero_extend") || smt_contains_tok(src, "extract");
    ctx.signed_mode = (has_sgn && !has_uns) ? 1 : 0;
    int is_qfbv = 0;

    char *body = NULL; size_t bsz = 0;
    FILE *bf = open_memstream(&body, &bsz);
    if (!bf) { free(cmds.items); return NULL; }

    for (uint32_t i = 0; i < cmds.count && ctx.ok; ++i) {
        SmtCmd *c = &cmds.items[i];
        if (c->kind == SCMD_SET_LOGIC) {
            if (!strcmp(c->name, "QF_BV")) is_qfbv = 1;
            else { ctx.ok = 0; break; }
        } else if (c->kind == SCMD_DECL_CONST) {
            B2ISort s;
            if (!b2i_parse_sort(c->sort_start, c->sort_len, &s)) { ctx.ok = 0; break; }
            b2i_add_sym(&ctx, c->name, s);
            if (!ctx.ok) break;
            if (s.is_bool) {
                fprintf(bf, "(declare-const %s Bool)\n", c->name);
            } else {
                fprintf(bf, "(declare-const %s Int)\n", c->name);
                if (ctx.signed_mode) {
                    char hb[48]; fmt_pow2(s.width - 1u, hb);
                    fprintf(bf, "(assert (and (<= (- 0 %s) %s) (< %s %s)))\n", hb, c->name, c->name, hb);
                } else {
                    char mbuf[48]; fmt_pow2(s.width, mbuf);
                    fprintf(bf, "(assert (and (<= 0 %s) (< %s %s)))\n", c->name, c->name, mbuf);
                }
            }
        } else if (c->kind == SCMD_DEF_FUN0) {
            B2ISort s, bs;
            if (!b2i_parse_sort(c->sort_start, c->sort_len, &s)) { ctx.ok = 0; break; }
            char *tr = b2i_tr_expr(&ctx, c->body_start, c->body_len, 0, &bs);
            if (!tr || !ctx.ok || bs.is_bool != s.is_bool || bs.width != s.width) {
                free(tr); ctx.ok = 0; break;
            }
            fprintf(bf, "(define-fun %s () %s %s)\n", c->name, s.is_bool ? "Bool" : "Int", tr);
            free(tr);
            if (!s.is_bool) s.max_val = bs.max_val;
            b2i_add_sym_ex(&ctx, c->name, s, c->body_start, c->body_len);
        } else if (c->kind == SCMD_ASSERT) {
            B2ISort bs;
            char *tr = b2i_tr_expr(&ctx, c->body_start, c->body_len, 0, &bs);
            if (!tr || !ctx.ok || !bs.is_bool) { free(tr); ctx.ok = 0; break; }
            fprintf(bf, "(assert %s)\n", tr);
            free(tr);
        } else if (c->kind == SCMD_CHECK_SAT) {
            fputs("(check-sat)\n", bf);
        } else {
            ctx.ok = 0; break;
        }
    }
    fclose(bf);
    free(cmds.items);
    free(ctx.syms);
    if (!ctx.ok || !is_qfbv || bsz > 262144u) {
        free(body);
        return NULL;
    }

    char *out = NULL; size_t osz = 0;
    FILE *of = open_memstream(&out, &osz);
    if (!of) { free(body); return NULL; }
    fprintf(of, "(set-logic %s)\n", ctx.has_nonlinear ? "QF_NIA" : "QF_LIA");
    for (uint32_t w = 1; w <= 127; ++w) {
        if (!ctx.signed_widths[w]) continue;
        char hb[48], mb[48];
        fmt_u128(pow2_u128(w - 1u), hb);
        fmt_u128(pow2_u128(w), mb);
        fprintf(of, "(define-fun _wky_s%u ((x Int)) Int (ite (< x %s) x (- x %s)))\n", w, hb, mb);
    }
    fputs(body, of);
    fclose(of);
    free(body);
    return out;
}

static WkyAletheStatus wky_cvc5_cpc_prove_and_check_raw(const char *smt_source,
                                                        const char *cpc_sig_path,
                                                        int require_external,
                                                        unsigned tlimit_ms,
                                                        WkyAletheReport *report_out,
                                                        char *err_buf, size_t err_cap) {
    char prob_path[] = "/tmp/wky_cpc_prob_XXXXXX";
    char proof_base[] = "/tmp/wky_cpc_prf_XXXXXX";
    int fd1 = mkstemp(prob_path);
    int fd2 = mkstemp(proof_base);
    if (fd1 < 0 || fd2 < 0) {
        if (fd1 >= 0) { close(fd1); unlink(prob_path); }
        if (fd2 >= 0) { close(fd2); unlink(proof_base); }
        snprintf(err_buf, err_cap, "failed creating temp files for cvc5 CPC");
        return WKY_ALETHE_MALFORMED;
    }
    close(fd2);
    unlink(proof_base);
    /* Ethos forbids `.eo` extension on proofs; use `.cpc`. */
    char proof_path[128];
    snprintf(proof_path, sizeof(proof_path), "%s.cpc", proof_base);

    FILE *pf = fdopen(fd1, "w");
    if (!pf) {
        close(fd1); unlink(prob_path);
        return WKY_ALETHE_MALFORMED;
    }
    fputs(smt_source, pf);
    fclose(pf);

    char tlimit_arg[32];
    snprintf(tlimit_arg, sizeof(tlimit_arg), "--tlimit=%u", tlimit_ms);

    char *out = NULL;
    int rc = -1;
    char *argv[] = {
        "cvc5", tlimit_arg, "--produce-proofs", "--dump-proofs",
        "--proof-format-mode=cpc", "--proof-granularity=dsl-rewrite",
        "--proof-print-reference", prob_path, NULL
    };
    int ran = run_cmd_capture_dyn(argv, &out, &rc);
    if (!ran || !out) {
        unlink(prob_path);
        snprintf(err_buf, err_cap, "failed executing cvc5 (CPC mode)");
        return WKY_ALETHE_CARCARA_REJECTED;
    }
    if (rc == 0 && !strncmp(out, "sat", 3) && (out[3] == '\0' || isspace((unsigned char)out[3]))) {
        free(out);
        unlink(prob_path);
        return WKY_ALETHE_SAT;
    }
    if (rc != 0 || strncmp(out, "unsat", 5) != 0) {
        if (strstr(out, "timeout") || strstr(out, "unknown") || rc < 0) {
            snprintf(err_buf, err_cap,
                     "cvc5 CPC timed out (--tlimit=%u ms) under --strict-cert (fail-closed; simplify wide BV div/mul or route via @proof_shard(lean)): %.180s",
                     tlimit_ms, out);
        } else {
            snprintf(err_buf, err_cap, "cvc5 CPC did not prove unsat (rc=%d): %.240s", rc, out);
        }
        free(out);
        unlink(prob_path);
        return WKY_ALETHE_CARCARA_REJECTED;
    }
    /* Strip leading `unsat\n` and cvc5's outer `(` ... `)` wrapper around CPC commands. */
    const char *body = strchr(out, '\n');
    body = body ? (body + 1) : (out + 5);
    while (*body && isspace((unsigned char)*body)) body++;
    size_t blen = strlen(body);
    while (blen > 0 && isspace((unsigned char)body[blen - 1])) blen--;
    if (blen >= 2 && body[0] == '(' && body[blen - 1] == ')') {
        body++;
        blen -= 2;
    }
    FILE *wf = fopen(proof_path, "w");
    if (!wf) {
        free(out);
        unlink(prob_path);
        return WKY_ALETHE_MALFORMED;
    }
    if (blen) fwrite(body, 1, blen, wf);
    fputc('\n', wf);
    fclose(wf);
    free(out);

    WkyAletheStatus st = wky_ethos_verify_cpc_tlimit(prob_path, proof_path, cpc_sig_path,
                                                     require_external, tlimit_ms,
                                                     report_out, err_buf, err_cap);
    unlink(prob_path);
    unlink(proof_path);
    return st;
}

WkyAletheStatus wky_cvc5_cpc_prove_and_check(Arena *arena,
                                             const char *smt_source,
                                             const char *cpc_sig_path,
                                             int require_external,
                                             WkyAletheReport *report_out,
                                             char *err_buf, size_t err_cap) {
    (void)arena;
    if (!tool_on_path("cvc5")) {
        snprintf(err_buf, err_cap,
                 "cvc5 binary not found on PATH (required for certified CPC proof generation; fail-closed)");
        return WKY_ALETHE_TOOL_MISSING;
    }
    if (require_external && !tool_on_path("ethos")) {
        snprintf(err_buf, err_cap,
                 "ethos binary not found on PATH (required for certified CPC proof checking; fail-closed)");
        return WKY_ALETHE_TOOL_MISSING;
    }
    unsigned tlimit_ms = 15000u;
    const char *tl_env = getenv("WKY_CVC5_TLIMIT_MS");
    if (tl_env && *tl_env) {
        unsigned long v = strtoul(tl_env, NULL, 10);
        if (v >= 10 && v <= 120000) tlimit_ms = (unsigned)v;
    }
    uint64_t deadline_ms = monotonic_ms_now() + tlimit_ms;

    /* 1. Prune unreferenced declare-const / 0-ary define-fun commands (equisatisfiable). */
    char *pruned = smt_prune_dead_defs(smt_source);
    const char *work = pruned ? pruned : smt_source;

    /* 2. Exact total-bijection QF_BV -> QF_LIA/QF_NIA accelerator (unless disabled). */
    const char *no_b2i = getenv("WKY_NO_BV_TO_INT");
    int allow_b2i = !(no_b2i && no_b2i[0] == '1');
    int has_exp = smt_has_expensive_op(work);
    int use_b2i = (allow_b2i && tlimit_ms >= 500u &&
                   (has_exp || (strlen(work) >= 1200u &&
                                (smt_contains_tok(work, "bvadd") ||
                                 smt_contains_tok(work, "bvsub") ||
                                 smt_contains_tok(work, "bvneg")))));
    if (use_b2i) {
        char *int_smt = smt_bv_to_int_exact(work);
        if (int_smt) {
            char *int_cut = NULL;
            if (smt_contains_tok(int_smt, "QF_NIA")) {
                int_cut = smt_add_certified_antisym_cuts(int_smt, cpc_sig_path,
                                                         require_external, deadline_ms);
            }
            const char *iq = int_cut ? int_cut : int_smt;
            uint64_t now = monotonic_ms_now();
            if (now < deadline_ms) {
                unsigned rem = (unsigned)(deadline_ms - now);
                if (rem < 10u) rem = 10u;
                char ierr[512] = "";
                WkyAletheStatus ist = wky_cvc5_cpc_prove_and_check_raw(iq, cpc_sig_path,
                                                                       require_external, rem,
                                                                       report_out, ierr, sizeof(ierr));
                free(int_cut);
                free(int_smt);
                if (ist == WKY_ALETHE_OK || ist == WKY_ALETHE_TOOL_MISSING) {
                    if (ist != WKY_ALETHE_OK) snprintf(err_buf, err_cap, "%s", ierr);
                    free(pruned);
                    return ist;
                }
                /* On SAT or error, fall through to raw QF_BV for exact verification. */
            } else {
                free(int_cut);
                free(int_smt);
            }
        }
    }

    /* 3. Zero-TCB certified antisymmetry equality cuts on raw query (e.g. QF_BV / QF_NIA). */
    char *cut_smt = NULL;
    if (tlimit_ms >= 500u && has_exp) {
        cut_smt = smt_add_certified_antisym_cuts(work, cpc_sig_path,
                                                 require_external, deadline_ms);
    }
    const char *final_q = cut_smt ? cut_smt : work;
    uint64_t now = monotonic_ms_now();
    if (now >= deadline_ms) {
        free(cut_smt);
        free(pruned);
        snprintf(err_buf, err_cap,
                 "cvc5 CPC timed out (--tlimit=%u ms) under --strict-cert (fail-closed)", tlimit_ms);
        return WKY_ALETHE_CARCARA_REJECTED;
    }
    unsigned rem = (unsigned)(deadline_ms - now);
    if (rem < 10u) rem = 10u;
    WkyAletheStatus st = wky_cvc5_cpc_prove_and_check_raw(final_q, cpc_sig_path,
                                                          require_external, rem,
                                                          report_out, err_buf, err_cap);
    free(cut_smt);
    free(pruned);
    return st;
}
