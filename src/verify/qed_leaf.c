#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#include "still/qed_leaf.h"
#include "still/alethe_carcara.h"
#include "still/driver.h"
#include "support/sha256.h"
#include <ctype.h>
#include <errno.h>
#include <spawn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

extern char **environ;

static int file_sha256_hex(const char *path, char out_hex[65]) {
    FILE *f = fopen(path, "rb");
    if (!f) return 0;
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (sz < 0) { fclose(f); return 0; }
    unsigned char *buf = sz ? malloc((size_t)sz) : malloc(1);
    if (!buf) { fclose(f); return 0; }
    size_t got = sz ? fread(buf, 1, (size_t)sz, f) : 0;
    fclose(f);
    if (sz && got != (size_t)sz) { free(buf); return 0; }
    still_sha256_hex(buf, (size_t)sz, out_hex);
    free(buf);
    return 1;
}

/* Strip Lean `--` line comments, nested `/- ... -/` block comments, and string
 * literals so prose cannot trigger false positives while code/attributes are
 * ALWAYS scanned. */
static char *strip_lean_comments_and_strings(const char *src) {
    size_t n = strlen(src);
    char *out = malloc(n + 1);
    if (!out) return NULL;
    size_t j = 0;
    int block_depth = 0;
    for (size_t i = 0; i < n; ) {
        if (block_depth > 0) {
            if (src[i] == '/' && i + 1 < n && src[i + 1] == '-') { block_depth++; i += 2; continue; }
            if (src[i] == '-' && i + 1 < n && src[i + 1] == '/') { block_depth--; i += 2; continue; }
            if (src[i] == '\n') out[j++] = '\n';
            i++;
            continue;
        }
        if (src[i] == '/' && i + 1 < n && src[i + 1] == '-') { block_depth = 1; i += 2; continue; }
        if (src[i] == '-' && i + 1 < n && src[i + 1] == '-') {
            while (i < n && src[i] != '\n') i++;
            continue;
        }
        if (src[i] == '"') {
            i++;
            while (i < n && src[i] != '"') {
                if (src[i] == '\\' && i + 1 < n) i += 2;
                else i++;
            }
            if (i < n) i++;
            out[j++] = ' ';
            continue;
        }
        if ((unsigned char)src[i] == 0xC2 && i + 1 < n &&
            ((unsigned char)src[i + 1] == 0xAB || (unsigned char)src[i + 1] == 0xBB)) {
            /* Strip Lean French-quote delimiters `«` (C2 AB) and `»` (C2 BB) so
             * `Lean.«ofReduceBool»` or `«sorry»` cannot evade ledger scans. */
            i += 2;
            continue;
        }
        out[j++] = src[i++];
    }
    out[j] = '\0';
    return out;
}

static int is_ident_ch(unsigned char c) {
    return isalnum(c) || c == '_' || c == '.' || c == '\'';
}

static int contains_word(const char *text, const char *word) {
    size_t wl = strlen(word);
    int has_dot = (strchr(word, '.') != NULL);
    const char *p = text;
    while ((p = strstr(p, word)) != NULL) {
        int left_ok = (p == text) || !is_ident_ch((unsigned char)p[-1]) ||
                      (!has_dot && p[-1] == '.');
        int right_ok = !is_ident_ch((unsigned char)p[wl]) ||
                       (!has_dot && p[wl] == '.');
        if (left_ok && right_ok) return 1;
        p += wl;
    }
    return 0;
}

/* Detect `import Lean` / `import Lean.*`, `import Init.Meta*`, and
 * `import Std.Tactic.BVDecide*` after comment/string/guillemet stripping so
 * candidate proof shards cannot import metaprogramming/compiler internals or
 * unverified native SAT/BV checkers before L1 runs. */
static int contains_forbidden_import(const char *text) {
    static const char *const banned[] = {
        "Lean", "Init.Meta", "Std.Tactic.BVDecide", NULL
    };
    const char *p = text;
    while ((p = strstr(p, "import")) != NULL) {
        int left_ok = (p == text) || !is_ident_ch((unsigned char)p[-1]);
        const char *q = p + 6;
        if (left_ok && isspace((unsigned char)*q)) {
            while (*q && isspace((unsigned char)*q)) q++;
            for (int i = 0; banned[i]; ++i) {
                size_t bl = strlen(banned[i]);
                if (strncmp(q, banned[i], bl) == 0 &&
                    (q[bl] == '\0' || q[bl] == '.' || isspace((unsigned char)q[bl])))
                    return 1;
            }
        }
        p += 6;
    }
    return 0;
}

/* Detect `set_option debug.*`, `set_option warningAsError`, `set_option maxHeartbeats`,
 * `set_option maxRecDepth`, `set_option compiler.*`, or `set_option linter.*`. */
static int contains_forbidden_option(const char *text) {
    static const char *const bad_opts[] = {
        "debug.", "warningAsError", "maxHeartbeats", "maxRecDepth", "compiler.", "linter.", NULL
    };
    const char *p = text;
    while ((p = strstr(p, "set_option")) != NULL) {
        int left_ok = (p == text) || !is_ident_ch((unsigned char)p[-1]);
        const char *q = p + 10;
        if (left_ok && (*q == ' ' || *q == '\t' || *q == '\n' || *q == '\r')) {
            while (*q && isspace((unsigned char)*q)) q++;
            for (int i = 0; bad_opts[i]; ++i) {
                size_t bl = strlen(bad_opts[i]);
                if (strncmp(q, bad_opts[i], bl) == 0) return 1;
            }
        }
        p += 10;
    }
    return 0;
}

/* Detect `namespace Challenge` or `namespace Whisky.Challenge` shadowing inside candidate files. */
static int contains_challenge_namespace_shadow(const char *text) {
    const char *p = text;
    while ((p = strstr(p, "namespace")) != NULL) {
        int left_ok = (p == text) || !is_ident_ch((unsigned char)p[-1]);
        const char *q = p + 9;
        if (left_ok && (*q == ' ' || *q == '\t' || *q == '\n' || *q == '\r')) {
            while (*q && isspace((unsigned char)*q)) q++;
            if ((strncmp(q, "Challenge", 9) == 0 &&
                 (q[9] == '\0' || q[9] == '.' || isspace((unsigned char)q[9]))) ||
                (strncmp(q, "Whisky.Challenge", 16) == 0 &&
                 (q[16] == '\0' || q[16] == '.' || isspace((unsigned char)q[16])))) {
                return 1;
            }
        }
        p += 9;
    }
    return 0;
}

/* Detect `@[init ...]` / `@[builtin_init ...]` / `@[export ...]` attributes in cleaned Lean source. */
static int contains_forbidden_attr(const char *text) {
    const char *p = text;
    while ((p = strstr(p, "@[")) != NULL) {
        const char *q = p + 2;
        const char *close = strchr(q, ']');
        if (!close) close = q + strlen(q);
        for (const char *s = q; s < close; ) {
            while (s < close && !is_ident_ch((unsigned char)*s)) s++;
            const char *tok = s;
            while (s < close && is_ident_ch((unsigned char)*s)) s++;
            size_t tl = (size_t)(s - tok);
            if ((tl == 4 && strncmp(tok, "init", 4) == 0) ||
                (tl == 12 && strncmp(tok, "builtin_init", 12) == 0) ||
                (tl == 6 && strncmp(tok, "export", 6) == 0)) {
                return 1;
            }
        }
        p += 2;
    }
    return 0;
}

/* Scan raw Lean source for standalone `-- ChallengeSHA256: <64-hex>` line comments outside
 * block comments (`/- ... -/`) and BEFORE any non-comment code line. */
static int scan_challenge_sha256_headers(const char *raw, const char *expected_hex,
                                         int *lock_count_out, int *mismatch_out,
                                         int *hidden_in_block_out, int *after_code_out) {
    int lock_count = 0, mismatch = 0, hidden = 0, after_code = 0;
    int block_depth = 0;
    int saw_code = 0;
    const char *p = raw;
    while (*p) {
        const char *line = p;
        const char *nl = strchr(p, '\n');
        size_t len = nl ? (size_t)(nl - p) : strlen(p);
        const char *end = line + len;

        /* Check if this line is a standalone top-level `-- ChallengeSHA256: <64-hex>` header. */
        int standalone_ok = 0;
        if (block_depth == 0) {
            const char *s = line;
            while (s < end && (*s == ' ' || *s == '\t')) s++;
            if (s + 2 <= end && s[0] == '-' && s[1] == '-') {
                s += 2;
                while (s < end && (*s == ' ' || *s == '\t')) s++;
                if (s + 16 <= end && strncmp(s, "ChallengeSHA256:", 16) == 0) {
                    if (saw_code) after_code = 1;
                    const char *h = s + 16;
                    while (h < end && (*h == ' ' || *h == '\t')) h++;
                    if (h + 64 <= end && strncmp(h, expected_hex, 64) == 0) {
                        const char *after = h + 64;
                        while (after < end && (*after == ' ' || *after == '\t' || *after == '\r')) after++;
                        if (after == end) {
                            lock_count++;
                            standalone_ok = 1;
                        } else {
                            mismatch = 1;
                        }
                    } else {
                        mismatch = 1;
                    }
                }
            }
        }

        /* Advance block-comment state across the line and detect non-comment code / hidden mentions. */
        if (!standalone_ok) {
            int line_in_line_comment = 0;
            for (const char *c = line; c < end; ) {
                if (block_depth == 0 && !line_in_line_comment && c + 1 < end && c[0] == '-' && c[1] == '-') {
                    line_in_line_comment = 1;
                    c += 2;
                    continue;
                }
                if (!line_in_line_comment && c + 1 < end && c[0] == '/' && c[1] == '-') {
                    block_depth++;
                    c += 2;
                    continue;
                }
                if (!line_in_line_comment && block_depth > 0 && c + 1 < end && c[0] == '-' && c[1] == '/') {
                    block_depth--;
                    c += 2;
                    continue;
                }
                if (c + 16 <= end && strncmp(c, "ChallengeSHA256:", 16) == 0) {
                    if (block_depth > 0) hidden = 1;
                    else mismatch = 1;
                    c += 16;
                    continue;
                }
                if (block_depth == 0 && !line_in_line_comment && !isspace((unsigned char)*c)) {
                    saw_code = 1;
                }
                c++;
            }
        }
        p = nl ? (nl + 1) : end;
    }
    *lock_count_out = lock_count;
    *mismatch_out = mismatch;
    *hidden_in_block_out = hidden;
    *after_code_out = after_code;
    return 1;
}

static int tool_exists(const char *name) {
    const char *path = getenv("PATH");
    if (!path || !name) return 0;
    char *dup = strdup(path);
    if (!dup) return 0;
    char *tok = strtok(dup, ":");
    while (tok) {
        char full[1024];
        snprintf(full, sizeof(full), "%s/%s", tok, name);
        if (access(full, X_OK) == 0) { free(dup); return 1; }
        tok = strtok(NULL, ":");
    }
    free(dup);
    return 0;
}

static int run_checker_cmd_env(char *const argv[], const char *lean_path_env,
                               char *out, size_t out_cap) {
    int pipefd[2];
    if (pipe(pipefd) != 0) return 1;
    posix_spawn_file_actions_t fa;
    posix_spawn_file_actions_init(&fa);
    posix_spawn_file_actions_adddup2(&fa, pipefd[1], STDOUT_FILENO);
    posix_spawn_file_actions_adddup2(&fa, pipefd[1], STDERR_FILENO);
    posix_spawn_file_actions_addclose(&fa, pipefd[0]);
    posix_spawn_file_actions_addclose(&fa, pipefd[1]);
    char *old_lp = NULL;
    if (lean_path_env) {
        const char *prev = getenv("LEAN_PATH");
        if (prev) old_lp = strdup(prev);
        setenv("LEAN_PATH", lean_path_env, 1);
    }
    pid_t pid;
    int sr = posix_spawnp(&pid, argv[0], &fa, NULL, argv, environ);
    if (lean_path_env) {
        if (old_lp) { setenv("LEAN_PATH", old_lp, 1); free(old_lp); }
        else unsetenv("LEAN_PATH");
    }
    posix_spawn_file_actions_destroy(&fa);
    close(pipefd[1]);
    if (sr != 0) { close(pipefd[0]); return 1; }
    size_t total = 0;
    ssize_t n;
    while (total + 1 < out_cap && (n = read(pipefd[0], out + total, out_cap - 1 - total)) > 0)
        total += (size_t)n;
    out[total] = '\0';
    close(pipefd[0]);
    int status = 0;
    while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
    return (WIFEXITED(status) && WEXITSTATUS(status) == 0) ? 0 : 1;
}

static int run_checker_cmd(char *const argv[], char *out, size_t out_cap) {
    return run_checker_cmd_env(argv, NULL, out, out_cap);
}

static int has_suffix(const char *s, const char *sfx) {
    if (!s || !sfx) return 0;
    size_t sl = strlen(s), xl = strlen(sfx);
    return sl >= xl && !strcmp(s + sl - xl, sfx);
}

static int verify_pins_file(const char *pins_path, uint32_t *count_out,
                            char *err_buf, size_t err_cap) {
    char *text = read_file(pins_path);
    char *cur = text;
    uint32_t checked = 0;
    while (*cur) {
        char *line = cur;
        char *nl = strchr(cur, '\n');
        if (nl) { *nl = '\0'; cur = nl + 1; }
        else cur += strlen(cur);
        while (*line && isspace((unsigned char)*line)) line++;
        if (!*line || *line == '#') continue;
        /* Format: `<64-hex-sha256>  <path>` */
        if (strlen(line) < 66) {
            free(text);
            snprintf(err_buf, err_cap, "malformed line in pins file '%s'", pins_path);
            return 0;
        }
        char expected[65];
        memcpy(expected, line, 64);
        expected[64] = '\0';
        const char *fpath = line + 64;
        while (*fpath && isspace((unsigned char)*fpath)) fpath++;
        char actual[65];
        if (!file_sha256_hex(fpath, actual)) {
            snprintf(err_buf, err_cap, "QED_LEAF pin integrity FAILED: missing pinned file '%s'", fpath);
            free(text);
            return 0;
        }
        if (strcmp(expected, actual) != 0) {
            snprintf(err_buf, err_cap,
                     "QED_LEAF pin integrity FAILED: '%s' digest tampered (expected %.16s..., got %.16s...)",
                     fpath, expected, actual);
            free(text);
            return 0;
        }
        checked++;
    }
    free(text);
    if (count_out) *count_out = checked;
    return 1;
}

static int is_allowed_lean_axiom(const char *ax) {
    return !strcmp(ax, "propext") ||
           !strcmp(ax, "Quot.sound") ||
           !strcmp(ax, "Classical.choice");
}

static WkyQedStatus verify_axioms_report(const char *path, char *err_buf, size_t err_cap) {
    char *text = read_file(path);
    /* Accepts newline-separated axiom list or JSON strings containing axiom names. */
    const char *p = text;
    while (*p) {
        while (*p && (isspace((unsigned char)*p) || *p == '[' || *p == ']' || *p == ',' || *p == '"')) p++;
        if (!*p) break;
        const char *s = p;
        while (*p && is_ident_ch((unsigned char)*p)) p++;
        if (p == s) { p++; continue; }
        size_t len = (size_t)(p - s);
        char ax[128];
        if (len >= sizeof(ax)) len = sizeof(ax) - 1;
        memcpy(ax, s, len);
        ax[len] = '\0';
        if (!strcmp(ax, "axioms")) continue;
        if (!is_allowed_lean_axiom(ax)) {
            free(text);
            snprintf(err_buf, err_cap,
                     "QED_LEAF Logical Axiom Ledger REJECTED unapproved axiom '%s'", ax);
            return WKY_QED_LOGICAL_AXIOM_VIOLATION;
        }
    }
    free(text);
    return WKY_QED_OK;
}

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

    /* 3. Dual-Ledger Scan on Candidate Proof Source. */
    if (cfg->candidate_path) {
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
            free(clean);
            if (report_out) *report_out = rep;
            return WKY_QED_COMPILED_EXEC_VIOLATION;
        }
        static const char *const bad_compiled[] = {
            "implemented_by", "extern", "csimp", "native_decide",
            "unsafe", "partial", "bv_decide", "run_meta",
            "run_tac", "initialize", "builtin_init", "addDecl", "runParserCategory",
            "dbg_trace", "dbgTrace", "dbgTraceVal", "dbgTraceIfShared",
            "_unsafe_rec", "_boxed", NULL
        };
        for (int i = 0; bad_compiled[i]; ++i) {
            if (contains_word(clean, bad_compiled[i])) {
                rep.compiled_violations++;
                snprintf(err_buf, err_cap,
                         "QED_LEAF Compiled Execution Ledger REJECTED '%s' in '%s'",
                         bad_compiled[i], cfg->candidate_path);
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

    /* 4. L1/L2 Post-Elaboration Environment Audit + Multi-Runtime External Checkers.
     *    Source-text scanning above is strictly an L0 prefilter; L1/L2 inspect the
     *    actual elaborated Lean `.olean` Environment across ALL transitive imports
     *    to catch macro-synthesized @[implemented_by], transitive @[extern]/initialize,
     *    and kernel-level axioms (`sorryAx`, `Lean.ofReduceBool`, `_native.decide.ax_*`). */
    char cout[8192];
    int missing_any = 0;
    if (cfg->tier >= WKY_TIER_L1 && cfg->candidate_module) {
        const char *audit_script = cfg->env_audit_script ? cfg->env_audit_script
                                                         : "scripts/wky_lean_env_audit.lean";
        if (tool_exists("lean") && access(audit_script, R_OK) == 0) {
            char *argv[] = { "lean", "--run", (char *)audit_script, (char *)cfg->candidate_module, NULL };
            rep.env_audit_status = run_checker_cmd_env(argv, cfg->lean_search_path, cout, sizeof(cout));
            if (rep.env_audit_status != 0 || !strstr(cout, "AUDIT_OK ")) {
                if (strstr(cout, "AUDIT_LOGICAL_FAIL")) {
                    rep.logical_violations++;
                    snprintf(err_buf, err_cap, "QED_LEAF post-elaboration Logical Axiom Ledger FAILED: %.300s", cout);
                    if (report_out) *report_out = rep;
                    return WKY_QED_LOGICAL_AXIOM_VIOLATION;
                }
                if (strstr(cout, "AUDIT_COMPILED_FAIL")) {
                    rep.compiled_violations++;
                    snprintf(err_buf, err_cap, "QED_LEAF post-elaboration Compiled Execution Ledger FAILED: %.300s", cout);
                    if (report_out) *report_out = rep;
                    return WKY_QED_COMPILED_EXEC_VIOLATION;
                }
                snprintf(err_buf, err_cap, "QED_LEAF post-elaboration env audit FAILED: %.300s", cout);
                if (report_out) *report_out = rep;
                return WKY_QED_CHECKER_REJECTED;
            }
        } else {
            missing_any = 1;
        }
    } else if (cfg->tier >= WKY_TIER_L1 && cfg->require_external_checkers) {
        missing_any = 1;
    }

    int use_olean = (cfg->candidate_module != NULL && cfg->lean_search_path != NULL);
    int use_ndjson = (!use_olean && has_suffix(cfg->candidate_path, ".ndjson") &&
                      (!cfg->challenge_path || has_suffix(cfg->challenge_path, ".ndjson")));
    if (cfg->tier >= WKY_TIER_L1 && (use_olean || use_ndjson)) {
        char sp_arg[4096];
        if (use_olean)
            snprintf(sp_arg, sizeof(sp_arg), "--search-path=%s", cfg->lean_search_path);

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
                argv[ac++] = (char *)cfg->candidate_module;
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
                snprintf(err_buf, err_cap, "con-leche FAILED: %.240s", cout);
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
                argv[ac++] = (char *)cfg->candidate_module;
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
                snprintf(err_buf, err_cap, "con-ron FAILED: %.240s", cout);
                if (report_out) *report_out = rep;
                return WKY_QED_CHECKER_REJECTED;
            }
        } else missing_any = 1;
    } else if (cfg->tier >= WKY_TIER_L1) {
        missing_any = 1;
    }
    if (cfg->tier >= WKY_TIER_L2 && cfg->candidate_path) {
        if (tool_exists("con-agua")) {
            char *argv[] = { "con-agua", (char *)cfg->candidate_path, NULL };
            rep.con_agua_status = run_checker_cmd(argv, cout, sizeof(cout));
            if (rep.con_agua_status != 0) {
                snprintf(err_buf, err_cap, "con-agua FAILED: %.240s", cout);
                if (report_out) *report_out = rep;
                return WKY_QED_CHECKER_REJECTED;
            }
        } else missing_any = 1;

        if (tool_exists("lake")) {
            char *argv[] = { "lake", "check", "--paranoid", NULL };
            rep.lake_paranoid_status = run_checker_cmd(argv, cout, sizeof(cout));
            if (rep.lake_paranoid_status != 0) {
                snprintf(err_buf, err_cap, "lake check --paranoid FAILED: %.240s", cout);
                if (report_out) *report_out = rep;
                return WKY_QED_CHECKER_REJECTED;
            }
        } else missing_any = 1;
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
