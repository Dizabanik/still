#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#include "still/qed_leaf.h"
#include "still/alethe_carcara.h"
#include "still/driver.h"
#include "support/sha256.h"
#include <ctype.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <spawn.h>
#ifndef PATH_MAX
#define PATH_MAX 4096
#endif
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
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

static int run_checker_cmd_cwd(char *const argv[], const char *cwd,
                               const char *lean_path_env,
                               char *out, size_t out_cap) {
    int pipefd[2];
    if (pipe(pipefd) != 0) return 1;
    pid_t pid = fork();
    if (pid < 0) {
        close(pipefd[0]);
        close(pipefd[1]);
        return 1;
    }
    if (pid == 0) {
        dup2(pipefd[1], STDOUT_FILENO);
        dup2(pipefd[1], STDERR_FILENO);
        close(pipefd[0]);
        close(pipefd[1]);
        if (cwd && chdir(cwd) != 0) _exit(126);
        if (lean_path_env) setenv("LEAN_PATH", lean_path_env, 1);
        execvp(argv[0], argv);
        _exit(127);
    }
    close(pipefd[1]);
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

static int run_cmd_stdout_to_file_env(char *const argv[], const char *lean_path_env,
                                      const char *out_path,
                                      char *err_out, size_t err_cap) {
    int pipefd[2];
    if (pipe(pipefd) != 0) return 1;
    int out_fd = open(out_path, O_WRONLY | O_CREAT | O_TRUNC, 0600);
    if (out_fd < 0) {
        close(pipefd[0]);
        close(pipefd[1]);
        return 1;
    }
    pid_t pid = fork();
    if (pid < 0) {
        close(out_fd);
        close(pipefd[0]);
        close(pipefd[1]);
        return 1;
    }
    if (pid == 0) {
        dup2(out_fd, STDOUT_FILENO);
        dup2(pipefd[1], STDERR_FILENO);
        close(out_fd);
        close(pipefd[0]);
        close(pipefd[1]);
        if (lean_path_env) setenv("LEAN_PATH", lean_path_env, 1);
        execvp(argv[0], argv);
        _exit(127);
    }
    close(out_fd);
    close(pipefd[1]);
    size_t total = 0;
    ssize_t n;
    while (total + 1 < err_cap && (n = read(pipefd[0], err_out + total, err_cap - 1 - total)) > 0)
        total += (size_t)n;
    err_out[total] = '\0';
    close(pipefd[0]);
    int status = 0;
    while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
    return (WIFEXITED(status) && WEXITSTATUS(status) == 0) ? 0 : 1;
}

/* Parse `-- wky-src: <file>:<line>:<col> fn=<name>` provenance comments emitted by
 * `lean_export.c` and `wky_vcc.c` so Lean/QED_LEAF failures map back to exact `.wky`
 * source coordinates. Prefers an entry whose `fn` appears in `err_text`. */
static int extract_wky_provenance_from_file(const char *path, const char *err_text,
                                            WkyQedReport *rep) {
    if (!path || !*path || !rep) return 0;
    FILE *f = fopen(path, "rb");
    if (!f) return 0;
    char line[1024];
    int have_fallback = 0;
    char fb_file[256] = "", fb_fn[128] = "";
    uint32_t fb_line = 0, fb_col = 0;
    while (fgets(line, sizeof(line), f)) {
        const char *tag = strstr(line, "-- wky-src:");
        if (!tag) continue;
        const char *p = tag + 11;
        while (*p == ' ' || *p == '\t') p++;
        const char *fn_pos = strstr(p, " fn=");
        if (!fn_pos || fn_pos <= p) continue;
        /* Parse `<file>:<line>:<col>` right-to-left before ` fn=`. */
        const char *c2 = fn_pos;
        while (c2 > p && c2[-1] != ':') c2--;
        if (c2 <= p) continue;
        const char *c1 = c2 - 1;
        while (c1 > p && c1[-1] != ':') c1--;
        if (c1 <= p) continue;
        size_t flen = (size_t)((c1 - 1) - p);
        if (flen == 0 || flen >= sizeof(fb_file)) continue;
        uint32_t ln = (uint32_t)strtoul(c1, NULL, 10);
        uint32_t cl = (uint32_t)strtoul(c2, NULL, 10);
        const char *fn_s = fn_pos + 4;
        size_t fn_len = 0;
        while (fn_s[fn_len] && fn_s[fn_len] != '\n' && fn_s[fn_len] != '\r' &&
               fn_s[fn_len] != ' ' && fn_s[fn_len] != '\t')
            fn_len++;
        if (fn_len >= sizeof(fb_fn)) fn_len = sizeof(fb_fn) - 1;
        char cur_file[256], cur_fn[128];
        memcpy(cur_file, p, flen);
        cur_file[flen] = '\0';
        memcpy(cur_fn, fn_s, fn_len);
        cur_fn[fn_len] = '\0';
        if (!have_fallback) {
            snprintf(fb_file, sizeof(fb_file), "%s", cur_file);
            snprintf(fb_fn, sizeof(fb_fn), "%s", cur_fn);
            fb_line = ln;
            fb_col = cl ? cl : 1u;
            have_fallback = 1;
        }
        if (err_text && cur_fn[0] && strstr(err_text, cur_fn) != NULL) {
            snprintf(rep->wky_src_file, sizeof(rep->wky_src_file), "%s", cur_file);
            snprintf(rep->wky_src_fn, sizeof(rep->wky_src_fn), "%s", cur_fn);
            rep->wky_src_line = ln;
            rep->wky_src_col = cl ? cl : 1u;
            fclose(f);
            return 1;
        }
    }
    fclose(f);
    if (have_fallback) {
        snprintf(rep->wky_src_file, sizeof(rep->wky_src_file), "%s", fb_file);
        snprintf(rep->wky_src_fn, sizeof(rep->wky_src_fn), "%s", fb_fn);
        rep->wky_src_line = fb_line;
        rep->wky_src_col = fb_col;
        return 1;
    }
    return 0;
}

static int has_suffix(const char *s, const char *sfx);

static void attach_wky_provenance(const WkyQedConfig *cfg, const char *raw_out,
                                  WkyQedReport *rep, char *err_buf, size_t err_cap) {
    if (!cfg || !rep) return;
    int found = 0;
    if (cfg->candidate_path && has_suffix(cfg->candidate_path, ".lean"))
        found = extract_wky_provenance_from_file(cfg->candidate_path, raw_out, rep);
    if (!found && cfg->challenge_path && has_suffix(cfg->challenge_path, ".lean"))
        found = extract_wky_provenance_from_file(cfg->challenge_path, raw_out, rep);
    if (found && err_buf && err_cap > 0) {
        size_t len = strlen(err_buf);
        if (len + 64 < err_cap) {
            snprintf(err_buf + len, err_cap - len,
                     " [wky-src: %s:%u:%u fn=%s]",
                     rep->wky_src_file, rep->wky_src_line,
                     rep->wky_src_col ? rep->wky_src_col : 1u,
                     rep->wky_src_fn);
        }
    }
}

static int mkdir_p(const char *dir) {
    char tmp[1024];
    snprintf(tmp, sizeof(tmp), "%s", dir);
    for (char *p = tmp + 1; *p; ++p) {
        if (*p == '/') {
            *p = '\0';
            mkdir(tmp, 0700);
            *p = '/';
        }
    }
    if (mkdir(tmp, 0700) != 0 && errno != EEXIST) return 0;
    return 1;
}

static int copy_file_ro(const char *src, const char *dst) {
    const char *sl = strrchr(dst, '/');
    if (sl && sl != dst) {
        char parent[1024];
        size_t plen = (size_t)(sl - dst);
        if (plen >= sizeof(parent)) return 0;
        memcpy(parent, dst, plen);
        parent[plen] = '\0';
        mkdir_p(parent);
    }
    FILE *in = fopen(src, "rb");
    if (!in) return 0;
    FILE *out = fopen(dst, "wb");
    if (!out) { fclose(in); return 0; }
    unsigned char buf[4096];
    size_t n;
    int ok = 1;
    while ((n = fread(buf, 1, sizeof(buf), in)) > 0) {
        if (fwrite(buf, 1, n, out) != n) { ok = 0; break; }
    }
    fclose(in);
    if (fclose(out) != 0) ok = 0;
    if (ok) chmod(dst, 0444); /* lock read-only inside sandbox */
    return ok;
}

static void rm_rf_dir(const char *path) {
    DIR *d = opendir(path);
    if (!d) { unlink(path); return; }
    struct dirent *ent;
    while ((ent = readdir(d)) != NULL) {
        if (!strcmp(ent->d_name, ".") || !strcmp(ent->d_name, "..")) continue;
        char child[1024];
        snprintf(child, sizeof(child), "%s/%s", path, ent->d_name);
        struct stat st;
        if (lstat(child, &st) == 0) {
            if (S_ISDIR(st.st_mode)) {
                chmod(child, 0700);
                rm_rf_dir(child);
            } else {
                if (!S_ISLNK(st.st_mode)) chmod(child, 0644);
                unlink(child);
            }
        }
    }
    closedir(d);
    chmod(path, 0700);
    rmdir(path);
}

static int module_to_relpath(const char *mod, const char *ext, char *out, size_t cap) {
    if (!mod || !*mod) return 0;
    size_t j = 0;
    for (const char *p = mod; *p; ++p) {
        if (*p == '/' || *p == '\\') return 0;
        if (*p == '.' && (p == mod || p[1] == '.' || p[1] == '\0')) return 0;
        if (j + 2 >= cap) return 0;
        out[j++] = (*p == '.') ? '/' : *p;
    }
    size_t el = strlen(ext);
    if (j + el + 1 >= cap) return 0;
    memcpy(out + j, ext, el + 1);
    return 1;
}

static int has_suffix(const char *s, const char *sfx) {
    if (!s || !sfx) return 0;
    size_t sl = strlen(s), xl = strlen(sfx);
    return sl >= xl && !strcmp(s + sl - xl, sfx);
}

static int is_olean_artifact(const char *name) {
    return has_suffix(name, ".olean") ||
           has_suffix(name, ".olean.server") ||
           has_suffix(name, ".olean.private") ||
           has_suffix(name, ".ir");
}

static int rel_is_excluded(const char *child_rel, const char *excl_ol) {
    if (!excl_ol || !excl_ol[0]) return 0;
    size_t el = strlen(excl_ol);
    if (strcmp(child_rel, excl_ol) == 0) return 1;
    if (strncmp(child_rel, excl_ol, el) == 0 && child_rel[el] == '.') return 1;
    /* Also exclude matching .ir sidecar if excl_ol ends with .olean */
    if (el > 6 && strcmp(excl_ol + el - 6, ".olean") == 0) {
        size_t base_len = el - 6;
        if (strncmp(child_rel, excl_ol, base_len) == 0 &&
            strcmp(child_rel + base_len, ".ir") == 0)
            return 1;
    }
    return 0;
}

static int rel_is_prefix_dir(const char *dir_rel, const char *excl_ol) {
    if (!dir_rel || !dir_rel[0] || !excl_ol || !excl_ol[0]) return 0;
    size_t dl = strlen(dir_rel);
    return strncmp(excl_ol, dir_rel, dl) == 0 && excl_ol[dl] == '/';
}

static void ensure_parent_dir(const char *dst) {
    const char *sl = strrchr(dst, '/');
    if (sl && sl != dst) {
        char parent[1024];
        size_t plen = (size_t)(sl - dst);
        if (plen < sizeof(parent)) {
            memcpy(parent, dst, plen);
            parent[plen] = '\0';
            mkdir_p(parent);
        }
    }
}

static void copy_helper_oleans_rec(const char *src_root, const char *rel,
                                   const char *dst_root,
                                   const char *excl1, const char *excl2) {
    char cur_src[1024];
    if (rel[0]) snprintf(cur_src, sizeof(cur_src), "%s/%s", src_root, rel);
    else snprintf(cur_src, sizeof(cur_src), "%s", src_root);
    DIR *d = opendir(cur_src);
    if (!d) return;
    struct dirent *ent;
    while ((ent = readdir(d)) != NULL) {
        if (!strcmp(ent->d_name, ".") || !strcmp(ent->d_name, "..")) continue;
        char child_rel[1024];
        if (rel[0]) snprintf(child_rel, sizeof(child_rel), "%s/%s", rel, ent->d_name);
        else snprintf(child_rel, sizeof(child_rel), "%s", ent->d_name);
        char child_src[1024];
        snprintf(child_src, sizeof(child_src), "%s/%s", src_root, child_rel);
        struct stat st;
        if (lstat(child_src, &st) != 0) continue;
        if (S_ISLNK(st.st_mode)) {
            char resolved[PATH_MAX];
            struct stat tst;
            if (!realpath(child_src, resolved) || stat(resolved, &tst) != 0) continue;
            if (S_ISDIR(tst.st_mode)) {
                if (rel_is_prefix_dir(child_rel, excl1) || rel_is_prefix_dir(child_rel, excl2)) {
                    copy_helper_oleans_rec(src_root, child_rel, dst_root, excl1, excl2);
                } else {
                    char child_dst[1024];
                    snprintf(child_dst, sizeof(child_dst), "%s/%s", dst_root, child_rel);
                    struct stat dst_st;
                    if (lstat(child_dst, &dst_st) != 0) {
                        ensure_parent_dir(child_dst);
                        (void)symlink(resolved, child_dst);
                    }
                }
            } else if (S_ISREG(tst.st_mode) && is_olean_artifact(ent->d_name)) {
                if (rel_is_excluded(child_rel, excl1) || rel_is_excluded(child_rel, excl2))
                    continue;
                char child_dst[1024];
                snprintf(child_dst, sizeof(child_dst), "%s/%s", dst_root, child_rel);
                struct stat dst_st;
                if (lstat(child_dst, &dst_st) != 0) {
                    ensure_parent_dir(child_dst);
                    (void)symlink(resolved, child_dst);
                }
            }
        } else if (S_ISDIR(st.st_mode)) {
            copy_helper_oleans_rec(src_root, child_rel, dst_root, excl1, excl2);
        } else if (S_ISREG(st.st_mode) && is_olean_artifact(ent->d_name)) {
            if (rel_is_excluded(child_rel, excl1) || rel_is_excluded(child_rel, excl2))
                continue; /* NEVER trust pre-built Challenge/Candidate .olean */
            char child_dst[1024];
            snprintf(child_dst, sizeof(child_dst), "%s/%s", dst_root, child_rel);
            struct stat dst_st;
            if (lstat(child_dst, &dst_st) != 0)
                copy_file_ro(child_src, child_dst);
        }
    }
    closedir(d);
}

static void derive_mod_from_path(const char *path, char *out, size_t cap) {
    const char *base = strrchr(path, '/');
    base = base ? base + 1 : path;
    size_t len = strlen(base);
    if (len > 5 && strcmp(base + len - 5, ".lean") == 0) len -= 5;
    if (len >= cap) len = cap - 1;
    memcpy(out, base, len);
    out[len] = '\0';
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
