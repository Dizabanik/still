#include "wky.h"

#include <ctype.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <spawn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

#ifdef __APPLE__
#include <mach-o/dyld.h>
#endif

extern char **environ;

static int get_self_exe_dir(char *dir_buf, size_t cap) {
    char raw[PATH_MAX];
#ifdef __APPLE__
    uint32_t sz = (uint32_t)sizeof(raw);
    if (_NSGetExecutablePath(raw, &sz) != 0) return 0;
#else
    ssize_t n = readlink("/proc/self/exe", raw, sizeof(raw) - 1);
    if (n <= 0 || (size_t)n >= sizeof(raw) - 1) return 0;
    raw[n] = '\0';
#endif
    char realp[PATH_MAX];
    if (!realpath(raw, realp)) return 0;
    char *slash = strrchr(realp, '/');
    if (!slash) return 0;
    *slash = '\0';
    int w = snprintf(dir_buf, cap, "%s", realp);
    return w > 0 && (size_t)w < cap;
}

static int is_executable_file(const char *path) {
    struct stat st;
    if (!path || !*path) return 0;
    if (stat(path, &st) != 0) return 0;
    if (!S_ISREG(st.st_mode)) return 0;
    return access(path, X_OK) == 0;
}

static int find_on_path(const char *tool, char *out, size_t cap) {
    const char *path_env = getenv("PATH");
    if (!path_env || !*path_env) return 0;
    const char *p = path_env;
    while (*p) {
        const char *colon = strchr(p, ':');
        size_t dlen = colon ? (size_t)(colon - p) : strlen(p);
        if (dlen > 0 && dlen + strlen(tool) + 2 < cap) {
            memcpy(out, p, dlen);
            out[dlen] = '/';
            strcpy(out + dlen + 1, tool);
            if (is_executable_file(out)) return 1;
        }
        if (!colon) break;
        p = colon + 1;
    }
    return 0;
}

int wky_find_still(const char *override_path, char *out_buf, size_t out_cap) {
    if (override_path && *override_path) {
        if (strchr(override_path, '/')) {
            if (!is_executable_file(override_path)) return 0;
            snprintf(out_buf, out_cap, "%s", override_path);
            return 1;
        }
        if (find_on_path(override_path, out_buf, out_cap)) return 1;
        return 0;
    }
    const char *env_still = getenv("WKY_STILL");
    if (env_still && *env_still) {
        if (strchr(env_still, '/')) {
            if (is_executable_file(env_still)) {
                snprintf(out_buf, out_cap, "%s", env_still);
                return 1;
            }
        } else if (find_on_path(env_still, out_buf, out_cap)) {
            return 1;
        }
    }
    /* Prefer sibling `still` right beside `wky` itself (build-cmake/ or bin/). */
    char self_dir[PATH_MAX];
    if (get_self_exe_dir(self_dir, sizeof(self_dir))) {
        char cand[PATH_MAX];
        int n = snprintf(cand, sizeof(cand), "%s/still", self_dir);
        if (n > 0 && (size_t)n < sizeof(cand) && is_executable_file(cand)) {
            snprintf(out_buf, out_cap, "%s", cand);
            return 1;
        }
    }
    if (find_on_path("still", out_buf, out_cap)) return 1;
    return 0;
}

static void prepend_path_if_dir(const char *dir) {
    if (!dir || !wky_is_dir(dir)) return;
    const char *cur = getenv("PATH");
    if (cur && strstr(cur, dir)) return;
    char *next = cur && *cur ? wky_asprintf("%s:%s", dir, cur) : wky_strdup(dir);
    setenv("PATH", next, 1);
    free(next);
}

void wky_setup_strict_tool_env(const char *still_path, int verbose) {
    char dummy[PATH_MAX];
    int need_cvc5 = !find_on_path("cvc5", dummy, sizeof(dummy));
    int need_ethos = !find_on_path("ethos", dummy, sizeof(dummy));
    int need_sig = (!getenv("WKY_ETHOS_CPC_SIG") || !*getenv("WKY_ETHOS_CPC_SIG"));
    if (!need_cvc5 && !need_ethos && !need_sig) return;

    /* Check repo root relative to still_path (e.g. build-cmake/still -> ..) and cwd. */
    char *still_dir = wky_dirname_dup(still_path);
    char *still_parent = wky_dirname_dup(still_dir);
    const char *roots[3] = { still_parent, still_dir, "." };

    for (int ri = 0; ri < 3; ++ri) {
        const char *r = roots[ri];
        if (!r || !*r) continue;
        if (need_cvc5) {
            const char *cands[] = {
                "%s/third_party/cvc5-bin/cvc5-macOS-arm64-static/bin",
                "%s/third_party/cvc5-bin/cvc5-Linux-x86_64-static/bin",
                "%s/third_party/cvc5/build/bin",
                NULL
            };
            for (int i = 0; cands[i]; ++i) {
                char *dir = wky_asprintf(cands[i], r);
                char *bin = wky_asprintf("%s/cvc5", dir);
                if (is_executable_file(bin)) {
                    prepend_path_if_dir(dir);
                    need_cvc5 = 0;
                    if (verbose) fprintf(stderr, "[wky] auto-path cvc5: %s\n", dir);
                }
                free(bin);
                free(dir);
                if (!need_cvc5) break;
            }
        }
        if (need_ethos) {
            char *dir = wky_asprintf("%s/third_party/ethos-bin", r);
            char *bin = wky_asprintf("%s/ethos", dir);
            if (is_executable_file(bin)) {
                prepend_path_if_dir(dir);
                need_ethos = 0;
                if (verbose) fprintf(stderr, "[wky] auto-path ethos: %s\n", dir);
            }
            free(bin);
            free(dir);
        }
        if (need_sig) {
            char *sig = wky_asprintf("%s/third_party/cvc5/proofs/eo/cpc/Cpc.eo", r);
            if (wky_file_exists(sig)) {
                char *abs_sig = wky_realpath_or_dup(sig);
                setenv("WKY_ETHOS_CPC_SIG", abs_sig, 0);
                need_sig = 0;
                if (verbose) fprintf(stderr, "[wky] auto-env WKY_ETHOS_CPC_SIG=%s\n", abs_sig);
                free(abs_sig);
            }
            free(sig);
        }
    }
    free(still_dir);
    free(still_parent);
}

int wky_spawn_wait(char *const argv[], int quiet_stdout, int *exit_code_out) {
    posix_spawn_file_actions_t actions;
    posix_spawn_file_actions_t *act_ptr = NULL;
    if (quiet_stdout) {
        if (posix_spawn_file_actions_init(&actions) == 0) {
            posix_spawn_file_actions_addopen(&actions, STDOUT_FILENO, "/dev/null", O_WRONLY, 0);
            act_ptr = &actions;
        }
    }
    pid_t pid = 0;
    int rc = posix_spawnp(&pid, argv[0], act_ptr, NULL, argv, environ);
    if (act_ptr) posix_spawn_file_actions_destroy(&actions);
    if (rc != 0) {
        fprintf(stderr, "wky: failed to execute '%s': %s\n", argv[0], strerror(rc));
        if (exit_code_out) *exit_code_out = 127;
        return 0;
    }
    int status = 0;
    while (waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) {
            if (exit_code_out) *exit_code_out = 2;
            return 0;
        }
    }
    if (exit_code_out) {
        if (WIFEXITED(status)) *exit_code_out = WEXITSTATUS(status);
        else if (WIFSIGNALED(status)) *exit_code_out = 128 + WTERMSIG(status);
        else *exit_code_out = 2;
    }
    return 1;
}

int wky_spawn_capture_stdout(char *const argv[], char **out_buf, size_t *out_len, int *exit_code_out) {
    *out_buf = NULL;
    if (out_len) *out_len = 0;
    int fds[2];
    if (pipe(fds) != 0) return 0;

    posix_spawn_file_actions_t actions;
    if (posix_spawn_file_actions_init(&actions) != 0) {
        close(fds[0]); close(fds[1]);
        return 0;
    }
    posix_spawn_file_actions_addclose(&actions, fds[0]);
    posix_spawn_file_actions_adddup2(&actions, fds[1], STDOUT_FILENO);
    posix_spawn_file_actions_addclose(&actions, fds[1]);

    pid_t pid = 0;
    int rc = posix_spawnp(&pid, argv[0], &actions, NULL, argv, environ);
    posix_spawn_file_actions_destroy(&actions);
    close(fds[1]);
    if (rc != 0) {
        close(fds[0]);
        fprintf(stderr, "wky: failed to execute '%s': %s\n", argv[0], strerror(rc));
        if (exit_code_out) *exit_code_out = 127;
        return 0;
    }

    size_t cap = 8192, len = 0;
    char *buf = malloc(cap);
    if (!buf) {
        close(fds[0]);
        waitpid(pid, NULL, 0);
        return 0;
    }
    for (;;) {
        if (len + 4096 >= cap) {
            cap *= 2;
            char *nb = realloc(buf, cap);
            if (!nb) {
                free(buf); close(fds[0]); waitpid(pid, NULL, 0);
                return 0;
            }
            buf = nb;
        }
        ssize_t n = read(fds[0], buf + len, cap - len - 1);
        if (n > 0) len += (size_t)n;
        else if (n == 0) break;
        else if (errno != EINTR) break;
    }
    buf[len] = '\0';
    close(fds[0]);

    int status = 0;
    while (waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) break;
    }
    if (exit_code_out) {
        if (WIFEXITED(status)) *exit_code_out = WEXITSTATUS(status);
        else if (WIFSIGNALED(status)) *exit_code_out = 128 + WTERMSIG(status);
        else *exit_code_out = 2;
    }
    *out_buf = buf;
    if (out_len) *out_len = len;
    return 1;
}

static int64_t stat_mtime_ns(const struct stat *st) {
#ifdef __APPLE__
    return (int64_t)st->st_mtimespec.tv_sec * 1000000000LL + (int64_t)st->st_mtimespec.tv_nsec;
#else
    return (int64_t)st->st_mtim.tv_sec * 1000000000LL + (int64_t)st->st_mtim.tv_nsec;
#endif
}

int wky_compile_c_companion(const char *build_dir, const char *src_path,
                            int opt_level, int debug, int force_rebuild, int verbose, int dry_run,
                            char **obj_out, int *is_cxx_out) {
    int is_cxx = wky_has_ext(src_path, ".cc") || wky_has_ext(src_path, ".cpp") ||
                 wky_has_ext(src_path, ".cxx");
    if (is_cxx_out) *is_cxx_out = is_cxx;
    char *abs_src = wky_realpath_or_dup(src_path);
    uint64_t h = wky_fnv1a64(abs_src, strlen(abs_src));
    char *stem = wky_stem_dup(src_path);
    char *obj = wky_asprintf("%s/%s_%08llx.o", build_dir, stem, (unsigned long long)(h & 0xffffffffULL));
    free(stem);

    if (!dry_run) {
        struct stat s_src, s_obj;
        if (!force_rebuild && stat(abs_src, &s_src) == 0 && stat(obj, &s_obj) == 0 &&
            stat_mtime_ns(&s_src) < stat_mtime_ns(&s_obj)) {
            if (verbose) fprintf(stderr, "[wky] companion up-to-date: %s\n", obj);
            free(abs_src);
            *obj_out = obj;
            return 1;
        }
        if (!wky_mkdir_p(build_dir)) {
            free(abs_src); free(obj);
            return 0;
        }
    }

    char cc_path[PATH_MAX];
    const char *cc = is_cxx ? "clang++" : "clang";
    if (!find_on_path(cc, cc_path, sizeof(cc_path))) {
        cc = is_cxx ? "c++" : "cc";
    }
    char opt_flag[16];
    int ol = opt_level < 0 ? (debug ? 0 : 2) : opt_level;
    if (ol < 0) ol = 0;
    if (ol > 3) ol = 3;
    snprintf(opt_flag, sizeof(opt_flag), "-O%d", ol);

    StrVec args;
    sv_init(&args);
    sv_push(&args, cc);
    sv_push(&args, "-c");
    sv_push(&args, opt_flag);
    if (debug) sv_push(&args, "-g");
    sv_push(&args, is_cxx ? "-std=c++20" : "-std=c11");
    sv_push(&args, abs_src);
    sv_push(&args, "-o");
    sv_push(&args, obj);
    sv_push(&args, NULL);

    if (verbose || dry_run) wky_print_cmd(dry_run ? stdout : stderr, &args, dry_run ? "" : "[wky] cc:");
    int ok = 1;
    if (!dry_run) {
        int code = 0;
        if (!wky_spawn_wait(args.items, 0, &code) || code != 0) ok = 0;
    }
    sv_free(&args);
    free(abs_src);
    if (!ok) { free(obj); return 0; }
    *obj_out = obj;
    return 1;
}

static char *serialize_argv(const StrVec *argv) {
    size_t total = 1;
    for (size_t i = 0; i < argv->count; ++i) {
        if (!argv->items[i]) break;
        total += strlen(argv->items[i]) + 2;
    }
    char *buf = malloc(total);
    if (!buf) return NULL;
    char *p = buf;
    for (size_t i = 0; i < argv->count; ++i) {
        if (!argv->items[i]) break;
        if (i) *p++ = '\x1f';
        size_t n = strlen(argv->items[i]);
        memcpy(p, argv->items[i], n);
        p += n;
    }
    *p = '\0';
    return buf;
}

static char *read_small_file(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return NULL; }
    long sz = ftell(f);
    if (sz < 0 || sz > 4 * 1024 * 1024 || fseek(f, 0, SEEK_SET) != 0) { fclose(f); return NULL; }
    char *buf = malloc((size_t)sz + 1);
    if (!buf) { fclose(f); return NULL; }
    size_t got = sz ? fread(buf, 1, (size_t)sz, f) : 0;
    fclose(f);
    if (got != (size_t)sz) { free(buf); return NULL; }
    buf[sz] = '\0';
    return buf;
}

int wky_write_build_stamp(const char *stamp_path, const char *still_path, const StrVec *argv) {
    struct stat st;
    if (stat(still_path, &st) != 0) return 0;
    char *ser = serialize_argv(argv);
    if (!ser) return 0;
    uint64_t h = wky_fnv1a64(ser, strlen(ser));
    FILE *f = fopen(stamp_path, "wb");
    if (!f) { free(ser); return 0; }
    fprintf(f, "v1\n%lld\n%lld\n%016llx\n%s\n",
            (long long)stat_mtime_ns(&st),
            (long long)st.st_size,
            (unsigned long long)h,
            ser);
    int err = ferror(f);
    fclose(f);
    free(ser);
    return !err;
}

/* Parse Make/Ninja depfile `<target>: dep1 dep2 ...` and verify every dep is older than out_mtime. */
static int deps_all_older(const char *dep_path, int64_t out_mtime) {
    char *txt = read_small_file(dep_path);
    if (!txt) return 0;
    const char *colon = NULL;
    for (const char *scan = txt; *scan; ++scan) {
        if (*scan == '\\' && scan[1]) { ++scan; continue; }
        if (*scan == ':') { colon = scan; break; }
    }
    if (!colon) { free(txt); return 0; }
    const char *p = colon + 1;
    int saw_any = 0;
    char tok[PATH_MAX];
    while (*p) {
        while (*p) {
            if (*p == '\\' && (p[1] == '\n' || p[1] == '\r')) {
                p += 2;
                if (p[-1] == '\r' && *p == '\n') p++;
                continue;
            }
            if (isspace((unsigned char)*p)) { p++; continue; }
            break;
        }
        if (!*p) break;
        size_t ti = 0;
        while (*p && !isspace((unsigned char)*p)) {
            if (*p == '\\' && (p[1] == ' ' || p[1] == '\\' || p[1] == ':' || p[1] == '#')) {
                if (ti + 1 < sizeof(tok)) tok[ti++] = p[1];
                p += 2;
                continue;
            }
            if (*p == '\\' && (p[1] == '\n' || p[1] == '\r')) {
                p += 2;
                if (p[-1] == '\r' && *p == '\n') p++;
                break;
            }
            if (ti + 1 < sizeof(tok)) tok[ti++] = *p;
            p++;
        }
        tok[ti] = '\0';
        if (ti == 0) continue;
        struct stat ds;
        if (stat(tok, &ds) != 0 || stat_mtime_ns(&ds) >= out_mtime) {
            free(txt);
            return 0;
        }
        saw_any = 1;
    }
    free(txt);
    return saw_any;
}

int wky_is_build_fresh(const char *out_path, const char *dep_path, const char *stamp_path,
                       const char *still_path, const StrVec *argv,
                       const char *manifest_path, const StrVec *extra_inputs) {
    struct stat out_st, still_st;
    if (!out_path || !dep_path || !stamp_path) return 0;
    if (stat(out_path, &out_st) != 0 || stat(still_path, &still_st) != 0) return 0;
    int64_t out_mt = stat_mtime_ns(&out_st);

    char *stamp = read_small_file(stamp_path);
    if (!stamp) return 0;
    char *ser = serialize_argv(argv);
    if (!ser) { free(stamp); return 0; }
    uint64_t h = wky_fnv1a64(ser, strlen(ser));
    char *expect = wky_asprintf("v1\n%lld\n%lld\n%016llx\n%s\n",
                                (long long)stat_mtime_ns(&still_st),
                                (long long)still_st.st_size,
                                (unsigned long long)h,
                                ser);
    int match = (strcmp(stamp, expect) == 0);
    free(stamp);
    free(ser);
    free(expect);
    if (!match) return 0;

    if (manifest_path) {
        struct stat ms;
        if (stat(manifest_path, &ms) != 0 || stat_mtime_ns(&ms) >= out_mt) return 0;
    }
    if (extra_inputs) {
        for (size_t i = 0; i < extra_inputs->count; ++i) {
            struct stat es;
            if (stat(extra_inputs->items[i], &es) != 0 || stat_mtime_ns(&es) >= out_mt)
                return 0;
        }
    }
    return deps_all_older(dep_path, out_mt);
}

void wky_print_cmd(FILE *fp, const StrVec *argv, const char *prefix) {
    if (!fp) fp = stderr;
    int first = 1;
    if (prefix && *prefix) {
        fputs(prefix, fp);
        first = 0;
    }
    for (size_t i = 0; i < argv->count; ++i) {
        if (!argv->items[i]) break;
        const char *a = argv->items[i];
        int need_q = (*a == '\0');
        for (const char *p = a; *p && !need_q; ++p)
            if (isspace((unsigned char)*p) || *p == '"' || *p == '\'') need_q = 1;
        if (!first) fputc(' ', fp);
        first = 0;
        if (need_q) {
            fputc('\'', fp);
            for (const char *p = a; *p; ++p) {
                if (*p == '\'') fputs("'\\''", fp);
                else fputc(*p, fp);
            }
            fputc('\'', fp);
        } else {
            fputs(a, fp);
        }
    }
    fputc('\n', fp);
}
