#include "wky.h"

#include <ctype.h>
#include <dirent.h>
#include <errno.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

void wky_project_free(WkyProject *p) {
    if (!p) return;
    free(p->root_dir);
    free(p->manifest_path);
    free(p->pkg_name);
    free(p->pkg_version);
    free(p->pkg_kind);
    free(p->pkg_entry);
    free(p->pkg_spec);
    memset(p, 0, sizeof(*p));
}

int wky_file_exists(const char *path) {
    struct stat st;
    return path && *path && stat(path, &st) == 0 && S_ISREG(st.st_mode);
}

int wky_is_dir(const char *path) {
    struct stat st;
    return path && *path && stat(path, &st) == 0 && S_ISDIR(st.st_mode);
}

int wky_mkdir_p(const char *path) {
    if (!path || !*path) return 0;
    char tmp[PATH_MAX];
    int n = snprintf(tmp, sizeof(tmp), "%s", path);
    if (n <= 0 || (size_t)n >= sizeof(tmp)) return 0;
    for (char *p = tmp + 1; *p; ++p) {
        if (*p == '/') {
            *p = '\0';
            if (mkdir(tmp, 0755) != 0 && errno != EEXIST) return 0;
            *p = '/';
        }
    }
    if (mkdir(tmp, 0755) != 0 && errno != EEXIST) return 0;
    return 1;
}

int wky_has_ext(const char *path, const char *ext) {
    if (!path || !ext) return 0;
    size_t pl = strlen(path), el = strlen(ext);
    return pl > el && strcmp(path + pl - el, ext) == 0;
}

char *wky_realpath_or_dup(const char *path) {
    char buf[PATH_MAX];
    if (path && realpath(path, buf)) return wky_strdup(buf);
    return wky_strdup(path ? path : "");
}

char *wky_dirname_dup(const char *path) {
    if (!path || !*path) return wky_strdup(".");
    const char *slash = strrchr(path, '/');
    if (!slash) return wky_strdup(".");
    if (slash == path) return wky_strdup("/");
    size_t len = (size_t)(slash - path);
    char *out = malloc(len + 1);
    if (!out) exit(2);
    memcpy(out, path, len);
    out[len] = '\0';
    return out;
}

const char *wky_basename_ptr(const char *path) {
    if (!path) return "";
    const char *slash = strrchr(path, '/');
    return slash ? slash + 1 : path;
}

char *wky_stem_dup(const char *path) {
    const char *base = wky_basename_ptr(path);
    const char *dot = strrchr(base, '.');
    size_t len = (dot && dot > base) ? (size_t)(dot - base) : strlen(base);
    char *out = malloc(len + 1);
    if (!out) exit(2);
    memcpy(out, base, len);
    out[len] = '\0';
    return out;
}

uint64_t wky_fnv1a64(const void *data, size_t len) {
    const unsigned char *p = (const unsigned char *)data;
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < len; ++i) {
        h ^= (uint64_t)p[i];
        h *= 1099511628211ULL;
    }
    return h;
}

static char *trim_ws(char *s) {
    while (*s && isspace((unsigned char)*s)) s++;
    size_t n = strlen(s);
    while (n > 0 && isspace((unsigned char)s[n - 1])) s[--n] = '\0';
    return s;
}

static int parse_wky_toml_basic(const char *manifest_path, WkyProject *out) {
    FILE *f = fopen(manifest_path, "rb");
    if (!f) return 0;
    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return 0; }
    long sz = ftell(f);
    if (sz < 0 || sz > 2 * 1024 * 1024 || fseek(f, 0, SEEK_SET) != 0) { fclose(f); return 0; }
    char *buf = malloc((size_t)sz + 1);
    if (!buf) { fclose(f); return 0; }
    size_t got = sz ? fread(buf, 1, (size_t)sz, f) : 0;
    fclose(f);
    if (got != (size_t)sz) { free(buf); return 0; }
    buf[sz] = '\0';

    int in_pkg = 0;
    int in_ml_str = 0;
    unsigned lineno = 0;
    char *cur = buf;
    while (*cur) {
        lineno++;
        char *line = cur;
        char *nl = strchr(cur, '\n');
        if (nl) { *nl = '\0'; cur = nl + 1; }
        else cur += strlen(cur);

        int in_q = 0;
        for (char *q = line; *q; ++q) {
            if (q[0] == '"' && q[1] == '"' && q[2] == '"' && !in_q) {
                in_ml_str = !in_ml_str;
                q += 2;
                continue;
            }
            if (in_ml_str) continue;
            if (*q == '\\' && in_q && q[1] != '\0') { q++; continue; }
            if (*q == '"') in_q = !in_q;
            else if (*q == '#' && !in_q) { *q = '\0'; break; }
        }
        if (in_q) {
            fprintf(stderr, "wky: %s:%u: malformed manifest (unterminated string literal)\n",
                    manifest_path, lineno);
            free(buf);
            return 0;
        }
        if (in_ml_str) continue;
        line = trim_ws(line);
        if (!*line) continue;
        if (line[0] == '[') {
            size_t ll = strlen(line);
            if (ll < 3 || line[ll - 1] != ']') {
                fprintf(stderr, "wky: %s:%u: malformed manifest (invalid section header '%s')\n",
                        manifest_path, lineno, line);
                free(buf);
                return 0;
            }
            in_pkg = (strcmp(line, "[package]") == 0);
            continue;
        }
        if (!in_pkg) continue;
        char *eq = strchr(line, '=');
        if (!eq) {
            fprintf(stderr, "wky: %s:%u: malformed manifest (expected 'key = value' in [package])\n",
                    manifest_path, lineno);
            free(buf);
            return 0;
        }
        *eq = '\0';
        char *k = trim_ws(line);
        char *v = trim_ws(eq + 1);
        if (!*k || !*v) {
            fprintf(stderr, "wky: %s:%u: malformed manifest (empty key or value in [package])\n",
                    manifest_path, lineno);
            free(buf);
            return 0;
        }
        size_t vl = strlen(v);
        if (vl < 2 || v[0] != '"' || v[vl - 1] != '"') {
            if (v[0] == '"') {
                fprintf(stderr, "wky: %s:%u: malformed manifest (invalid string value in [package])\n",
                        manifest_path, lineno);
                free(buf);
                return 0;
            }
            continue;
        }
        v[vl - 1] = '\0';
        v++;
        if (!strcmp(k, "name") && !out->pkg_name) out->pkg_name = wky_strdup(v);
        else if (!strcmp(k, "version") && !out->pkg_version) out->pkg_version = wky_strdup(v);
        else if (!strcmp(k, "kind") && !out->pkg_kind) out->pkg_kind = wky_strdup(v);
        else if (!strcmp(k, "entry") && !out->pkg_entry) out->pkg_entry = wky_strdup(v);
        else if (!strcmp(k, "spec") && !out->pkg_spec) out->pkg_spec = wky_strdup(v);
    }
    if (in_ml_str) {
        fprintf(stderr, "wky: %s:%u: malformed manifest (unterminated multiline string)\n",
                manifest_path, lineno);
        free(buf);
        return 0;
    }
    free(buf);
    out->has_manifest = 1;
    out->manifest_path = wky_realpath_or_dup(manifest_path);
    out->root_dir = wky_dirname_dup(out->manifest_path);
    return 1;
}

int wky_discover_project(const char *start_dir, const char *explicit_manifest, WkyProject *out) {
    memset(out, 0, sizeof(*out));
    if (explicit_manifest && *explicit_manifest) {
        if (!wky_file_exists(explicit_manifest)) {
            fprintf(stderr, "wky: manifest not found: '%s'\n", explicit_manifest);
            return 0;
        }
        return parse_wky_toml_basic(explicit_manifest, out);
    }

    char cur[PATH_MAX];
    if (start_dir && *start_dir) {
        if (!realpath(start_dir, cur)) snprintf(cur, sizeof(cur), "%s", start_dir);
    } else if (!getcwd(cur, sizeof(cur))) {
        snprintf(cur, sizeof(cur), ".");
    }

    char walk[PATH_MAX];
    snprintf(walk, sizeof(walk), "%s", cur);
    for (int depth = 0; depth < 64; ++depth) {
        char cand[PATH_MAX];
        int n = snprintf(cand, sizeof(cand), "%s/wky.toml", walk);
        if (n > 0 && (size_t)n < sizeof(cand) && wky_file_exists(cand)) {
            return parse_wky_toml_basic(cand, out);
        }
        char *slash = strrchr(walk, '/');
        if (!slash || slash == walk) break;
        *slash = '\0';
    }

    char cwd[PATH_MAX];
    if (getcwd(cwd, sizeof(cwd))) out->root_dir = wky_strdup(cwd);
    else out->root_dir = wky_strdup(".");
    return 1;
}

static int file_contains_main_fn(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) return 0;
    char buf[8192];
    size_t n = fread(buf, 1, sizeof(buf) - 1, f);
    fclose(f);
    buf[n] = '\0';
    return strstr(buf, " main(") != NULL || strstr(buf, "\tmain(") != NULL;
}

int wky_file_contains_test_attr(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) return 0;
    char buf[16384];
    size_t n = fread(buf, 1, sizeof(buf) - 1, f);
    fclose(f);
    buf[n] = '\0';
    const char *p = buf;
    while ((p = strstr(p, "@test")) != NULL) {
        char nxt = p[5];
        if (!isalnum((unsigned char)nxt) && nxt != '_') return 1;
        p += 5;
    }
    return 0;
}

static char *find_sole_wky_in_dir(const char *dir) {
    DIR *d = opendir(dir);
    if (!d) return NULL;
    char *found = NULL;
    int count = 0;
    struct dirent *de;
    while ((de = readdir(d)) != NULL) {
        if (de->d_name[0] == '.') continue;
        if (!wky_has_ext(de->d_name, ".wky")) continue;
        char *full = wky_asprintf("%s/%s", dir, de->d_name);
        if (wky_file_exists(full)) {
            count++;
            if (count == 1) found = full;
            else { free(full); free(found); found = NULL; break; }
        } else {
            free(full);
        }
    }
    closedir(d);
    return count == 1 ? found : NULL;
}

static int resolve_dir_entry(const char *dir, int allow_lib,
                             char **entry_out, char **manifest_out) {
    char *toml = wky_asprintf("%s/wky.toml", dir);
    if (wky_file_exists(toml)) {
        WkyProject tmp;
        memset(&tmp, 0, sizeof(tmp));
        if (parse_wky_toml_basic(toml, &tmp) && tmp.pkg_entry) {
            *manifest_out = wky_strdup(tmp.manifest_path);
            *entry_out = wky_asprintf("%s/%s", tmp.root_dir, tmp.pkg_entry);
            wky_project_free(&tmp);
            free(toml);
            return 1;
        }
        wky_project_free(&tmp);
    }
    free(toml);

    const char *cands[] = { "main.wky", "src/main.wky", "lib.wky", "src/lib.wky", NULL };
    int lim = allow_lib ? 4 : 2;
    for (int i = 0; i < lim && cands[i]; ++i) {
        char *p = wky_asprintf("%s/%s", dir, cands[i]);
        if (wky_file_exists(p)) {
            *entry_out = p;
            return 1;
        }
        free(p);
    }
    char *sole = find_sole_wky_in_dir(dir);
    if (sole) {
        *entry_out = sole;
        return 1;
    }
    return 0;
}

int wky_resolve_entry(const WkyOpts *o, const WkyProject *proj, char **entry_out,
                      char **used_manifest_out, StrVec *extra_wky_out) {
    *entry_out = NULL;
    *used_manifest_out = NULL;
    int allow_lib = (o->cmd == WKY_CMD_CHECK || o->cmd == WKY_CMD_VERIFY ||
                     o->cmd == WKY_CMD_TEST || o->cmd == WKY_CMD_RELEASE ||
                     o->compile_only || o->shared || o->static_lib);

    if (o->wky_inputs.count == 0) {
        if (proj->has_manifest && proj->pkg_entry) {
            *used_manifest_out = wky_strdup(proj->manifest_path);
            *entry_out = wky_asprintf("%s/%s", proj->root_dir, proj->pkg_entry);
            return 1;
        }
        if (resolve_dir_entry(proj->root_dir ? proj->root_dir : ".", allow_lib,
                              entry_out, used_manifest_out)) {
            return 1;
        }
        fprintf(stderr, "wky: no Whisky source file or wky.toml found in '%s'\n"
                        "  hint: pass a .wky file, a project directory, or run `wky init` to create a project\n",
                proj->root_dir ? proj->root_dir : ".");
        return 0;
    }

    if (o->wky_inputs.count == 1) {
        const char *in = o->wky_inputs.items[0];
        if (wky_is_dir(in)) {
            if (!resolve_dir_entry(in, allow_lib, entry_out, used_manifest_out)) {
                fprintf(stderr, "wky: no wky.toml or entry .wky file found in directory '%s'\n", in);
                return 0;
            }
            return 1;
        }
        if (!wky_file_exists(in)) {
            fprintf(stderr, "wky: source file not found: '%s'\n", in);
            return 0;
        }
        *entry_out = wky_strdup(in);
        return 1;
    }

    /* Multiple .wky inputs: pick entry containing main() (else index 0), bundle the rest. */
    size_t main_idx = 0;
    for (size_t i = 0; i < o->wky_inputs.count; ++i) {
        if (!wky_file_exists(o->wky_inputs.items[i])) {
            fprintf(stderr, "wky: source file not found: '%s'\n", o->wky_inputs.items[i]);
            return 0;
        }
        if (file_contains_main_fn(o->wky_inputs.items[i])) {
            main_idx = i;
            break;
        }
    }
    *entry_out = wky_strdup(o->wky_inputs.items[main_idx]);
    for (size_t i = 0; i < o->wky_inputs.count; ++i) {
        if (i == main_idx) continue;
        sv_push(extra_wky_out, o->wky_inputs.items[i]);
    }
    return 1;
}

static void write_escaped_import(FILE *f, const char *abs_path) {
    fputs("import \"", f);
    for (const char *p = abs_path; *p; ++p) {
        if (*p == '\\' || *p == '"') fputc('\\', f);
        fputc(*p, f);
    }
    fputs("\";\n", f);
}

int wky_write_multi_bundle(const char *build_dir, const char *entry_path,
                           const StrVec *extra_wky, int dry_run, char **bundle_path_out) {
    char *abs_entry = wky_realpath_or_dup(entry_path);
    uint64_t h = wky_fnv1a64(abs_entry, strlen(abs_entry));
    StrVec abs_extras;
    sv_init(&abs_extras);
    for (size_t i = 0; i < extra_wky->count; ++i) {
        char *ae = wky_realpath_or_dup(extra_wky->items[i]);
        h ^= wky_fnv1a64(ae, strlen(ae)) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        sv_push_owned(&abs_extras, ae);
    }

    char *bpath = wky_asprintf("%s/.wky_bundle_%08llx.wky", build_dir,
                               (unsigned long long)(h & 0xffffffffULL));
    if (dry_run) {
        free(abs_entry);
        sv_free(&abs_extras);
        *bundle_path_out = bpath;
        return 1;
    }
    if (!wky_mkdir_p(build_dir)) {
        fprintf(stderr, "wky: cannot create build directory '%s': %s\n", build_dir, strerror(errno));
        free(abs_entry);
        sv_free(&abs_extras);
        free(bpath);
        return 0;
    }

    /* Only rewrite if content changed so mtime stays stable for incremental caching! */
    char *content = NULL;
    size_t csz = 0;
    FILE *mf = open_memstream(&content, &csz);
    if (!mf) {
        free(abs_entry); sv_free(&abs_extras); free(bpath);
        return 0;
    }
    for (size_t i = 0; i < abs_extras.count; ++i)
        write_escaped_import(mf, abs_extras.items[i]);
    write_escaped_import(mf, abs_entry);
    fclose(mf);

    int need_write = 1;
    FILE *ef = fopen(bpath, "rb");
    if (ef) {
        char *existing = malloc(csz + 2);
        if (existing) {
            size_t got = fread(existing, 1, csz + 1, ef);
            if (got == csz && memcmp(existing, content, csz) == 0) need_write = 0;
            free(existing);
        }
        fclose(ef);
    }
    if (need_write) {
        FILE *wf = fopen(bpath, "wb");
        if (!wf) {
            fprintf(stderr, "wky: cannot write multi-file bundle '%s': %s\n", bpath, strerror(errno));
            free(content); free(abs_entry); sv_free(&abs_extras); free(bpath);
            return 0;
        }
        if (csz) fwrite(content, 1, csz, wf);
        fclose(wf);
    }
    free(content);
    free(abs_entry);
    sv_free(&abs_extras);
    *bundle_path_out = bpath;
    return 1;
}

int wky_find_sidecar_policy(const WkyProject *proj, const char *entry_path, char **out_path) {
    *out_path = NULL;
    char *edir = entry_path ? wky_dirname_dup(entry_path) : NULL;
    const char *dirs[2] = { proj && proj->root_dir ? proj->root_dir : ".", edir };
    const char *names[2] = { "policy.toml", "release-policy.toml" };
    for (int di = 0; di < 2; ++di) {
        if (!dirs[di]) continue;
        for (int ni = 0; ni < 2; ++ni) {
            char *cand = wky_asprintf("%s/%s", dirs[di], names[ni]);
            if (wky_file_exists(cand)) {
                free(edir);
                *out_path = cand;
                return 1;
            }
            free(cand);
        }
    }
    free(edir);
    return 0;
}

int wky_find_sidecar_genesis(const char *entry_path, char **out_path) {
    *out_path = NULL;
    if (!entry_path || !wky_has_ext(entry_path, ".wky")) return 0;
    size_t base_len = strlen(entry_path) - 4;
    char *cand = malloc(base_len + 6);
    if (!cand) return 0;
    memcpy(cand, entry_path, base_len);
    strcpy(cand + base_len, ".wgen");
    if (wky_file_exists(cand)) {
        *out_path = cand;
        return 1;
    }
    free(cand);
    return 0;
}

static int cmp_str_ptr(const void *a, const void *b) {
    const char *sa = *(const char *const *)a;
    const char *sb = *(const char *const *)b;
    return strcmp(sa, sb);
}

int wky_discover_test_files(const char *root_dir, StrVec *out_files) {
    char *tdir = wky_asprintf("%s/tests", root_dir ? root_dir : ".");
    DIR *d = opendir(tdir);
    if (!d) { free(tdir); return 0; }
    struct dirent *de;
    while ((de = readdir(d)) != NULL) {
        if (de->d_name[0] == '.') continue;
        if (!wky_has_ext(de->d_name, ".wky")) continue;
        char *full = wky_asprintf("%s/%s", tdir, de->d_name);
        if (wky_file_exists(full) && wky_file_contains_test_attr(full))
            sv_push_owned(out_files, full);
        else
            free(full);
    }
    closedir(d);
    free(tdir);
    if (out_files->count > 1)
        qsort(out_files->items, out_files->count, sizeof(char *), cmp_str_ptr);
    return out_files->count > 0;
}

int wky_rm_rf_safe(const char *path) {
    if (!path || !*path || !strcmp(path, "/") || !strcmp(path, ".") || !strcmp(path, ".."))
        return 0;
    struct stat st;
    if (lstat(path, &st) != 0) return errno == ENOENT ? 1 : 0;
    if (!S_ISDIR(st.st_mode)) return unlink(path) == 0;
    DIR *d = opendir(path);
    if (!d) return 0;
    int ok = 1;
    struct dirent *de;
    while ((de = readdir(d)) != NULL) {
        if (!strcmp(de->d_name, ".") || !strcmp(de->d_name, "..")) continue;
        char *child = wky_asprintf("%s/%s", path, de->d_name);
        if (!wky_rm_rf_safe(child)) ok = 0;
        free(child);
    }
    closedir(d);
    if (rmdir(path) != 0) ok = 0;
    return ok;
}
