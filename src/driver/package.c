#include "still/package.h"
#include "still/driver.h"
#include "support/sha256.h"
#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static char *trim(char *s) {
    while (*s && isspace((unsigned char)*s)) ++s;
    size_t n = strlen(s);
    while (n && isspace((unsigned char)s[n - 1])) s[--n] = '\0';
    return s;
}

static int has_parent_escape(const char *rel) {
    if (!rel || !*rel) return 1;
    if (rel[0] == '/') return 1;
    const char *p = rel;
    while (*p) {
        if (p[0] == '.' && p[1] == '.' && (p[2] == '/' || p[2] == '\0')) return 1;
        while (*p && *p != '/') ++p;
        if (*p == '/') ++p;
    }
    return 0;
}

static int parse_quoted(Arena *arena, char *val, const char **out) {
    val = trim(val);
    size_t n = strlen(val);
    if (n < 2 || val[0] != '"' || val[n - 1] != '"') return 0;
    val[n - 1] = '\0';
    char *inner = val + 1;
    if (!*inner || strchr(inner, '"') || strchr(inner, '\n')) return 0;
    *out = arena_strdup(arena, inner);
    return 1;
}

static void fail_msg(char *err_buf, size_t err_cap, int line_no, const char *msg) {
    if (!err_buf || !err_cap) return;
    if (line_no > 0) snprintf(err_buf, err_cap, "line %d: %s", line_no, msg);
    else snprintf(err_buf, err_cap, "%s", msg);
}

int wky_package_load(Arena *arena, const char *manifest_path, WkyPackage *out,
                     char *err_buf, size_t err_cap) {
    memset(out, 0, sizeof(*out));
    char *text = read_file(manifest_path);
    still_sha256_hex((const unsigned char *)text, strlen(text), out->manifest_hash_hex);

    int section = 0; /* 0 = none, 1 = [package], 2 = [dependencies] */
    int seen_name = 0, seen_version = 0, seen_kind = 0, seen_entry = 0, seen_spec = 0;
    char *cursor = text;
    int line_no = 0;
    int ok = 1;

    while (*cursor && ok) {
        ++line_no;
        char *line = cursor;
        char *nl = strchr(cursor, '\n');
        if (nl) { *nl = '\0'; cursor = nl + 1; }
        else cursor += strlen(cursor);

        /* Strip comments outside quotes. */
        int in_q = 0;
        for (char *p = line; *p; ++p) {
            if (*p == '"') in_q = !in_q;
            else if (*p == '#' && !in_q) { *p = '\0'; break; }
        }
        line = trim(line);
        if (!*line) continue;

        if (line[0] == '[') {
            size_t n = strlen(line);
            if (line[n - 1] != ']') {
                fail_msg(err_buf, err_cap, line_no, "malformed TOML section header");
                ok = 0; break;
            }
            if (!strcmp(line, "[package]")) section = 1;
            else if (!strcmp(line, "[dependencies]")) section = 2;
            else {
                fail_msg(err_buf, err_cap, line_no, "unknown section in wky.toml (expected [package] or [dependencies])");
                ok = 0; break;
            }
            continue;
        }

        char *eq = strchr(line, '=');
        if (!eq) {
            fail_msg(err_buf, err_cap, line_no, "expected key = \"value\" in wky.toml");
            ok = 0; break;
        }
        *eq = '\0';
        char *key = trim(line);
        char *raw_val = trim(eq + 1);
        const char *val = NULL;
        if (!*key || !parse_quoted(arena, raw_val, &val)) {
            fail_msg(err_buf, err_cap, line_no, "wky.toml expects non-empty keys and quoted string values");
            ok = 0; break;
        }

        if (section == 1) {
            if (!strcmp(key, "name")) {
                if (seen_name++) { fail_msg(err_buf, err_cap, line_no, "duplicate package.name"); ok = 0; break; }
                out->name = val;
            } else if (!strcmp(key, "version")) {
                if (seen_version++) { fail_msg(err_buf, err_cap, line_no, "duplicate package.version"); ok = 0; break; }
                out->version = val;
            } else if (!strcmp(key, "entry")) {
                if (seen_entry++) { fail_msg(err_buf, err_cap, line_no, "duplicate package.entry"); ok = 0; break; }
                if (has_parent_escape(val)) {
                    fail_msg(err_buf, err_cap, line_no, "package.entry must stay inside the package directory");
                    ok = 0; break;
                }
                out->entry = val;
            } else if (!strcmp(key, "spec")) {
                if (seen_spec++) { fail_msg(err_buf, err_cap, line_no, "duplicate package.spec"); ok = 0; break; }
                out->spec_path = val;
            } else if (!strcmp(key, "kind")) {
                if (seen_kind++) { fail_msg(err_buf, err_cap, line_no, "duplicate package.kind"); ok = 0; break; }
                if (!strcmp(val, "bin")) out->kind = WKY_PKG_BIN;
                else if (!strcmp(val, "lib")) out->kind = WKY_PKG_LIB;
                else if (!strcmp(val, "spec")) out->kind = WKY_PKG_SPEC;
                else if (!strcmp(val, "impl")) out->kind = WKY_PKG_IMPL;
                else {
                    fail_msg(err_buf, err_cap, line_no, "package.kind must be bin, lib, spec, or impl");
                    ok = 0; break;
                }
            } else {
                fail_msg(err_buf, err_cap, line_no, "unknown key in [package]");
                ok = 0; break;
            }
        } else if (section == 2) {
            for (WkyPkgDep *d = out->deps; d; d = d->next) {
                if (!strcmp(d->name, key)) {
                    fail_msg(err_buf, err_cap, line_no, "duplicate dependency key in [dependencies]");
                    ok = 0; break;
                }
            }
            if (!ok) break;
            WkyPkgDep *dep = arena_alloc(arena, sizeof(*dep));
            dep->name = arena_strdup(arena, key);
            dep->path = val;
            size_t kn = strlen(key);
            dep->is_spec = (kn > 5 && !strcmp(key + kn - 5, "-spec"));
            if (out->kind == WKY_PKG_SPEC && !dep->is_spec) {
                fail_msg(err_buf, err_cap, line_no, "spec package may depend only on other *-spec packages");
                ok = 0; break;
            }
            dep->next = out->deps;
            out->deps = dep;
            out->dep_count++;
        } else {
            fail_msg(err_buf, err_cap, line_no, "key outside [package] or [dependencies] section");
            ok = 0; break;
        }
    }

    free(text);
    if (!ok) return 0;
    if (!seen_name || !seen_version || !seen_entry || !seen_kind) {
        fail_msg(err_buf, err_cap, 0, "wky.toml [package] requires name, version, kind, and entry");
        return 0;
    }
    if (out->kind == WKY_PKG_SPEC) {
        size_t n = strlen(out->name);
        if (n <= 5 || strcmp(out->name + n - 5, "-spec") != 0) {
            fail_msg(err_buf, err_cap, 0, "spec packages must be named '*-spec'");
            return 0;
        }
    } else if (out->kind == WKY_PKG_IMPL) {
        size_t n = strlen(out->name);
        if (n <= 5 || strcmp(out->name + n - 5, "-impl") != 0) {
            fail_msg(err_buf, err_cap, 0, "impl packages must be named '*-impl'");
            return 0;
        }
        if (!out->spec_path) {
            fail_msg(err_buf, err_cap, 0, "impl package must declare package.spec pointing to its *-spec package");
            return 0;
        }
    }
    return 1;
}
