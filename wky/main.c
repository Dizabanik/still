#include "wky.h"

#include <ctype.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

static int cmd_version(const WkyOpts *o) {
    printf("wky %s\n", WKY_VERSION);
    char still_path[PATH_MAX];
    if (!wky_find_still(o->still_override, still_path, sizeof(still_path))) {
        fprintf(stderr, "wky: warning: could not locate `still` binary\n");
        return 0;
    }
    char *argv[] = { still_path, "--version", NULL };
    char *out = NULL;
    int code = 0;
    if (wky_spawn_capture_stdout(argv, &out, NULL, &code) && code == 0 && out) {
        size_t n = strlen(out);
        while (n > 0 && (out[n - 1] == '\n' || out[n - 1] == '\r')) out[--n] = '\0';
        printf("%s (%s)\n", out, still_path);
    } else {
        printf("still (%s)\n", still_path);
    }
    free(out);
    return 0;
}

static int cmd_explain(const WkyOpts *o) {
    char still_path[PATH_MAX];
    if (!wky_find_still(o->still_override, still_path, sizeof(still_path))) {
        fprintf(stderr, "wky: cannot locate `still` compiler (set WKY_STILL or pass --still)\n");
        return 2;
    }
    char *argv[] = { still_path, "--explain", (char *)o->explain_code, NULL };
    int code = 0;
    wky_spawn_wait(argv, 0, &code);
    return code;
}

static int cmd_still_passthrough(const WkyOpts *o) {
    char still_path[PATH_MAX];
    if (!wky_find_still(o->still_override, still_path, sizeof(still_path))) {
        fprintf(stderr, "wky: cannot locate `still` compiler (set WKY_STILL or pass --still)\n");
        return 2;
    }
    StrVec argv;
    sv_init(&argv);
    sv_push(&argv, still_path);
    for (size_t i = 0; i < o->extra_flags.count; ++i)
        sv_push(&argv, o->extra_flags.items[i]);
    sv_push(&argv, NULL);
    int code = 0;
    wky_spawn_wait(argv.items, 0, &code);
    sv_free(&argv);
    return code;
}

static int write_text_file(const char *path, const char *content, int force) {
    if (!force && wky_file_exists(path)) {
        fprintf(stderr, "wky init: '%s' already exists (pass --force to overwrite)\n", path);
        return 0;
    }
    FILE *f = fopen(path, "wb");
    if (!f) {
        fprintf(stderr, "wky init: cannot write '%s': %s\n", path, strerror(errno));
        return 0;
    }
    size_t n = strlen(content);
    int ok = (fwrite(content, 1, n, f) == n);
    if (fclose(f) != 0) ok = 0;
    return ok;
}

static int cmd_init(const WkyOpts *o) {
    char *dir_owned = wky_strdup(o->init_name ? o->init_name : ".");
    size_t dlen = strlen(dir_owned);
    while (dlen > 1 && dir_owned[dlen - 1] == '/') dir_owned[--dlen] = '\0';
    const char *dir = dir_owned;
    char *name_owned = NULL;
    if (o->init_name) {
        const char *base = wky_basename_ptr(dir);
        name_owned = wky_strdup((base && *base) ? base : "app");
        if (!wky_mkdir_p(dir)) {
            fprintf(stderr, "wky init: cannot create directory '%s': %s\n", dir, strerror(errno));
            free(name_owned);
            free(dir_owned);
            return 2;
        }
    } else {
        char cwd[PATH_MAX];
        if (getcwd(cwd, sizeof(cwd))) name_owned = wky_strdup(wky_basename_ptr(cwd));
        else name_owned = wky_strdup("app");
    }

    const char *kind = o->init_kind ? o->init_kind : "bin";
    int is_bin = !strcmp(kind, "bin");
    char *pkg_name = NULL;
    if (!strcmp(kind, "spec") && !wky_has_ext(name_owned, "-spec"))
        pkg_name = wky_asprintf("%s-spec", name_owned);
    else if (!strcmp(kind, "impl") && !wky_has_ext(name_owned, "-impl"))
        pkg_name = wky_asprintf("%s-impl", name_owned);
    else
        pkg_name = wky_strdup(name_owned);

    char *spec_base = NULL;
    if (!strcmp(kind, "impl")) {
        size_t nl = strlen(name_owned);
        if (nl > 5 && !strcmp(name_owned + nl - 5, "-impl")) {
            spec_base = malloc(nl - 5 + 1);
            if (!spec_base) {
                fprintf(stderr, "wky: out of memory\n");
                free(pkg_name); free(name_owned); free(dir_owned);
                return 2;
            }
            memcpy(spec_base, name_owned, nl - 5);
            spec_base[nl - 5] = '\0';
        } else {
            spec_base = wky_strdup(name_owned);
        }
    }

    char *src_dir = wky_asprintf("%s/src", dir);
    if (!wky_mkdir_p(src_dir)) {
        fprintf(stderr, "wky init: cannot create '%s': %s\n", src_dir, strerror(errno));
        free(src_dir); free(spec_base); free(pkg_name); free(name_owned); free(dir_owned);
        return 2;
    }

    const char *entry_rel = is_bin ? "src/main.wky" : "src/lib.wky";
    char *toml_path = wky_asprintf("%s/wky.toml", dir);
    char *entry_path = wky_asprintf("%s/%s", dir, entry_rel);
    char *gitignore_path = wky_asprintf("%s/.gitignore", dir);

    char *toml_body = !strcmp(kind, "impl")
        ? wky_asprintf(
            "[package]\n"
            "name = \"%s\"\n"
            "version = \"0.1.0\"\n"
            "kind = \"%s\"\n"
            "entry = \"%s\"\n"
            "spec = \"../%s-spec/wky.toml\"\n",
            pkg_name, kind, entry_rel, spec_base)
        : wky_asprintf(
            "[package]\n"
            "name = \"%s\"\n"
            "version = \"0.1.0\"\n"
            "kind = \"%s\"\n"
            "entry = \"%s\"\n",
            pkg_name, kind, entry_rel);

    char *src_body = is_bin
        ? wky_asprintf(
            "pub fn u64 double_bounded(u64 x) requires x <= 1000000 ensures return == x + x {\n"
            "    return x + x;\n"
            "}\n"
            "pub fn i32 main() {\n"
            "    u64 v = double_bounded(21);\n"
            "    println(\"Hello from %s! (21 * 2 = {v})\");\n"
            "    return 0;\n"
            "}\n", pkg_name)
        : wky_asprintf(
            "pub fn u64 double_bounded(u64 x) requires x <= 1000000 ensures return == x + x {\n"
            "    return x + x;\n"
            "}\n");

    const char *gi_body = ".wky-build/\n.wky-cache/\noutput.o\noutput.bc\noutput.ll\n";

    int ok = write_text_file(toml_path, toml_body, o->force_rebuild) &&
             write_text_file(entry_path, src_body, o->force_rebuild);
    if (ok && (!wky_file_exists(gitignore_path) || o->force_rebuild))
        (void)write_text_file(gitignore_path, gi_body, 1);

    if (ok) {
        printf("Initialized Whisky %s package '%s' in %s\n", kind, pkg_name, dir);
        printf("  manifest: %s\n  entry:    %s\n", toml_path, entry_path);
        if (is_bin) printf("Run `wky run` to verify, build, and execute.\n");
        else printf("Run `wky check` to verify.\n");
    }

    free(toml_body); free(src_body);
    free(toml_path); free(entry_path); free(gitignore_path);
    free(src_dir); free(spec_base); free(pkg_name); free(name_owned); free(dir_owned);
    return ok ? 0 : 1;
}

static int is_lower_hex_n(const char *s, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        char c = s[i];
        if (!((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f'))) return 0;
    }
    return 1;
}

static int is_vc_shard_filename(const char *nm) {
    size_t len = strlen(nm);
    if (len == 68 && is_lower_hex_n(nm, 64) && !strcmp(nm + 64, ".wvc")) return 1;
    if (len >= 71 && nm[0] == '.' && is_lower_hex_n(nm + 1, 64) && !strncmp(nm + 65, ".tmp.", 5)) {
        for (size_t i = 70; i < len; ++i) {
            if (nm[i] < '0' || nm[i] > '9') return 0;
        }
        return 1;
    }
    return 0;
}

static int path_is_same_or_under(const char *path, const char *dir) {
    size_t dlen = strlen(dir);
    if (dlen == 1 && dir[0] == '/') return path[0] == '/';
    return strncmp(path, dir, dlen) == 0 && (path[dlen] == '\0' || path[dlen] == '/');
}

static int sv_contains_str(const StrVec *v, const char *s) {
    for (size_t i = 0; i < v->count; ++i) {
        if (v->items[i] && !strcmp(v->items[i], s)) return 1;
    }
    return 0;
}

static int remove_dir_or_link(const char *path, int dry_run, int verbose) {
    struct stat st;
    if (lstat(path, &st) != 0) return errno == ENOENT ? 1 : 0;
    if (!S_ISDIR(st.st_mode) && !S_ISLNK(st.st_mode)) return 1;
    if (dry_run) {
        printf("would remove %s\n", path);
        return 1;
    }
    if (verbose) fprintf(stderr, "[wky] removing %s\n", path);
    if (!wky_rm_rf_safe(path)) {
        fprintf(stderr, "wky: failed removing '%s': %s\n", path, strerror(errno));
        return 0;
    }
    return 1;
}

static int remove_stray_file(const char *path, int dry_run, int verbose) {
    struct stat st;
    if (lstat(path, &st) != 0) return errno == ENOENT ? 1 : 0;
    if (S_ISDIR(st.st_mode)) return 1;
    if (dry_run) {
        printf("would remove %s\n", path);
        return 1;
    }
    if (verbose) fprintf(stderr, "[wky] removing %s\n", path);
    if (unlink(path) != 0 && errno != ENOENT) {
        fprintf(stderr, "wky: failed removing '%s': %s\n", path, strerror(errno));
        return 0;
    }
    return 1;
}

static int clean_single_dir(const char *dir, int remove_cache, int remove_stray,
                            const WkyOpts *o, StrVec *seen_dirs, StrVec *removed_cache_roots) {
    char *canon = wky_realpath_or_dup(dir);
    if (sv_contains_str(seen_dirs, canon)) {
        free(canon);
        return 1;
    }
    sv_push_owned(seen_dirs, canon);

    int ok = 1;
    char *bdir = wky_asprintf("%s/.wky-build", canon);
    ok &= remove_dir_or_link(bdir, o->dry_run, o->verbose);
    free(bdir);

    if (remove_cache) {
        char *cdir = wky_asprintf("%s/.wky-cache", canon);
        struct stat st;
        char *cdir_real = NULL;
        if (lstat(cdir, &st) == 0 && S_ISDIR(st.st_mode)) {
            cdir_real = wky_realpath_or_dup(cdir);
        }
        int r_ok = remove_dir_or_link(cdir, o->dry_run, o->verbose);
        if (r_ok && cdir_real) sv_push_owned(removed_cache_roots, cdir_real);
        else free(cdir_real);
        ok &= r_ok;
        free(cdir);
    }

    if (remove_stray) {
        static const char *const stray[] = { "output.o", "output.bc", "output.ll", NULL };
        for (int i = 0; stray[i]; ++i) {
            char *fp = wky_asprintf("%s/%s", canon, stray[i]);
            ok &= remove_stray_file(fp, o->dry_run, o->verbose);
            free(fp);
        }
    }
    return ok;
}

static int clean_vc_shard_dir(const char *dir, int dry_run, int verbose,
                              const StrVec *removed_cache_roots) {
    if (!dir || !*dir) return 1;
    char real_buf[PATH_MAX];
    const char *scan_dir = realpath(dir, real_buf) ? real_buf : dir;
    for (size_t i = 0; i < removed_cache_roots->count; ++i) {
        if (path_is_same_or_under(scan_dir, removed_cache_roots->items[i])) return 1;
    }
    DIR *d = opendir(scan_dir);
    if (!d) {
        if (errno == ENOENT || errno == ENOTDIR) return 1;
        fprintf(stderr, "wky: cannot open cache directory '%s': %s\n", dir, strerror(errno));
        return 0;
    }
    int ok = 1;
    struct dirent *de;
    while ((de = readdir(d)) != NULL) {
        if (!is_vc_shard_filename(de->d_name)) continue;
        char *full = wky_asprintf("%s/%s", scan_dir, de->d_name);
        struct stat st;
        if (lstat(full, &st) == 0 && !S_ISDIR(st.st_mode)) {
            if (dry_run) {
                printf("would remove %s\n", full);
            } else {
                if (verbose) fprintf(stderr, "[wky] removing %s\n", full);
                if (unlink(full) != 0 && errno != ENOENT) {
                    fprintf(stderr, "wky: failed removing '%s': %s\n", full, strerror(errno));
                    ok = 0;
                }
            }
        }
        free(full);
    }
    closedir(d);
    return ok;
}

static int cmd_clean(const WkyOpts *o) {
    int is_clear = (o->cmd == WKY_CMD_CLEAR);
    int remove_cache = is_clear || o->clean_all;
    int remove_stray = is_clear;
    StrVec seen_dirs, removed_cache_roots;
    sv_init(&seen_dirs);
    sv_init(&removed_cache_roots);
    int ok = 1;

    if (o->wky_inputs.count == 0) {
        WkyProject proj;
        if (!wky_discover_project(NULL, o->manifest_override, &proj)) {
            sv_free(&seen_dirs);
            sv_free(&removed_cache_roots);
            return 2;
        }
        const char *root = proj.root_dir ? proj.root_dir : ".";
        ok &= clean_single_dir(root, remove_cache, remove_stray, o, &seen_dirs, &removed_cache_roots);
        if (is_clear) {
            char cwd[PATH_MAX];
            if (getcwd(cwd, sizeof(cwd)))
                ok &= clean_single_dir(cwd, 1, 1, o, &seen_dirs, &removed_cache_roots);
        }
        wky_project_free(&proj);
    } else {
        for (size_t i = 0; i < o->wky_inputs.count; ++i) {
            const char *target = o->wky_inputs.items[i];
            struct stat st;
            if (lstat(target, &st) != 0) {
                fprintf(stderr, "wky %s: path not found: '%s'\n", is_clear ? "clear" : "clean", target);
                sv_free(&seen_dirs);
                sv_free(&removed_cache_roots);
                return 2;
            }
            char *tdir = S_ISDIR(st.st_mode) ? wky_strdup(target) : wky_dirname_dup(target);
            WkyProject proj;
            if (!wky_discover_project(tdir, o->manifest_override, &proj)) {
                free(tdir);
                sv_free(&seen_dirs);
                sv_free(&removed_cache_roots);
                return 2;
            }
            if (proj.has_manifest && proj.root_dir) {
                ok &= clean_single_dir(proj.root_dir, remove_cache, remove_stray, o, &seen_dirs, &removed_cache_roots);
                if (is_clear)
                    ok &= clean_single_dir(tdir, 1, 1, o, &seen_dirs, &removed_cache_roots);
            } else {
                ok &= clean_single_dir(tdir, remove_cache, remove_stray, o, &seen_dirs, &removed_cache_roots);
            }
            wky_project_free(&proj);
            free(tdir);
        }
    }

    const char *custom_vc = o->vc_cache_dir ? o->vc_cache_dir
                                            : (remove_cache ? getenv("WKY_VC_CACHE_DIR") : NULL);
    if (custom_vc && *custom_vc) {
        ok &= clean_vc_shard_dir(custom_vc, o->dry_run, o->verbose, &removed_cache_roots);
    }

    sv_free(&seen_dirs);
    sv_free(&removed_cache_roots);
    return ok ? 0 : 1;
}

static void collect_wky_files_rec(const char *path, StrVec *out, int depth) {
    if (depth > 32) return;
    if (wky_file_exists(path)) {
        if (wky_has_ext(path, ".wky")) sv_push(out, path);
        return;
    }
    if (!wky_is_dir(path)) return;
    DIR *d = opendir(path);
    if (!d) return;
    struct dirent *de;
    while ((de = readdir(d)) != NULL) {
        const char *nm = de->d_name;
        if (nm[0] == '.') continue;
        if (!strcmp(nm, "third_party") || !strcmp(nm, "build") || !strncmp(nm, "build-", 6))
            continue;
        char *child = wky_asprintf("%s/%s", path, nm);
        if (wky_is_dir(child)) collect_wky_files_rec(child, out, depth + 1);
        else if (wky_has_ext(nm, ".wky") && wky_file_exists(child)) sv_push(out, child);
        free(child);
    }
    closedir(d);
}

static int atomic_write_same_dir(const char *path, const char *data, size_t len) {
    struct stat st;
    mode_t mode = 0644;
    if (stat(path, &st) == 0) mode = st.st_mode & 0777;
    char *tmpl = wky_asprintf("%s.wkyfmt.XXXXXX", path);
    int fd = mkstemp(tmpl);
    if (fd < 0) { free(tmpl); return 0; }
    (void)fchmod(fd, mode);
    size_t off = 0;
    int ok = 1;
    while (off < len) {
        ssize_t w = write(fd, data + off, len - off);
        if (w > 0) off += (size_t)w;
        else if (errno != EINTR) { ok = 0; break; }
    }
    if (close(fd) != 0) ok = 0;
    if (ok && rename(tmpl, path) != 0) ok = 0;
    if (!ok) unlink(tmpl);
    free(tmpl);
    return ok;
}

static int cmd_fmt(const WkyOpts *o) {
    char still_path[PATH_MAX];
    if (!wky_find_still(o->still_override, still_path, sizeof(still_path))) {
        fprintf(stderr, "wky: cannot locate `still` compiler\n");
        return 2;
    }
    StrVec files;
    sv_init(&files);
    if (o->wky_inputs.count == 0) {
        WkyProject proj;
        if (!wky_discover_project(NULL, o->manifest_override, &proj)) { sv_free(&files); return 2; }
        collect_wky_files_rec(proj.root_dir ? proj.root_dir : ".", &files, 0);
        wky_project_free(&proj);
    } else {
        for (size_t i = 0; i < o->wky_inputs.count; ++i)
            collect_wky_files_rec(o->wky_inputs.items[i], &files, 0);
    }
    if (files.count == 0) {
        fprintf(stderr, "wky fmt: no .wky files found\n");
        sv_free(&files);
        return 0;
    }
    int any_unformatted = 0;
    int any_error = 0;
    for (size_t i = 0; i < files.count; ++i) {
        const char *fp = files.items[i];
        char *argv[] = { still_path, o->fmt_check ? "--format-check" : "--format", (char *)fp, NULL };
        if (o->dry_run) {
            StrVec dv; sv_init(&dv);
            sv_push(&dv, argv[0]); sv_push(&dv, argv[1]); sv_push(&dv, argv[2]); sv_push(&dv, NULL);
            wky_print_cmd(stdout, &dv, "");
            sv_free(&dv);
            continue;
        }
        if (o->fmt_check) {
            int code = 0;
            wky_spawn_wait(argv, 0, &code);
            if (code == 1) {
                fprintf(stderr, "wky fmt: needs formatting: %s\n", fp);
                any_unformatted = 1;
            } else if (code != 0) {
                any_error = 1;
            }
            continue;
        }
        char *formatted = NULL;
        size_t flen = 0;
        int code = 0;
        if (!wky_spawn_capture_stdout(argv, &formatted, &flen, &code) || code != 0) {
            free(formatted);
            any_error = 1;
            continue;
        }
        if (o->fmt_stdout) {
            if (flen) fwrite(formatted, 1, flen, stdout);
            free(formatted);
            continue;
        }
        /* Compare against original and only rewrite if changed. */
        FILE *orig_f = fopen(fp, "rb");
        int changed = 1;
        if (orig_f) {
            char *orig = malloc(flen + 2);
            if (orig) {
                size_t got = fread(orig, 1, flen + 1, orig_f);
                if (got == flen && memcmp(orig, formatted, flen) == 0) changed = 0;
                free(orig);
            }
            fclose(orig_f);
        }
        if (changed) {
            if (!atomic_write_same_dir(fp, formatted, flen)) {
                fprintf(stderr, "wky fmt: failed writing '%s': %s\n", fp, strerror(errno));
                any_error = 1;
            } else if (o->verbose) {
                fprintf(stderr, "[wky] formatted %s\n", fp);
            }
        }
        free(formatted);
    }
    sv_free(&files);
    if (any_error) return 2;
    return any_unformatted ? 1 : 0;
}

static int run_single_target(const WkyOpts *o, const WkyProject *proj, const char *still_path,
                             const char *override_entry, const char *override_manifest,
                             const StrVec *override_extras) {
    char *entry_owned = NULL;
    char *manifest_owned = NULL;
    StrVec extra_wky;
    sv_init(&extra_wky);

    if (override_entry) {
        entry_owned = wky_strdup(override_entry);
        if (override_manifest) manifest_owned = wky_strdup(override_manifest);
        if (override_extras) {
            for (size_t i = 0; i < override_extras->count; ++i)
                sv_push(&extra_wky, override_extras->items[i]);
        }
    } else {
        if (!wky_resolve_entry(o, proj, &entry_owned, &manifest_owned, &extra_wky)) {
            sv_free(&extra_wky);
            return 2;
        }
    }

    const char *root_dir = proj->root_dir ? proj->root_dir : ".";
    char *build_dir = wky_asprintf("%s/.wky-build", root_dir);
    char *default_cache_dir = wky_asprintf("%s/.wky-cache/shards", root_dir);
    char *default_lean_cache_dir = wky_asprintf("%s/.wky-cache/lean_models", root_dir);

    /* Bundle multiple .wky files via a deterministic staging file in .wky-build/. */
    char *still_input = NULL;
    int use_manifest = (manifest_owned != NULL && extra_wky.count == 0);
    if (extra_wky.count > 0) {
        if (!wky_write_multi_bundle(build_dir, entry_owned, &extra_wky, o->dry_run, &still_input)) {
            free(entry_owned); free(manifest_owned); sv_free(&extra_wky);
            free(build_dir); free(default_cache_dir);
            return 2;
        }
        if (o->verbose)
            fprintf(stderr, "[wky] bundled %zu .wky files -> %s\n", extra_wky.count + 1, still_input);
    } else {
        still_input = wky_strdup(entry_owned);
    }

    /* Compile any explicit .c/.cc/.cpp companion files into .wky-build/. */
    StrVec compiled_objs;
    sv_init(&compiled_objs);
    int need_cxx = o->link_cxx;
    for (size_t i = 0; i < o->c_inputs.count; ++i) {
        char *obj = NULL;
        int is_cxx = 0;
        if (!wky_compile_c_companion(build_dir, o->c_inputs.items[i], o->opt_level,
                                     o->debug, o->force_rebuild || o->no_cache,
                                     o->verbose, o->dry_run, &obj, &is_cxx)) {
            free(entry_owned); free(manifest_owned); sv_free(&extra_wky);
            free(build_dir); free(default_cache_dir); free(still_input);
            sv_free(&compiled_objs);
            return 2;
        }
        if (is_cxx) need_cxx = 1;
        sv_push_owned(&compiled_objs, obj);
    }

    int is_check_cmd = (o->cmd == WKY_CMD_CHECK || o->cmd == WKY_CMD_VERIFY || o->has_check_only);
    int is_run_cmd = (o->cmd == WKY_CMD_RUN);
    int is_test_cmd = (o->cmd == WKY_CMD_TEST);
    int is_release_cmd = (o->profile == WKY_VERIFY_RELEASE);
    int is_strict = (o->profile == WKY_VERIFY_STRICT || is_release_cmd);
    int auto_static_lib = 0;
    if (use_manifest && proj->pkg_kind && !is_check_cmd && !is_run_cmd && !is_test_cmd &&
        !o->compile_only && !o->shared && !o->static_lib && !o->has_emit_artifact && !o->has_analysis_only) {
        if (!strcmp(proj->pkg_kind, "spec")) {
            is_check_cmd = 1;
        } else if (!strcmp(proj->pkg_kind, "lib")) {
            auto_static_lib = 1;
        }
    }

    char *stem = (use_manifest && proj->pkg_name) ? wky_strdup(proj->pkg_name) : wky_stem_dup(entry_owned);
    char *out_owned = NULL;
    if (!is_check_cmd && !o->has_analysis_only) {
        if (o->out_path) {
            out_owned = wky_strdup(o->out_path);
        } else if (o->compile_only) {
            out_owned = wky_asprintf("%s.o", stem);
        } else if (auto_static_lib || o->static_lib) {
            out_owned = wky_asprintf("lib%s.a", stem);
        } else if (is_run_cmd) {
            out_owned = wky_asprintf("%s/%s", build_dir, stem);
        } else if (is_test_cmd) {
            out_owned = wky_asprintf("%s/%s.test", build_dir, stem);
        } else if (o->has_emit_artifact) {
            out_owned = wky_asprintf("%s/%s", build_dir, stem);
        } else {
            out_owned = wky_strdup(stem);
        }
    }

    /* Artifact isolation & depfile path inside .wky-build/. */
    uint64_t key_h = wky_fnv1a64(entry_owned, strlen(entry_owned));
    const char *tag = is_release_cmd ? "release" : (is_test_cmd ? "test" : (is_run_cmd ? "run" : "build"));
    char *dep_path = NULL;
    char *stamp_path = NULL;
    int emit_our_deps = (!is_check_cmd && !o->has_emit_deps && !o->has_analysis_only);
    if (emit_our_deps) {
        dep_path = wky_asprintf("%s/%s_%s_%08llx.d", build_dir, stem, tag,
                                (unsigned long long)(key_h & 0xffffffffULL));
        stamp_path = wky_asprintf("%s/%s_%s_%08llx.stamp", build_dir, stem, tag,
                                  (unsigned long long)(key_h & 0xffffffffULL));
    }

    /* Auto-discover sidecars unless disabled via --no-auto. */
    char *auto_policy = NULL;
    char *auto_genesis = NULL;
    char *auto_rel_manifest = NULL;
    if (!o->no_auto) {
        if (is_release_cmd && !o->release_policy &&
            wky_find_sidecar_policy(proj, entry_owned, &auto_policy)) {
            if (o->verbose) fprintf(stderr, "[wky] auto-loaded release policy: %s\n", auto_policy);
        }
        if (!o->genesis_file && o->profile != WKY_VERIFY_DRAFT &&
            wky_find_sidecar_genesis(entry_owned, &auto_genesis)) {
            if (o->verbose) fprintf(stderr, "[wky] auto-loaded genesis spec: %s\n", auto_genesis);
        }
    }
    if (is_release_cmd && !o->release_manifest && out_owned) {
        auto_rel_manifest = wky_asprintf("%s.release.json", out_owned);
        if (o->verbose) fprintf(stderr, "[wky] auto release manifest: %s\n", auto_rel_manifest);
    }

    /* Auto-augment PATH for cvc5/ethos/Cpc.eo when strict CPC replay is requested. */
    if ((is_strict || o->vir_check) && !o->dry_run)
        wky_setup_strict_tool_env(still_path, o->verbose);

    /* Build final `still` command line cleanly with zero duplicate/conflicting flags. */
    StrVec argv;
    sv_init(&argv);
    sv_push(&argv, still_path);

    switch (o->profile) {
    case WKY_VERIFY_RELEASE:
        sv_push(&argv, "--release");
        break;
    case WKY_VERIFY_STRICT:
        sv_push(&argv, "--strict-cert");
        sv_push(&argv, "--verify-all");
        break;
    case WKY_VERIFY_DEFAULT_ALL:
        sv_push(&argv, "--verify-all");
        break;
    case WKY_VERIFY_CONTRACTS:
        sv_push(&argv, "--verify-contracts");
        break;
    case WKY_VERIFY_DRAFT:
        sv_push(&argv, "--draft");
        break;
    }

    if (o->vir_check) sv_push(&argv, "--vir-check");
    if (o->vir_math_int) sv_push(&argv, "--vir-math-int");

    /* Post-optimization asm-gate: enabled by default on codegen builds (except --draft / --no-asm-gate). */
    int want_asm_gate = (!is_release_cmd && !is_check_cmd && !o->has_analysis_only &&
                         o->profile != WKY_VERIFY_DRAFT && !o->no_asm_gate) || o->force_asm_gate;
    if (want_asm_gate) sv_push(&argv, "--asm-gate");

    /* Bounds checking: always explicit `safe` unless user overrode it. */
    if (o->bounds_check) {
        char *bf = wky_asprintf("--bounds-check=%s", o->bounds_check);
        sv_push_owned(&argv, bf);
    } else {
        sv_push(&argv, "--bounds-check=safe");
    }

    /* Optimization & debug flags. */
    int eff_opt = o->opt_level >= 0 ? o->opt_level : (o->debug ? 0 : 2);
    if (eff_opt < 0) eff_opt = 0;
    if (eff_opt > 3) eff_opt = 3;
    char opt_buf[16];
    snprintf(opt_buf, sizeof(opt_buf), "-O%d", eff_opt);
    sv_push(&argv, opt_buf);
    if (o->debug) sv_push(&argv, "-g");
    if (o->lto) sv_push(&argv, "--lto");
    if (o->target_cpu) {
        char *cf = wky_asprintf("--target-cpu=%s", o->target_cpu);
        sv_push_owned(&argv, cf);
    }

    /* VC cache & Lean fallback cache management (strict/release disable cache in still itself). */
    const char *eff_lean_fb = o->lean_fallback ? o->lean_fallback
        : (o->profile == WKY_VERIFY_DRAFT ? "off" : "auto");
    if (eff_lean_fb && *eff_lean_fb) {
        char *lf = wky_asprintf("--lean-fallback=%s", eff_lean_fb);
        sv_push_owned(&argv, lf);
    }
    if (o->no_cache) {
        sv_push(&argv, "--no-vc-cache");
        sv_push(&argv, "--no-lean-cache");
    } else if (!is_strict) {
        const char *cdir = o->vc_cache_dir ? o->vc_cache_dir : default_cache_dir;
        char *cf = wky_asprintf("--vc-cache-dir=%s", cdir);
        sv_push_owned(&argv, cf);
        const char *ldir = o->lean_model_cache ? o->lean_model_cache : default_lean_cache_dir;
        sv_push(&argv, "--lean-model-cache");
        sv_push(&argv, ldir);
    } else if (o->lean_model_cache) {
        sv_push(&argv, "--lean-model-cache");
        sv_push(&argv, o->lean_model_cache);
    }

    /* Diagnostic & verification reporting flags. */
    if (o->cmd == WKY_CMD_VERIFY) {
        sv_push(&argv, "--verify-inventory");
        sv_push(&argv, "--explain-contracts");
        if (!is_strict && !o->no_cache) sv_push(&argv, "--vc-cache-stats");
    } else {
        if (o->verify_inventory) sv_push(&argv, "--verify-inventory");
        if (o->explain_contracts) sv_push(&argv, "--explain-contracts");
        if (o->vc_cache_stats) sv_push(&argv, "--vc-cache-stats");
    }
    if (o->explain_facts) sv_push(&argv, "--explain-facts");
    if (o->diag_json) sv_push(&argv, "--diag-json");

    /* Release policy, release manifest, genesis sidecar. */
    const char *eff_policy = o->release_policy ? o->release_policy : auto_policy;
    if (eff_policy) {
        sv_push(&argv, "--release-policy");
        sv_push(&argv, eff_policy);
    }
    const char *eff_rel_manifest = o->release_manifest ? o->release_manifest : auto_rel_manifest;
    if (eff_rel_manifest) {
        sv_push(&argv, "--emit-release-manifest");
        sv_push(&argv, eff_rel_manifest);
    }
    const char *eff_genesis = o->genesis_file ? o->genesis_file : auto_genesis;
    if (eff_genesis) {
        sv_push(&argv, "--genesis-file");
        sv_push(&argv, eff_genesis);
    }

    /* Output mode flags. */
    if (is_check_cmd) sv_push(&argv, "--check");
    if (is_test_cmd) sv_push(&argv, "--test");
    if (o->compile_only) sv_push(&argv, "-c");
    if (o->shared) sv_push(&argv, "--shared");
    if (o->static_lib || auto_static_lib) sv_push(&argv, "--static-library");
    if (emit_our_deps) {
        sv_push(&argv, "--emit-deps");
        sv_push(&argv, dep_path);
    }
    if (out_owned) {
        if (o->compile_only && !o->has_emit_obj) {
            sv_push(&argv, "--emit-obj");
            sv_push(&argv, out_owned);
        } else {
            sv_push(&argv, "-o");
            sv_push(&argv, out_owned);
        }
    }

    /* Native companion inputs. */
    for (size_t i = 0; i < o->obj_inputs.count; ++i) {
        sv_push(&argv, "--link-object");
        sv_push(&argv, o->obj_inputs.items[i]);
    }
    for (size_t i = 0; i < compiled_objs.count; ++i) {
        sv_push(&argv, "--link-object");
        sv_push(&argv, compiled_objs.items[i]);
    }
    for (size_t i = 0; i < o->bc_inputs.count; ++i) {
        sv_push(&argv, "--link-bitcode");
        sv_push(&argv, o->bc_inputs.items[i]);
    }
    if (need_cxx) sv_push(&argv, "--link-c++");

    /* Forward all user-provided extra still flags cleanly. */
    for (size_t i = 0; i < o->extra_flags.count; ++i)
        sv_push(&argv, o->extra_flags.items[i]);

    /* Target manifest or source file. */
    if (use_manifest) {
        sv_push(&argv, "--manifest");
        sv_push(&argv, manifest_owned);
    } else {
        sv_push(&argv, still_input);
    }
    sv_push(&argv, NULL);

    if (o->dry_run) {
        wky_print_cmd(stdout, &argv, "");
        sv_free(&argv);
        free(entry_owned); free(manifest_owned); sv_free(&extra_wky);
        free(build_dir); free(default_cache_dir); free(default_lean_cache_dir); free(still_input);
        sv_free(&compiled_objs); free(stem); free(out_owned);
        free(dep_path); free(stamp_path);
        free(auto_policy); free(auto_genesis); free(auto_rel_manifest);
        return 0;
    }

    /* Ensure .wky-build/ exists before running still (for depfile/run binary). */
    if (emit_our_deps || is_run_cmd || is_test_cmd) {
        if (!wky_mkdir_p(build_dir)) {
            fprintf(stderr, "wky: cannot create build directory '%s': %s\n", build_dir, strerror(errno));
            sv_free(&argv);
            free(entry_owned); free(manifest_owned); sv_free(&extra_wky);
            free(build_dir); free(default_cache_dir); free(default_lean_cache_dir); free(still_input);
            sv_free(&compiled_objs); free(stem); free(out_owned);
            free(dep_path); free(stamp_path);
            free(auto_policy); free(auto_genesis); free(auto_rel_manifest);
            return 2;
        }
    }

    /* Smart incremental build skip (strictly disabled for strict/release/force/no-cache/reporting). */
    int allow_skip = (!o->force_rebuild && !o->no_cache && !is_strict && !is_check_cmd &&
                      !o->verify_inventory && !o->explain_contracts && !o->explain_facts &&
                      !o->vc_cache_stats && !o->vir_check && !o->has_analysis_only &&
                      out_owned && dep_path && stamp_path);
    int skipped = 0;
    if (allow_skip) {
        StrVec extra_check;
        sv_init(&extra_check);
        for (size_t i = 0; i < o->obj_inputs.count; ++i) sv_push(&extra_check, o->obj_inputs.items[i]);
        for (size_t i = 0; i < compiled_objs.count; ++i) sv_push(&extra_check, compiled_objs.items[i]);
        for (size_t i = 0; i < o->bc_inputs.count; ++i) sv_push(&extra_check, o->bc_inputs.items[i]);
        if (eff_genesis) sv_push(&extra_check, eff_genesis);
        {
            char *edir = wky_dirname_dup(entry_owned);
            char *estem = wky_stem_dup(entry_owned);
            char *pl1 = wky_asprintf("%s/%s.proof.lean", edir, estem);
            char *pl2 = wky_asprintf("%s/%s.lean", edir, estem);
            if (wky_file_exists(pl1)) sv_push_owned(&extra_check, pl1); else free(pl1);
            if (wky_file_exists(pl2)) sv_push_owned(&extra_check, pl2); else free(pl2);
            free(estem); free(edir);
        }
        if (wky_is_build_fresh(out_owned, dep_path, stamp_path, still_path, &argv,
                               use_manifest ? manifest_owned : NULL, &extra_check)) {
            skipped = 1;
            if (o->verbose) fprintf(stderr, "[wky] up-to-date: %s\n", out_owned);
        }
        sv_free(&extra_check);
    }

    int exit_code = 0;
    if (!skipped) {
        if (o->verbose) wky_print_cmd(stderr, &argv, "[wky] exec:");
        /* Keep `wky run` / `wky test` stdout clean so compiler inventory doesn't mix with program stdout. */
        int quiet_still = o->quiet || ((is_run_cmd || is_test_cmd) &&
                                       !o->verbose && !o->verify_inventory &&
                                       !o->explain_contracts && !o->diag_json);
        if (!wky_spawn_wait(argv.items, quiet_still, &exit_code)) exit_code = 2;
        if (exit_code == 0 && stamp_path)
            (void)wky_write_build_stamp(stamp_path, still_path, &argv);
    }

    /* Execute the compiled binary for `wky run` and `wky test`. */
    if (exit_code == 0 && (is_run_cmd || is_test_cmd) && out_owned) {
        StrVec rargv;
        sv_init(&rargv);
        char *exec_path = strchr(out_owned, '/') ? wky_strdup(out_owned)
                                                 : wky_asprintf("./%s", out_owned);
        sv_push_owned(&rargv, exec_path);
        for (size_t i = 0; i < o->run_args.count; ++i)
            sv_push(&rargv, o->run_args.items[i]);
        sv_push(&rargv, NULL);
        if (o->verbose) wky_print_cmd(stderr, &rargv, "[wky] run:");
        wky_spawn_wait(rargv.items, 0, &exit_code);
        sv_free(&rargv);
    }

    sv_free(&argv);
    free(entry_owned); free(manifest_owned); sv_free(&extra_wky);
    free(build_dir); free(default_cache_dir); free(default_lean_cache_dir); free(still_input);
    sv_free(&compiled_objs); free(stem); free(out_owned);
    free(dep_path); free(stamp_path);
    free(auto_policy); free(auto_genesis); free(auto_rel_manifest);
    return exit_code;
}

static int cmd_compile_pipeline(const WkyOpts *o) {
    char still_path[PATH_MAX];
    if (!wky_find_still(o->still_override, still_path, sizeof(still_path))) {
        fprintf(stderr, "wky: cannot locate `still` compiler (set WKY_STILL or pass --still)\n");
        return 2;
    }

    const char *start_dir = NULL;
    char *start_owned = NULL;
    if (o->wky_inputs.count >= 1) {
        if (wky_is_dir(o->wky_inputs.items[0])) start_dir = o->wky_inputs.items[0];
        else if (wky_file_exists(o->wky_inputs.items[0])) {
            start_owned = wky_dirname_dup(o->wky_inputs.items[0]);
            start_dir = start_owned;
        }
    }

    WkyProject proj;
    if (!wky_discover_project(start_dir, o->manifest_override, &proj)) {
        free(start_owned);
        return 2;
    }
    free(start_owned);

    /* `wky test` with no explicit files: test entry if it contains `@test`, else run all files in `tests/` with `@test`. */
    if (o->cmd == WKY_CMD_TEST && o->wky_inputs.count == 0) {
        char *proj_entry = (proj.has_manifest && proj.pkg_entry)
            ? wky_asprintf("%s/%s", proj.root_dir, proj.pkg_entry) : NULL;
        int entry_has_tests = proj_entry && wky_file_exists(proj_entry) &&
                              wky_file_contains_test_attr(proj_entry);
        if (!entry_has_tests) {
            StrVec tfiles;
            sv_init(&tfiles);
            if (wky_discover_test_files(proj.root_dir, &tfiles)) {
                int failed = 0;
                for (size_t i = 0; i < tfiles.count; ++i) {
                    if (!o->quiet) printf("[wky test] %s\n", tfiles.items[i]);
                    int rc = run_single_target(o, &proj, still_path, tfiles.items[i], NULL, NULL);
                    if (rc != 0) failed++;
                }
                if (!o->quiet && !o->dry_run)
                    printf("[wky test] %zu/%zu test files passed\n", tfiles.count - (size_t)failed, tfiles.count);
                sv_free(&tfiles);
                free(proj_entry);
                wky_project_free(&proj);
                return failed ? 1 : 0;
            }
            sv_free(&tfiles);
        }
        free(proj_entry);
    }

    int rc = run_single_target(o, &proj, still_path, NULL, NULL, NULL);
    wky_project_free(&proj);
    return rc;
}

int main(int argc, char **argv) {
    WkyOpts opts;
    if (!wky_parse_args(argc, argv, &opts)) {
        wky_opts_free(&opts);
        return 2;
    }

    int rc = 0;
    switch (opts.cmd) {
    case WKY_CMD_HELP:
    case WKY_CMD_NONE:
        wky_print_usage(argv[0], opts.help_topic);
        rc = 0;
        break;
    case WKY_CMD_VERSION:
        rc = cmd_version(&opts);
        break;
    case WKY_CMD_EXPLAIN:
        rc = cmd_explain(&opts);
        break;
    case WKY_CMD_STILL:
        rc = cmd_still_passthrough(&opts);
        break;
    case WKY_CMD_INIT:
        rc = cmd_init(&opts);
        break;
    case WKY_CMD_CLEAN:
    case WKY_CMD_CLEAR:
        rc = cmd_clean(&opts);
        break;
    case WKY_CMD_FMT:
        rc = cmd_fmt(&opts);
        break;
    case WKY_CMD_BUILD:
    case WKY_CMD_RUN:
    case WKY_CMD_CHECK:
    case WKY_CMD_TEST:
    case WKY_CMD_VERIFY:
    case WKY_CMD_RELEASE:
        rc = cmd_compile_pipeline(&opts);
        break;
    }

    wky_opts_free(&opts);
    return rc;
}
