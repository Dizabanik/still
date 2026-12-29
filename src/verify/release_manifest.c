#include "still/release_manifest.h"
#include "still/contract_check.h"
#include "still/diagnostics.h"
#include "support/sha256.h"
#include <ctype.h>
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static char *rm_trim(char *s) {
    while (*s && isspace((unsigned char)*s)) s++;
    size_t n = strlen(s);
    while (n && isspace((unsigned char)s[n - 1])) s[--n] = '\0';
    return s;
}

static char *rm_unquote(char *s) {
    s = rm_trim(s);
    size_t n = strlen(s);
    if (n >= 2 && s[0] == '"' && s[n - 1] == '"') {
        s[n - 1] = '\0';
        return s + 1;
    }
    return s;
}

static int rm_parse_bool(const char *val, int *out) {
    if (!strcmp(val, "true") || !strcmp(val, "1")) { *out = 1; return 1; }
    if (!strcmp(val, "false") || !strcmp(val, "0")) { *out = 0; return 1; }
    return 0;
}

static int rm_parse_effect_name(const char *tok, uint32_t *bit) {
    if (!strcmp(tok, "pure") || !strcmp(tok, "none")) { *bit = WKY_EFF_PURE; return 1; }
    if (!strcmp(tok, "alloc"))    { *bit = WKY_EFF_ALLOC;    return 1; }
    if (!strcmp(tok, "stdout"))   { *bit = WKY_EFF_STDOUT;   return 1; }
    if (!strcmp(tok, "stderr"))   { *bit = WKY_EFF_STDERR;   return 1; }
    if (!strcmp(tok, "fs"))       { *bit = WKY_EFF_FS;       return 1; }
    if (!strcmp(tok, "net"))      { *bit = WKY_EFF_NET;      return 1; }
    if (!strcmp(tok, "io"))       { *bit = WKY_EFF_IO;       return 1; }
    if (!strcmp(tok, "clock"))    { *bit = WKY_EFF_CLOCK;    return 1; }
    if (!strcmp(tok, "metrics"))  { *bit = WKY_EFF_METRICS;  return 1; }
    if (!strcmp(tok, "ffi"))      { *bit = WKY_EFF_FFI;      return 1; }
    if (!strcmp(tok, "sync"))     { *bit = WKY_EFF_SYNC;     return 1; }
    if (!strcmp(tok, "syscall"))  { *bit = WKY_EFF_SYSCALL;  return 1; }
    if (!strcmp(tok, "blocking")) { *bit = WKY_EFF_BLOCKING; return 1; }
    if (!strcmp(tok, "global"))   { *bit = WKY_EFF_GLOBAL;   return 1; }
    return 0;
}

static int rm_sha256_file(const char *path, char out_hex[65], uint64_t *size_out) {
    if (size_out) *size_out = 0;
    if (!path || !path[0]) { out_hex[0] = '\0'; return 0; }
    FILE *f = fopen(path, "rb");
    if (!f) { out_hex[0] = '\0'; return 0; }
    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return 0; }
    long sz = ftell(f);
    if (sz < 0) { fclose(f); return 0; }
    if (fseek(f, 0, SEEK_SET) != 0) { fclose(f); return 0; }
    unsigned char *buf = sz > 0 ? malloc((size_t)sz) : NULL;
    if (sz > 0 && !buf) { fclose(f); return 0; }
    if (sz > 0 && fread(buf, 1, (size_t)sz, f) != (size_t)sz) {
        free(buf);
        fclose(f);
        return 0;
    }
    fclose(f);
    still_sha256_hex(buf ? buf : (const unsigned char *)"", (size_t)sz, out_hex);
    free(buf);
    if (size_out) *size_out = (uint64_t)sz;
    return 1;
}

static const char *rm_host_abi(const MirModule *mod, const char *target_triple) {
    if (target_triple && target_triple[0]) return target_triple;
    if (mod && mod->target_abi && mod->target_abi[0]) return mod->target_abi;
#if defined(__aarch64__) || defined(_M_ARM64)
#  define RM_ARCH "arm64"
#elif defined(__x86_64__) || defined(_M_X64)
#  define RM_ARCH "x86_64"
#else
#  define RM_ARCH "other"
#endif
#if defined(__APPLE__)
#  define RM_OS "darwin"
#elif defined(__linux__)
#  define RM_OS "linux"
#else
#  define RM_OS "other"
#endif
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__
#  define RM_END "be"
#else
#  define RM_END "le"
#endif
    return RM_ARCH "-" RM_OS "-lp64-" RM_END;
#undef RM_ARCH
#undef RM_OS
#undef RM_END
}

static int rm_is_extern_approved(const WkyReleasePolicy *pol, const char *name) {
    if (!pol || !name) return 0;
    for (uint32_t i = 0; i < pol->approved_extern_count; ++i) {
        if (!strcmp(pol->approved_externs[i], name)) return 1;
    }
    return 0;
}

int wky_release_policy_load(Arena *arena, const char *path,
                            WkyReleasePolicy *out,
                            char *err_buf, size_t err_cap) {
    memset(out, 0, sizeof(*out));
    if (!path || !path[0]) {
        snprintf(err_buf, err_cap, "empty release policy path");
        return 0;
    }
    FILE *f = fopen(path, "rb");
    if (!f) {
        snprintf(err_buf, err_cap, "cannot open release policy '%s': %s", path, strerror(errno));
        return 0;
    }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (sz < 0 || sz > 1024 * 1024) {
        fclose(f);
        snprintf(err_buf, err_cap, "release policy '%s' has invalid size", path);
        return 0;
    }
    char *raw = malloc((size_t)sz + 1);
    if (!raw) { fclose(f); snprintf(err_buf, err_cap, "out of memory"); return 0; }
    size_t got = sz > 0 ? fread(raw, 1, (size_t)sz, f) : 0;
    fclose(f);
    raw[got] = '\0';
    out->path = arena_strdup(arena, path);
    still_sha256_hex((const unsigned char *)raw, got, out->sha256_hex);

    char *cur = raw;
    uint32_t lineno = 0;
    while (*cur) {
        lineno++;
        char *nl = strchr(cur, '\n');
        if (nl) *nl = '\0';
        char *hash = strchr(cur, '#');
        if (hash) *hash = '\0';
        char *line = rm_trim(cur);
        if (!*line || (line[0] == '[' && line[strlen(line) - 1] == ']')) {
            if (!nl) break;
            cur = nl + 1;
            continue;
        }
        char *eq = strchr(line, '=');
        if (!eq) {
            snprintf(err_buf, err_cap, "%s:%u: expected 'key = value'", path, lineno);
            free(raw);
            return 0;
        }
        *eq = '\0';
        char *key = rm_trim(line);
        char *val = rm_trim(eq + 1);
        if (!strcmp(key, "max_stack_bytes")) {
            char *end = NULL;
            errno = 0;
            unsigned long long n = strtoull(val, &end, 10);
            if (errno || !val[0] || (end && *rm_trim(end) != '\0')) {
                snprintf(err_buf, err_cap, "%s:%u: invalid max_stack_bytes '%s'", path, lineno, val);
                free(raw);
                return 0;
            }
            out->has_max_stack_bytes = 1;
            out->max_stack_bytes = (uint64_t)n;
        } else if (!strcmp(key, "owner")) {
            out->owner = arena_strdup(arena, rm_unquote(val));
        } else if (!strcmp(key, "allow_trusted_extern")) {
            if (!rm_parse_bool(val, &out->allow_trusted_extern)) goto bad_bool;
        } else if (!strcmp(key, "allow_unsafe")) {
            if (!rm_parse_bool(val, &out->allow_unsafe)) goto bad_bool;
        } else if (!strcmp(key, "allow_abort_on_oom")) {
            if (!rm_parse_bool(val, &out->allow_abort_on_oom)) goto bad_bool;
        } else if (!strcmp(key, "allow_draft")) {
            if (!rm_parse_bool(val, &out->allow_draft)) goto bad_bool;
        } else if (!strcmp(key, "allow_asm_verified")) {
            if (!rm_parse_bool(val, &out->allow_asm_verified)) goto bad_bool;
        } else if (!strcmp(key, "forbid_incomplete_generics")) {
            if (!rm_parse_bool(val, &out->forbid_incomplete_generics)) goto bad_bool;
        } else if (!strcmp(key, "allow_effects")) {
            out->has_allow_effects = 1;
            out->allow_effects_mask = 0;
            if (val[0] == '[' && val[strlen(val) - 1] == ']') {
                val[strlen(val) - 1] = '\0';
                val++;
            }
            char *tok = strtok(val, ",");
            while (tok) {
                char *t = rm_unquote(tok);
                if (t[0]) {
                    uint32_t bit = 0;
                    if (!rm_parse_effect_name(t, &bit)) {
                        snprintf(err_buf, err_cap, "%s:%u: unknown effect '%s'", path, lineno, t);
                        free(raw);
                        return 0;
                    }
                    out->allow_effects_mask |= bit;
                }
                tok = strtok(NULL, ",");
            }
        } else if (!strcmp(key, "approved_externs")) {
            if (val[0] == '[' && val[strlen(val) - 1] == ']') {
                val[strlen(val) - 1] = '\0';
                val++;
            }
            char *tok = strtok(val, ",");
            while (tok) {
                char *t = rm_unquote(tok);
                if (t[0]) {
                    if (out->approved_extern_count >= 64u) {
                        snprintf(err_buf, err_cap, "%s:%u: approved_externs exceeds 64 entries", path, lineno);
                        free(raw);
                        return 0;
                    }
                    out->approved_externs[out->approved_extern_count++] = arena_strdup(arena, t);
                }
                tok = strtok(NULL, ",");
            }
        } else {
            snprintf(err_buf, err_cap, "%s:%u: unknown policy key '%s'", path, lineno, key);
            free(raw);
            return 0;
        }
        if (!nl) break;
        cur = nl + 1;
        continue;
bad_bool:
        snprintf(err_buf, err_cap, "%s:%u: expected boolean for '%s'", path, lineno, key);
        free(raw);
        return 0;
    }
    free(raw);
    return 1;
}

typedef struct {
    const char **items;
    uint32_t count;
    uint32_t cap;
} ViolationVec;

static void rm_push_violation(Arena *arena, ViolationVec *v, const char *msg) {
    if (v->count == v->cap) {
        uint32_t nc = v->cap ? v->cap * 2u : 16u;
        const char **ni = arena_alloc(arena, sizeof(*ni) * nc);
        if (v->count) memcpy(ni, v->items, sizeof(*ni) * v->count);
        v->items = ni;
        v->cap = nc;
    }
    v->items[v->count++] = arena_strdup(arena, msg);
}

static int rm_any_eq(const WkyFuncEvidence *e, WkyPropStatus s) {
    return e->no_abort == s || e->total == s || e->fallible_alloc == s ||
           e->contracts == s || e->depth == s || e->concurrency == s ||
           e->vir_cpc == s || e->asm_gate == s;
}

static void rm_emit_effects_json(FILE *f, uint32_t mask) {
    static const struct { uint32_t bit; const char *name; } kEff[] = {
        { WKY_EFF_ALLOC,   "alloc" },
        { WKY_EFF_STDOUT,  "stdout" },
        { WKY_EFF_STDERR,  "stderr" },
        { WKY_EFF_FS,      "fs" },
        { WKY_EFF_NET,     "net" },
        { WKY_EFF_CLOCK,   "clock" },
        { WKY_EFF_METRICS, "metrics" },
        { WKY_EFF_FFI,      "ffi" },
        { WKY_EFF_SYNC,     "sync" },
        { WKY_EFF_SYSCALL,  "syscall" },
        { WKY_EFF_BLOCKING, "blocking" },
        { WKY_EFF_GLOBAL,   "global" }
    };
    fputc('[', f);
    int first = 1;
    for (size_t i = 0; i < sizeof(kEff) / sizeof(kEff[0]); ++i) {
        if (mask & kEff[i].bit) {
            if (!first) fputc(',', f);
            first = 0;
            still_diag_json_string(f, kEff[i].name);
        }
    }
    fputc(']', f);
}

static void rm_emit_taint_json(FILE *f, uint32_t mask) {
    static const struct { uint32_t bit; const char *name; } kTaint[] = {
        { WKY_TAINT_DRAFT,          "draft" },
        { WKY_TAINT_UNVERIFIED_FFI, "unverified_ffi" },
        { WKY_TAINT_UNSAFE,         "unsafe" },
        { WKY_TAINT_ABORT_ON_OOM,   "abort_on_oom" }
    };
    fputc('[', f);
    int first = 1;
    for (size_t i = 0; i < sizeof(kTaint) / sizeof(kTaint[0]); ++i) {
        if (mask & kTaint[i].bit) {
            if (!first) fputc(',', f);
            first = 0;
            still_diag_json_string(f, kTaint[i].name);
        }
    }
    fputc(']', f);
}

WkyReleaseStatus wky_release_enforce_and_emit(Arena *arena,
                                              const MirModule *mod,
                                              const WkyReleaseOpts *opts,
                                              char manifest_sha_out[65],
                                              char *err_buf, size_t err_cap) {
    if (manifest_sha_out) manifest_sha_out[0] = '\0';
    if (!mod || !opts) {
        snprintf(err_buf, err_cap, "invalid release manifest arguments");
        return WKY_REL_IO_ERROR;
    }
    const WkyReleasePolicy *pol = opts->policy;
    int enforce = opts->release_mode || (pol != NULL);
    ViolationVec violations = {0};

    uint32_t funcs_total = 0, verified = 0, trusted_extern = 0;
    uint32_t unverified = 0, unsupported = 0, unresolved = 0, failed = 0;
    uint32_t mod_taint = 0, mod_eff = 0;
    int incomplete_generic = mir_has_incomplete_generic_coverage(mod);
    if (enforce && mod->draft_mode && !(pol && pol->allow_draft)) {
        rm_push_violation(arena, &violations, "module compiled with --draft (development-only)");
    }
    if (enforce && mod->bounds_check_mode < 0) {
        rm_push_violation(arena, &violations, "bounds checking disabled (--bounds-check=never) in release");
    }
    if (enforce && opts->cache_enabled && opts->release_mode) {
        rm_push_violation(arena, &violations, "VC cache must remain disabled in --release builds");
    }
    if (enforce && pol && pol->forbid_incomplete_generics && incomplete_generic) {
        char msg[256];
        snprintf(msg, sizeof(msg),
                 "incomplete generic coverage (funcs=%u, structs=%u)",
                 mod->generic_func_template_count, mod->generic_struct_template_count);
        rm_push_violation(arena, &violations, msg);
    }

    for (const MirFunc *fn = mod->funcs; fn; fn = fn->next) {
        if (fn->block_count == 0 && !fn->is_extern) continue;
        if (fn->name && !strcmp(fn->name, "__wky_globals_init")) continue;
        funcs_total++;
        const WkyFuncEvidence *ev = &fn->evidence;
        uint32_t ft = mir_func_taint_mask(mod, fn);
        uint32_t fe = mir_func_effect_mask(mod, fn);
        mod_taint |= ft;
        mod_eff |= fe;

        char msg[512];
        if (fn->is_extern) {
            int contracted = (fn->requires_expr || fn->ensures_expr ||
                              fn->ensures_ok_expr || fn->ensures_err_expr);
            if (contracted || ev->contracts == WKY_PROP_TRUSTED || ev->no_abort == WKY_PROP_TRUSTED)
                trusted_extern++;
            else
                unresolved++;
            if (enforce) {
                int allowed = (opts->release_mode && fn->is_runtime_builtin) ||
                              (pol && pol->allow_trusted_extern &&
                               (pol->approved_extern_count == 0 || rm_is_extern_approved(pol, fn->name)));
                if (!allowed) {
                    snprintf(msg, sizeof(msg), "unlisted extern/FFI dependency '%s'", fn->name ? fn->name : "?");
                    rm_push_violation(arena, &violations, msg);
                }
            }
            continue;
        }
        if (rm_any_eq(ev, WKY_PROP_FAILED)) failed++;
        else if (rm_any_eq(ev, WKY_PROP_UNSUPPORTED)) unsupported++;
        else if (rm_any_eq(ev, WKY_PROP_UNRESOLVED)) unresolved++;
        else if (ev->no_abort == WKY_PROP_VERIFIED &&
                 (ev->total == WKY_PROP_VERIFIED || ev->total == WKY_PROP_NOT_APPLICABLE || fn->assurance.is_partial))
            verified++;
        else
            unverified++;

        if (enforce) {
            if (rm_any_eq(ev, WKY_PROP_FAILED)) {
                snprintf(msg, sizeof(msg), "function '%s' has failed verification property", fn->name);
                rm_push_violation(arena, &violations, msg);
            }
            if (rm_any_eq(ev, WKY_PROP_UNSUPPORTED)) {
                snprintf(msg, sizeof(msg), "function '%s' has unsupported verification semantics", fn->name);
                rm_push_violation(arena, &violations, msg);
            }
            if (rm_any_eq(ev, WKY_PROP_UNRESOLVED)) {
                snprintf(msg, sizeof(msg), "function '%s' has unresolved mandatory obligation", fn->name);
                rm_push_violation(arena, &violations, msg);
            }
            if (opts->release_mode && ev->no_abort != WKY_PROP_VERIFIED) {
                snprintf(msg, sizeof(msg), "function '%s' lacks verified @no_abort proof (status=%s)",
                         fn->name, wky_prop_status_str(ev->no_abort));
                rm_push_violation(arena, &violations, msg);
            }
            if (opts->release_mode && !fn->assurance.is_partial && ev->total != WKY_PROP_VERIFIED) {
                snprintf(msg, sizeof(msg), "function '%s' lacks verified @total proof (status=%s)",
                         fn->name, wky_prop_status_str(ev->total));
                rm_push_violation(arena, &violations, msg);
            }
            if ((ft & WKY_TAINT_DRAFT) && !(pol && pol->allow_draft)) {
                snprintf(msg, sizeof(msg), "function '%s' carries @draft taint", fn->name);
                rm_push_violation(arena, &violations, msg);
            }
            if ((ft & WKY_TAINT_UNSAFE) && !(pol && pol->allow_unsafe)) {
                snprintf(msg, sizeof(msg), "function '%s' carries unsafe taint", fn->name);
                rm_push_violation(arena, &violations, msg);
            }
            if ((ft & WKY_TAINT_ABORT_ON_OOM) && !(pol && pol->allow_abort_on_oom)) {
                snprintf(msg, sizeof(msg), "function '%s' carries @abort_on_oom taint", fn->name);
                rm_push_violation(arena, &violations, msg);
            }
            if (fn->assurance.is_asm_verified && !(pol && pol->allow_asm_verified)) {
                snprintf(msg, sizeof(msg), "function '%s' uses unapproved @asm_verified bytes", fn->name);
                rm_push_violation(arena, &violations, msg);
            }
            if (pol && pol->has_max_stack_bytes &&
                fn->assurance.max_stack_bytes > pol->max_stack_bytes) {
                snprintf(msg, sizeof(msg),
                         "function '%s' @max_stack(%llu) exceeds policy budget %llu",
                         fn->name,
                         (unsigned long long)fn->assurance.max_stack_bytes,
                         (unsigned long long)pol->max_stack_bytes);
                rm_push_violation(arena, &violations, msg);
            }
            if (pol && pol->has_allow_effects && (fe & ~pol->allow_effects_mask) != 0) {
                char fs[160], as[160];
                mir_effect_mask_format(fe, fs, sizeof(fs));
                mir_effect_mask_format(pol->allow_effects_mask, as, sizeof(as));
                snprintf(msg, sizeof(msg),
                         "function '%s' transitive effects (%s) exceed policy allow_effects (%s)",
                         fn->name, fs, as);
                rm_push_violation(arena, &violations, msg);
            }
        }
    }

    char mir_sha[65] = "";
    mir_hash_module(mod, mir_sha);
    char art_sha[65] = "";
    uint64_t art_bytes = 0;
    if (opts->artifact_path && opts->artifact_path[0])
        (void)rm_sha256_file(opts->artifact_path, art_sha, &art_bytes);

    if (opts->manifest_out_path && opts->manifest_out_path[0]) {
        char *json = NULL;
        size_t jsz = 0;
        FILE *jf = open_memstream(&json, &jsz);
        if (!jf) {
            snprintf(err_buf, err_cap, "open_memstream failed writing release manifest");
            return WKY_REL_IO_ERROR;
        }
        fputs("{\n  \"schema\": \"wky_release_manifest_v1\",\n  \"still_version\": ", jf);
        still_diag_json_string(jf, opts->still_version ? opts->still_version : "unknown");
        fputs(",\n  \"semantic_edition\": ", jf);
        still_diag_json_string(jf, WKY_SEMANTIC_EDITION);
        fprintf(jf, ",\n  \"mir_checker_version\": %u,\n  \"cpc_sig_sha256\": ",
                WKY_MIR_CHECKER_VERSION);
        still_diag_json_string(jf, WKY_CPC_SIG_SHA256);
        fputs(",\n  \"cpc_tree_sha256\": ", jf);
        still_diag_json_string(jf, WKY_CPC_TREE_SHA256);
        fputs(",\n  \"target_abi\": ", jf);
        still_diag_json_string(jf, rm_host_abi(mod, opts->target_triple));
        fprintf(jf,
                ",\n  \"compile_mode\": \"%s\",\n  \"opt_level\": %d,\n"
                "  \"bounds_check_mode\": %d,\n  \"strict_cert\": %s,\n"
                "  \"verify_all\": %s,\n  \"draft_mode\": %s,\n"
                "  \"vc_cache_used\": %s,\n  \"concurrency_checked\": %s,\n"
                "  \"asm_gate_checked\": %s,\n  \"source_file\": ",
                opts->release_mode ? "release" : "verify",
                opts->opt_level,
                mod->bounds_check_mode,
                mod->strict_cert ? "true" : "false",
                mod->verify_all ? "true" : "false",
                mod->draft_mode ? "true" : "false",
                (opts->cache_enabled && !mod->strict_cert && !mod->release_mode) ? "true" : "false",
                opts->concurrency_checked ? "true" : "false",
                opts->asm_gate_checked ? "true" : "false");
        still_diag_json_string(jf, opts->source_file ? opts->source_file : "");
        fputs(",\n  \"source_sha256\": ", jf);
        still_diag_json_string(jf, opts->source_sha256 ? opts->source_sha256 : "");
        fputs(",\n  \"mir_sha256\": ", jf);
        still_diag_json_string(jf, mir_sha);
        fputs(",\n  \"artifact_path\": ", jf);
        still_diag_json_string(jf, opts->artifact_path ? opts->artifact_path : "");
        fputs(",\n  \"artifact_sha256\": ", jf);
        still_diag_json_string(jf, art_sha);
        fprintf(jf, ",\n  \"artifact_bytes\": %llu,\n", (unsigned long long)art_bytes);

        /* Package block */
        fputs("  \"package\": {\n    \"present\": ", jf);
        fputs(opts->has_package ? "true" : "false", jf);
        if (opts->has_package && opts->package) {
            fputs(",\n    \"name\": ", jf);
            still_diag_json_string(jf, opts->package->name ? opts->package->name : "");
            fputs(",\n    \"version\": ", jf);
            still_diag_json_string(jf, opts->package->version ? opts->package->version : "");
            fputs(",\n    \"manifest_sha256\": ", jf);
            still_diag_json_string(jf, opts->package->manifest_hash_hex);
            fputs(",\n    \"spec_mir_sha256\": ", jf);
            still_diag_json_string(jf, opts->spec_mir_sha256 ? opts->spec_mir_sha256 : "");
        }
        fputs("\n  },\n", jf);

        /* Policy block */
        fputs("  \"policy\": {\n    \"path\": ", jf);
        still_diag_json_string(jf, (pol && pol->path) ? pol->path : "");
        fputs(",\n    \"sha256\": ", jf);
        still_diag_json_string(jf, pol ? pol->sha256_hex : "");
        fputs(",\n    \"owner\": ", jf);
        still_diag_json_string(jf, (pol && pol->owner) ? pol->owner : "");
        fprintf(jf, ",\n    \"status\": \"%s\",\n    \"violations\": [",
                violations.count == 0 ? "PASS" : "FAIL");
        for (uint32_t i = 0; i < violations.count; ++i) {
            if (i) fputc(',', jf);
            still_diag_json_string(jf, violations.items[i]);
        }
        fputs("]\n  },\n", jf);

        /* Trust ledger */
        fputs("  \"trust_ledger\": {\n    \"transitive_taint\": ", jf);
        rm_emit_taint_json(jf, mod_taint);
        fputs(",\n    \"transitive_effects\": ", jf);
        rm_emit_effects_json(jf, mod_eff);
        fputs(",\n    \"trusted_externs\": [", jf);
        int first_e = 1;
        for (const MirFunc *fn = mod->funcs; fn; fn = fn->next) {
            if (!fn->is_extern) continue;
            if (!first_e) fputc(',', jf);
            first_e = 0;
            still_diag_json_string(jf, fn->name ? fn->name : "");
        }
        fputs("],\n    \"asm_verified\": [", jf);
        int first_a = 1;
        for (const MirFunc *fn = mod->funcs; fn; fn = fn->next) {
            if (!fn->assurance.is_asm_verified) continue;
            if (!first_a) fputc(',', jf);
            first_a = 0;
            still_diag_json_string(jf, fn->name ? fn->name : "");
        }
        fputs("]\n  },\n", jf);

        /* Coverage */
        fprintf(jf,
                "  \"coverage\": {\n"
                "    \"funcs_total\": %u,\n"
                "    \"verified\": %u,\n"
                "    \"trusted_extern\": %u,\n"
                "    \"unverified\": %u,\n"
                "    \"unsupported\": %u,\n"
                "    \"unresolved\": %u,\n"
                "    \"failed\": %u,\n"
                "    \"generic_func_templates\": %u,\n"
                "    \"generic_struct_templates\": %u,\n"
                "    \"incomplete_generic_coverage\": %s,\n"
                "    \"formal_scope\": \"mir_contracts_cvc5_cpc_ethos_plus_asm_gate\"\n"
                "  },\n",
                funcs_total, verified, trusted_extern, unverified, unsupported,
                unresolved, failed, mod->generic_func_template_count,
                mod->generic_struct_template_count,
                incomplete_generic ? "true" : "false");

        /* Cache stats */
        const WkyContractCacheStats *cs = opts->cache_stats;
        fprintf(jf,
                "  \"cache_stats\": {\"hits\": %u, \"misses\": %u, \"writes\": %u, "
                "\"tampered\": %u, \"obligations\": %u, \"proved_insns\": %u, \"elapsed_ms\": %.2f},\n",
                cs ? cs->cache_hits : 0u, cs ? cs->cache_misses : 0u,
                cs ? cs->cache_writes : 0u, cs ? cs->cache_tampered : 0u,
                cs ? cs->obligations_checked : 0u, cs ? cs->insns_proved_trap_free : 0u,
                cs ? cs->elapsed_ms : 0.0);

        /* Per-function proof identities */
        fputs("  \"proof_identities\": [\n", jf);
        int first_f = 1;
        for (const MirFunc *fn = mod->funcs; fn; fn = fn->next) {
            if (fn->block_count == 0 && !fn->is_extern) continue;
            if (fn->name && !strcmp(fn->name, "__wky_globals_init")) continue;
            if (!first_f) fputs(",\n", jf);
            first_f = 0;
            char fhash[65];
            mir_hash_func(mod, fn, fhash);
            const WkyFuncEvidence *ev = &fn->evidence;
            fputs("    {\"name\": ", jf);
            still_diag_json_string(jf, fn->name ? fn->name : "");
            fputs(", \"mir_hash\": ", jf);
            still_diag_json_string(jf, fhash);
            fputs(", \"proof_digest\": ", jf);
            still_diag_json_string(jf, fn->proof_digest);
            fputs(", \"root_status\": ", jf);
            still_diag_json_string(jf, wky_func_root_status(mod, fn));
            fprintf(jf, ", \"max_stack\": %llu, \"max_depth\": %llu, \"space\": [%llu,%llu,%llu], ",
                    (unsigned long long)fn->assurance.max_stack_bytes,
                    (unsigned long long)fn->assurance.max_depth,
                    (unsigned long long)fn->assurance.space_c1,
                    (unsigned long long)fn->assurance.space_c2,
                    (unsigned long long)fn->assurance.space_c0);
            fputs("\"effects\": ", jf);
            rm_emit_effects_json(jf, mir_func_effect_mask(mod, fn));
            fputs(", \"taint\": ", jf);
            rm_emit_taint_json(jf, mir_func_taint_mask(mod, fn));
            fprintf(jf,
                    ", \"evidence\": {\"no_abort\": \"%s\", \"total\": \"%s\", "
                    "\"fallible_alloc\": \"%s\", \"contracts\": \"%s\", \"depth\": \"%s\", "
                    "\"concurrency\": \"%s\", \"vir_cpc\": \"%s\", \"asm_gate\": \"%s\"}}",
                    wky_prop_status_str(ev->no_abort),
                    wky_prop_status_str(ev->total),
                    wky_prop_status_str(ev->fallible_alloc),
                    wky_prop_status_str(ev->contracts),
                    wky_prop_status_str(ev->depth),
                    wky_prop_status_str(ev->concurrency),
                    wky_prop_status_str(ev->vir_cpc),
                    wky_prop_status_str(ev->asm_gate));
        }
        fputs("\n  ]\n}\n", jf);
        fclose(jf);

        char mhash[65];
        still_sha256_hex((const unsigned char *)json, jsz, mhash);
        if (manifest_sha_out) memcpy(manifest_sha_out, mhash, 65);
        FILE *wf = fopen(opts->manifest_out_path, "wb");
        if (!wf) {
            snprintf(err_buf, err_cap, "cannot write release manifest '%s': %s",
                     opts->manifest_out_path, strerror(errno));
            free(json);
            return WKY_REL_IO_ERROR;
        }
        int wok = (fwrite(json, 1, jsz, wf) == jsz);
        if (fclose(wf) != 0) wok = 0;
        free(json);
        if (!wok) {
            snprintf(err_buf, err_cap, "failed writing release manifest '%s'", opts->manifest_out_path);
            return WKY_REL_IO_ERROR;
        }
    }

    if (violations.count > 0) {
        size_t pos = 0;
        for (uint32_t i = 0; i < violations.count && pos + 4 < err_cap; ++i) {
            pos += (size_t)snprintf(err_buf + pos, err_cap - pos, "%s%s",
                                    i ? "; " : "", violations.items[i]);
        }
        return WKY_REL_POLICY_VIOLATION;
    }
    return WKY_REL_OK;
}
