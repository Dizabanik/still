#ifndef WKY_CLI_H
#define WKY_CLI_H

#if defined(__APPLE__) && !defined(_DARWIN_C_SOURCE)
#define _DARWIN_C_SOURCE 1
#endif
#if defined(__linux__) && !defined(_XOPEN_SOURCE)
#define _XOPEN_SOURCE 700  /* realpath */
#endif

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/stat.h>

#ifndef WKY_VERSION
#define WKY_VERSION "0.1.0"
#endif

typedef enum {
    WKY_CMD_NONE = 0,
    WKY_CMD_BUILD,
    WKY_CMD_RUN,
    WKY_CMD_CHECK,
    WKY_CMD_TEST,
    WKY_CMD_VERIFY,
    WKY_CMD_RELEASE,
    WKY_CMD_FMT,
    WKY_CMD_INIT,
    WKY_CMD_CLEAN,
    WKY_CMD_CLEAR,
    WKY_CMD_EXPLAIN,
    WKY_CMD_STILL,
    WKY_CMD_HELP,
    WKY_CMD_VERSION
} WkySubcmd;

typedef enum {
    WKY_VERIFY_DEFAULT_ALL = 0, /* --verify-all (safest default with VC cache) */
    WKY_VERIFY_CONTRACTS,       /* --verify-contracts */
    WKY_VERIFY_DRAFT,           /* --draft (fast dev, runtime traps kept) */
    WKY_VERIFY_STRICT,          /* --strict-cert --verify-all (no VC cache) */
    WKY_VERIFY_RELEASE          /* --release (strict + asm-gate + policy + no cache) */
} WkyVerifyProfile;

typedef struct {
    char **items;
    size_t count;
    size_t cap;
} StrVec;

typedef struct {
    char *root_dir;      /* Project root (dir containing wky.toml, or cwd) */
    char *manifest_path; /* Path to wky.toml if discovered/provided */
    char *pkg_name;
    char *pkg_version;
    char *pkg_kind;
    char *pkg_entry;     /* Entry relative to root_dir */
    char *pkg_spec;
    int has_manifest;
} WkyProject;

typedef struct {
    WkySubcmd cmd;
    WkyVerifyProfile profile;
    int profile_explicit;

    const char *still_override;
    const char *manifest_override;
    const char *out_path;
    const char *vc_cache_dir;
    const char *lean_fallback;     /* auto | off | require (default: auto) */
    const char *lean_model_cache;
    const char *release_policy;
    const char *release_manifest;
    const char *genesis_file;
    const char *bounds_check;
    const char *target_cpu;
    const char *explain_code;
    const char *init_name;
    const char *init_kind; /* "bin", "lib", "spec", "impl" */
    const char *help_topic;

    int opt_level;        /* -1 = default (2, or 0 if debug), 0..3 */
    int debug;            /* -g / --debug */
    int lto;              /* --lto */
    int compile_only;     /* -c */
    int shared;           /* --shared */
    int static_lib;       /* --static-library */
    int no_cache;         /* --no-cache / --no-vc-cache */
    int force_rebuild;    /* --force / -B */
    int no_asm_gate;      /* --no-asm-gate */
    int force_asm_gate;   /* --asm-gate */
    int no_auto;          /* --no-auto */
    int vir_check;        /* --vir / --vir-check */
    int vir_math_int;     /* --vir-math-int */
    int verify_inventory; /* --verify-inventory */
    int explain_contracts;/* --explain-contracts */
    int explain_facts;    /* --explain-facts */
    int vc_cache_stats;   /* --vc-cache-stats */
    int diag_json;        /* --diag-json / --diagnostic-format=json */
    int verbose;          /* -v / --verbose */
    int quiet;            /* -q / --quiet */
    int dry_run;          /* --dry-run / --print-cmd */
    int fmt_check;        /* fmt --check */
    int fmt_stdout;       /* fmt --stdout */
    int clean_all;        /* clean --all / --cache */

    int has_emit_deps;
    int has_emit_obj;
    int has_emit_artifact;
    int has_analysis_only;
    int has_check_only;
    int link_cxx;

    StrVec wky_inputs;    /* Explicit .wky files or dirs */
    StrVec obj_inputs;    /* .o / .a files -> --link-object */
    StrVec bc_inputs;     /* .bc files -> --link-bitcode */
    StrVec c_inputs;      /* .c / .cc / .cpp files -> compiled & linked */
    StrVec extra_flags;   /* Forwarded raw still flags */
    StrVec run_args;      /* Arguments after `--` for `wky run` / `wky test` */
} WkyOpts;

/* Dynamic string vector helpers (cli.c) */
void sv_init(StrVec *v);
void sv_push(StrVec *v, const char *s);
void sv_push_owned(StrVec *v, char *s);
void sv_free(StrVec *v);
char *wky_strdup(const char *s);
char *wky_asprintf(const char *fmt, ...);

/* CLI parsing & help (cli.c) */
int wky_parse_args(int argc, char **argv, WkyOpts *o);
void wky_opts_free(WkyOpts *o);
void wky_print_usage(const char *prog, const char *topic);

/* Project discovery, wky.toml parsing, bundling & sidecars (project.c) */
void wky_project_free(WkyProject *p);
int wky_file_exists(const char *path);
int wky_is_dir(const char *path);
int wky_mkdir_p(const char *path);
int wky_has_ext(const char *path, const char *ext);
char *wky_realpath_or_dup(const char *path);
char *wky_dirname_dup(const char *path);
const char *wky_basename_ptr(const char *path);
char *wky_stem_dup(const char *path);
uint64_t wky_fnv1a64(const void *data, size_t len);
int wky_discover_project(const char *start_dir, const char *explicit_manifest, WkyProject *out);
int wky_resolve_entry(const WkyOpts *o, const WkyProject *proj, char **entry_out,
                      char **used_manifest_out, StrVec *extra_wky_out);
int wky_write_multi_bundle(const char *build_dir, const char *entry_path,
                           const StrVec *extra_wky, int dry_run, char **bundle_path_out);
int wky_find_sidecar_policy(const WkyProject *proj, const char *entry_path, char **out_path);
int wky_find_sidecar_genesis(const char *entry_path, char **out_path);
int wky_discover_test_files(const char *root_dir, StrVec *out_files);
int wky_file_contains_test_attr(const char *path);
int wky_rm_rf_safe(const char *path);

/* Process execution, still/tool discovery, C companion compilation & incremental stamps (exec.c) */
int wky_find_still(const char *override_path, char *out_buf, size_t out_cap);
void wky_setup_strict_tool_env(const char *still_path, int verbose);
int wky_spawn_wait(char *const argv[], int quiet_stdout, int *exit_code_out);
int wky_spawn_capture_stdout(char *const argv[], char **out_buf, size_t *out_len, int *exit_code_out);
int wky_compile_c_companion(const char *build_dir, const char *src_path,
                            int opt_level, int debug, int force_rebuild, int verbose, int dry_run,
                            char **obj_out, int *is_cxx_out);
int wky_is_build_fresh(const char *out_path, const char *dep_path, const char *stamp_path,
                       const char *still_path, const StrVec *argv,
                       const char *manifest_path, const StrVec *extra_inputs);
int wky_write_build_stamp(const char *stamp_path, const char *still_path, const StrVec *argv);
void wky_print_cmd(FILE *fp, const StrVec *argv, const char *prefix);

#endif /* WKY_CLI_H */
