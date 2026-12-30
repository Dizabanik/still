#include "wky.h"

#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void sv_init(StrVec *v) {
    v->items = NULL;
    v->count = 0;
    v->cap = 0;
}

char *wky_strdup(const char *s) {
    if (!s) return NULL;
    size_t n = strlen(s) + 1;
    char *p = malloc(n);
    if (!p) { fprintf(stderr, "wky: out of memory\n"); exit(2); }
    memcpy(p, s, n);
    return p;
}

char *wky_asprintf(const char *fmt, ...) {
    va_list ap, ap2;
    va_start(ap, fmt);
    va_copy(ap2, ap);
    int n = vsnprintf(NULL, 0, fmt, ap);
    va_end(ap);
    if (n < 0) { va_end(ap2); fprintf(stderr, "wky: format error\n"); exit(2); }
    char *buf = malloc((size_t)n + 1);
    if (!buf) { va_end(ap2); fprintf(stderr, "wky: out of memory\n"); exit(2); }
    vsnprintf(buf, (size_t)n + 1, fmt, ap2);
    va_end(ap2);
    return buf;
}

void sv_push_owned(StrVec *v, char *s) {
    if (v->count == v->cap) {
        size_t ncap = v->cap ? v->cap * 2 : 16;
        char **ni = realloc(v->items, ncap * sizeof(*ni));
        if (!ni) { fprintf(stderr, "wky: out of memory\n"); exit(2); }
        v->items = ni;
        v->cap = ncap;
    }
    v->items[v->count++] = s;
}

void sv_push(StrVec *v, const char *s) {
    sv_push_owned(v, s ? wky_strdup(s) : NULL);
}

void sv_free(StrVec *v) {
    for (size_t i = 0; i < v->count; ++i) free(v->items[i]);
    free(v->items);
    v->items = NULL;
    v->count = 0;
    v->cap = 0;
}

void wky_opts_free(WkyOpts *o) {
    if (!o) return;
    sv_free(&o->wky_inputs);
    sv_free(&o->obj_inputs);
    sv_free(&o->bc_inputs);
    sv_free(&o->c_inputs);
    sv_free(&o->extra_flags);
    sv_free(&o->run_args);
}

static int still_flag_takes_value(const char *f) {
    static const char *const k[] = {
        "--link-object", "--link-bitcode", "-L", "-l",
        "--emit-c-header", "--emit-obj", "--emit-bc", "--emit-ir",
        "--emit-deps", "--emit-interface", "--emit-mir-ir", "--emit-mir-obj",
        "--simd-target", "--max-stack-bytes", "--asm-gate-obj",
        "--spec-bind", "--emit-c-shells", "--emit-lean-challenge",
        "--emit-lean-model", "--verify-lean-model", "--lean-model-cache", "--lean-fallback",
        "--interp-func", "--interp-args",
        "--check-alethe", "--alethe-problem",
        "--check-cpc", "--cpc-problem", "--cpc-sig",
        "--qed-challenge", "--qed-candidate",
        "--qed-challenge-module", "--qed-candidate-module",
        "--qed-search-path", "--qed-env-audit", "--qed-pins",
        "--qed-cpc-sig", "--qed-axioms", "--qed-tier",
        "--meter-mesi", "--mesi-cores", "--mesi-ops", "--mesi-seed",
        "--mesi-min-scaling", "--mesi-max-skew",
        "--anchor-base", "--anchor-release", "--delta-file", "--today",
        "--validate-package", "--definition", "--pgo-use", NULL
    };
    for (int i = 0; k[i]; ++i)
        if (!strcmp(f, k[i])) return 1;
    return 0;
}

static int is_analysis_only_flag(const char *f) {
    static const char *const k[] = {
        "--emit-mir", "--check-mir", "--emit-mir-ir", "--emit-mir-obj",
        "--check-genesis", "--anchor-base", "--anchor-release",
        "--meter-mesi", "--spec-bind", "--emit-c-shells",
        "--emit-lean-challenge", "--interp-func",
        "--symbols", "--definition", "--migrate-contracts", NULL
    };
    for (int i = 0; k[i]; ++i)
        if (!strcmp(f, k[i])) return 1;
    return 0;
}

static WkySubcmd parse_subcmd(const char *s) {
    if (!strcmp(s, "build") || !strcmp(s, "b")) return WKY_CMD_BUILD;
    if (!strcmp(s, "run") || !strcmp(s, "r")) return WKY_CMD_RUN;
    if (!strcmp(s, "check") || !strcmp(s, "c")) return WKY_CMD_CHECK;
    if (!strcmp(s, "test") || !strcmp(s, "t")) return WKY_CMD_TEST;
    if (!strcmp(s, "verify")) return WKY_CMD_VERIFY;
    if (!strcmp(s, "release")) return WKY_CMD_RELEASE;
    if (!strcmp(s, "fmt") || !strcmp(s, "format")) return WKY_CMD_FMT;
    if (!strcmp(s, "init") || !strcmp(s, "new")) return WKY_CMD_INIT;
    if (!strcmp(s, "clean")) return WKY_CMD_CLEAN;
    if (!strcmp(s, "clear")) return WKY_CMD_CLEAR;
    if (!strcmp(s, "explain")) return WKY_CMD_EXPLAIN;
    if (!strcmp(s, "still")) return WKY_CMD_STILL;
    if (!strcmp(s, "help")) return WKY_CMD_HELP;
    if (!strcmp(s, "version")) return WKY_CMD_VERSION;
    return WKY_CMD_NONE;
}

void wky_print_usage(const char *prog, const char *topic) {
    if (topic && !strcmp(topic, "clear")) {
        printf(
            "wky clear - remove all cache and build artifacts\n\n"
            "Usage: %s clear [dir...] [options]\n\n"
            "Removes:\n"
            "  .wky-build/                  staged bundles, depfiles, stamps, run/test binaries\n"
            "  .wky-cache/                  per-function VC cache shards & Lean model cache\n"
            "  output.o, output.bc, output.ll  stray intermediate compiler files\n"
            "  *.wvc shards                 in --vc-cache-dir / WKY_VC_CACHE_DIR (if set)\n\n"
            "Options:\n"
            "  --vc-cache-dir <dir>         also clear VC cache shards in <dir>\n"
            "  --dry-run                    print paths that would be removed without deleting\n"
            "  -v, --verbose                print each removed path\n",
            prog);
        return;
    }
    if (topic && !strcmp(topic, "release")) {
        printf(
            "wky release - certified production release build\n\n"
            "Usage: %s release [target|files...] [options]\n\n"
            "Defaults:\n"
            "  --release --bounds-check=safe -O2\n"
            "  Auto-loads policy.toml / release-policy.toml if present\n"
            "  Auto-emits <output>.release.json artifact-bound manifest\n"
            "  Auto-locates bundled cvc5, ethos, and Cpc.eo for strict CPC replay\n"
            "  Disables VC cache reuse; forbids --draft, --no-asm-gate, --bounds-check=never\n",
            prog);
        return;
    }
    printf(
        "wky %s - Whisky production CLI (safe-by-default wrapper around still)\n\n"
        "Usage:\n"
        "  %s <command> [target|files...] [options]\n"
        "  %s <file.wky> [extra files...] [options]     (shorthand for `wky build`)\n\n"
        "Commands:\n"
        "  build, b     Compile with full verification, asm-gate, -O2, and VC cache\n"
        "  run, r       Build (incremental) and run executable (args after `--`)\n"
        "  check, c     Verify types, ownership, concurrency, and all contracts (no link)\n"
        "  test, t      Compile and execute @test functions (auto-discovers tests/*.wky)\n"
        "  verify       Print full verification inventory, contract explanations, and cache stats\n"
        "  release      Certified release build (--release, auto policy.toml, .release.json)\n"
        "  fmt          Format .wky files in place (or `--check` / `--stdout`)\n"
        "  init [name]  Scaffold a new Whisky project (wky.toml, src/main.wky, .gitignore)\n"
        "  clean        Remove .wky-build/ (add `--all` to also clear .wky-cache/)\n"
        "  clear        Clear all cache and build artifacts (.wky-build/, .wky-cache/, output.{o,bc,ll})\n"
        "  explain <E>  Explain a diagnostic error code (e.g. E0009)\n"
        "  still <...>  Direct passthrough to the underlying `still` compiler (no default flags)\n"
        "  help [cmd]   Show help\n"
        "  version      Show wky and still versions\n\n"
        "Safety & Verification Defaults (applied automatically):\n"
        "  --verify-all            Prove every non-extern fn trap-free & total (unless @partial)\n"
        "  --asm-gate              Verify emitted machine code (stack budget, traps, @secret CT)\n"
        "  --bounds-check=safe     Retain bounds checks unless mathematically proved safe\n"
        "  --lean-fallback=auto    Auto-emit Lean 4 model & check proof on nested recursion\n"
        "  -O2                     Production optimization with widening/loop optimizations\n"
        "  VC cache + depfile      Cached in <project>/.wky-cache/{shards,lean_models}, .wky-build/\n\n"
        "Customization & Profile Overrides:\n"
        "  --contracts             Check declared contracts only (--verify-contracts instead of --verify-all)\n"
        "  --draft                 Fast dev mode (skip body proofs & asm-gate, keep all runtime traps)\n"
        "  --strict                Enable --strict-cert (cvc5 CPC -> Ethos replay, disables cache)\n"
        "  --vir                   Also run SSA Vir strict check (--vir-check)\n"
        "  --lean-fallback=<mode>  Nested recursion routing: auto (default), off, or require\n"
        "  --lean-model-cache <d>  Override Lean 4 model proof cache directory\n"
        "  -O0 | -O1 | -O2 | -O3   Override optimization level\n"
        "  -g, --debug             Emit debug info (defaults to -O0 unless -O* is given)\n"
        "  --native                Optimize for host CPU (--target-cpu=native)\n"
        "  --lto                   Enable link-time optimization\n"
        "  -o <path>               Output binary / object / library path\n"
        "  -c                      Compile to object file only\n"
        "  --no-cache              Disable VC cache and incremental build skip\n"
        "  --force, -B             Force rebuild even when inputs are unchanged\n"
        "  --no-asm-gate           Skip post-optimization asm-gate (forbidden in release)\n"
        "  --no-auto               Disable automatic sidecar discovery (policy.toml, *.wgen)\n"
        "  --still <path>          Override path to the `still` binary (or set WKY_STILL)\n"
        "  -v, --verbose           Print resolved `still` command and auto-discovery steps\n"
        "  --dry-run               Print resolved `still` command without executing it\n"
        "  -q, --quiet             Suppress non-error compiler stdout\n"
        "  All other `still` flags (e.g. --diag-json, --shared, --max-stack-bytes, -L, -l,\n"
        "  --emit-c-header, --pgo-gen, ...) are forwarded unchanged.\n",
        WKY_VERSION, prog, prog);
}

int wky_parse_args(int argc, char **argv, WkyOpts *o) {
    memset(o, 0, sizeof(*o));
    o->opt_level = -1;
    o->init_kind = "bin";
    sv_init(&o->wky_inputs);
    sv_init(&o->obj_inputs);
    sv_init(&o->bc_inputs);
    sv_init(&o->c_inputs);
    sv_init(&o->extra_flags);
    sv_init(&o->run_args);

    if (argc < 2) {
        o->cmd = WKY_CMD_HELP;
        return 1;
    }

    int i = 1;
    if (!strcmp(argv[1], "-h") || !strcmp(argv[1], "--help")) {
        o->cmd = WKY_CMD_HELP;
        return 1;
    }
    if (!strcmp(argv[1], "-V") || !strcmp(argv[1], "--version")) {
        o->cmd = WKY_CMD_VERSION;
        return 1;
    }

    WkySubcmd sub = parse_subcmd(argv[1]);
    if (sub != WKY_CMD_NONE) {
        o->cmd = sub;
        i = 2;
    } else {
        o->cmd = WKY_CMD_BUILD;
    }

    if (o->cmd == WKY_CMD_HELP) {
        if (i < argc) o->help_topic = argv[i];
        return 1;
    }
    if (o->cmd == WKY_CMD_VERSION) {
        for (; i < argc; ++i) {
            if (!strcmp(argv[i], "--still") && i + 1 < argc) o->still_override = argv[++i];
        }
        return 1;
    }
    if (o->cmd == WKY_CMD_STILL) {
        for (; i < argc; ++i) {
            if (!strcmp(argv[i], "--still") && i + 1 < argc && i == 2) {
                o->still_override = argv[++i];
                continue;
            }
            sv_push(&o->extra_flags, argv[i]);
        }
        return 1;
    }
    if (o->cmd == WKY_CMD_EXPLAIN) {
        for (; i < argc; ++i) {
            if (!strcmp(argv[i], "--still") && i + 1 < argc) o->still_override = argv[++i];
            else if (!strcmp(argv[i], "-h") || !strcmp(argv[i], "--help")) { o->cmd = WKY_CMD_HELP; return 1; }
            else o->explain_code = argv[i];
        }
        if (!o->explain_code) {
            fprintf(stderr, "wky explain: expected diagnostic code (e.g. `wky explain E0009`)\n");
            return 0;
        }
        return 1;
    }
    if (o->cmd == WKY_CMD_INIT) {
        for (; i < argc; ++i) {
            if (!strcmp(argv[i], "--lib")) o->init_kind = "lib";
            else if (!strcmp(argv[i], "--bin")) o->init_kind = "bin";
            else if (!strcmp(argv[i], "--spec")) o->init_kind = "spec";
            else if (!strcmp(argv[i], "--impl")) o->init_kind = "impl";
            else if (!strcmp(argv[i], "--force") || !strcmp(argv[i], "-f")) o->force_rebuild = 1;
            else if (!strcmp(argv[i], "-h") || !strcmp(argv[i], "--help")) { o->cmd = WKY_CMD_HELP; return 1; }
            else if (argv[i][0] == '-') {
                fprintf(stderr, "wky init: unknown option '%s'\n", argv[i]);
                return 0;
            } else {
                o->init_name = argv[i];
            }
        }
        return 1;
    }
    if (o->cmd == WKY_CMD_CLEAN || o->cmd == WKY_CMD_CLEAR) {
        const char *cname = (o->cmd == WKY_CMD_CLEAR) ? "clear" : "clean";
        if (o->cmd == WKY_CMD_CLEAR) o->clean_all = 1;
        for (; i < argc; ++i) {
            if (!strcmp(argv[i], "--all") || !strcmp(argv[i], "--cache")) o->clean_all = 1;
            else if (!strcmp(argv[i], "--vc-cache-dir")) {
                if (i + 1 >= argc) {
                    fprintf(stderr, "wky %s: option '--vc-cache-dir' requires an argument\n", cname);
                    return 0;
                }
                o->vc_cache_dir = argv[++i];
            } else if (!strncmp(argv[i], "--vc-cache-dir=", 15)) {
                o->vc_cache_dir = argv[i] + 15;
            } else if (!strcmp(argv[i], "-v") || !strcmp(argv[i], "--verbose")) o->verbose = 1;
            else if (!strcmp(argv[i], "--dry-run")) o->dry_run = 1;
            else if (!strcmp(argv[i], "-h") || !strcmp(argv[i], "--help")) {
                o->help_topic = (o->cmd == WKY_CMD_CLEAR) ? "clear" : NULL;
                o->cmd = WKY_CMD_HELP;
                return 1;
            } else if (argv[i][0] != '-') sv_push(&o->wky_inputs, argv[i]);
            else {
                fprintf(stderr, "wky %s: unknown option '%s'\n", cname, argv[i]);
                return 0;
            }
        }
        return 1;
    }

    int saw_release = (o->cmd == WKY_CMD_RELEASE);
    int saw_strict = 0;
    int saw_contracts = 0;
    int saw_draft = 0;
    if (o->cmd == WKY_CMD_RELEASE) {
        o->profile = WKY_VERIFY_RELEASE;
        o->profile_explicit = 1;
    }

#define REQUIRE_NEXT_ARG(opt_name) do { \
        if (i + 1 >= argc) { \
            fprintf(stderr, "wky: option '%s' requires an argument\n", (opt_name)); \
            return 0; \
        } \
    } while (0)

    int after_dashdash = 0;
    for (; i < argc; ++i) {
        const char *a = argv[i];
        if (after_dashdash) {
            if (o->cmd == WKY_CMD_RUN || o->cmd == WKY_CMD_TEST)
                sv_push(&o->run_args, a);
            else
                sv_push(&o->extra_flags, a);
            continue;
        }
        if (!strcmp(a, "--")) {
            after_dashdash = 1;
            continue;
        }
        if (!strcmp(a, "-h") || !strcmp(a, "--help")) {
            o->help_topic = (o->cmd == WKY_CMD_RELEASE) ? "release" : NULL;
            o->cmd = WKY_CMD_HELP;
            return 1;
        }
        if (!strcmp(a, "-V") || !strcmp(a, "--version")) {
            o->cmd = WKY_CMD_VERSION;
            continue;
        }
        if (!strcmp(a, "--still")) {
            REQUIRE_NEXT_ARG(a);
            o->still_override = argv[++i];
        } else if (!strncmp(a, "--still=", 8)) {
            o->still_override = a + 8;
        } else if (!strcmp(a, "-o")) {
            REQUIRE_NEXT_ARG(a);
            o->out_path = argv[++i];
        } else if (!strcmp(a, "--manifest")) {
            REQUIRE_NEXT_ARG(a);
            o->manifest_override = argv[++i];
        } else if (!strncmp(a, "--manifest=", 11)) {
            o->manifest_override = a + 11;
        } else if (!strcmp(a, "--release-policy") || !strcmp(a, "--policy")) {
            REQUIRE_NEXT_ARG(a);
            o->release_policy = argv[++i];
        } else if (!strncmp(a, "--release-policy=", 17)) {
            o->release_policy = a + 17;
        } else if (!strncmp(a, "--policy=", 9)) {
            o->release_policy = a + 9;
        } else if (!strcmp(a, "--emit-release-manifest")) {
            REQUIRE_NEXT_ARG(a);
            o->release_manifest = argv[++i];
        } else if (!strcmp(a, "--genesis-file")) {
            REQUIRE_NEXT_ARG(a);
            o->genesis_file = argv[++i];
        } else if (!strcmp(a, "--vc-cache-dir")) {
            REQUIRE_NEXT_ARG(a);
            o->vc_cache_dir = argv[++i];
        } else if (!strncmp(a, "--vc-cache-dir=", 15)) {
            o->vc_cache_dir = a + 15;
        } else if (!strcmp(a, "--lean-model-cache")) {
            REQUIRE_NEXT_ARG(a);
            o->lean_model_cache = argv[++i];
        } else if (!strncmp(a, "--lean-model-cache=", 19)) {
            o->lean_model_cache = a + 19;
        } else if (!strcmp(a, "--auto-lean")) {
            o->lean_fallback = "auto";
        } else if (!strcmp(a, "--lean-fallback")) {
            REQUIRE_NEXT_ARG(a);
            o->lean_fallback = argv[++i];
            if (strcmp(o->lean_fallback, "auto") && strcmp(o->lean_fallback, "off") &&
                strcmp(o->lean_fallback, "require")) {
                fprintf(stderr, "wky: --lean-fallback expects auto, off, or require\n");
                return 0;
            }
        } else if (!strncmp(a, "--lean-fallback=", 16)) {
            o->lean_fallback = a + 16;
            if (strcmp(o->lean_fallback, "auto") && strcmp(o->lean_fallback, "off") &&
                strcmp(o->lean_fallback, "require")) {
                fprintf(stderr, "wky: --lean-fallback expects auto, off, or require\n");
                return 0;
            }
        } else if (!strcmp(a, "--no-cache") || !strcmp(a, "--no-vc-cache")) {
            o->no_cache = 1;
        } else if (!strcmp(a, "--force") || !strcmp(a, "-B")) {
            o->force_rebuild = 1;
        } else if (!strcmp(a, "--release")) {
            saw_release = 1;
            o->profile = WKY_VERIFY_RELEASE;
            o->profile_explicit = 1;
        } else if (!strcmp(a, "--strict") || !strcmp(a, "--strict-cert")) {
            saw_strict = 1;
            if (o->profile != WKY_VERIFY_RELEASE) o->profile = WKY_VERIFY_STRICT;
            o->profile_explicit = 1;
        } else if (!strcmp(a, "--verify-all")) {
            if (o->profile != WKY_VERIFY_RELEASE && o->profile != WKY_VERIFY_STRICT)
                o->profile = WKY_VERIFY_DEFAULT_ALL;
            o->profile_explicit = 1;
        } else if (!strcmp(a, "--contracts") || !strcmp(a, "--verify-contracts") ||
                   !strcmp(a, "--no-verify-all")) {
            saw_contracts = 1;
            if (o->profile != WKY_VERIFY_RELEASE && o->profile != WKY_VERIFY_STRICT)
                o->profile = WKY_VERIFY_CONTRACTS;
            o->profile_explicit = 1;
        } else if (!strcmp(a, "--draft")) {
            saw_draft = 1;
            if (o->profile != WKY_VERIFY_RELEASE && o->profile != WKY_VERIFY_STRICT)
                o->profile = WKY_VERIFY_DRAFT;
            o->profile_explicit = 1;
        } else if (!strcmp(a, "--vir") || !strcmp(a, "--vir-check")) {
            o->vir_check = 1;
        } else if (!strcmp(a, "--vir-math-int")) {
            o->vir_math_int = 1;
        } else if (!strcmp(a, "--no-asm-gate")) {
            o->no_asm_gate = 1;
        } else if (!strcmp(a, "--asm-gate")) {
            o->force_asm_gate = 1;
        } else if (!strcmp(a, "--no-auto")) {
            o->no_auto = 1;
        } else if (!strcmp(a, "--verify-inventory")) {
            o->verify_inventory = 1;
        } else if (!strcmp(a, "--explain-contracts")) {
            o->explain_contracts = 1;
        } else if (!strcmp(a, "--explain-facts")) {
            o->explain_facts = 1;
        } else if (!strcmp(a, "--vc-cache-stats")) {
            o->vc_cache_stats = 1;
        } else if (!strcmp(a, "--diag-json") || !strcmp(a, "--diagnostic-format=json")) {
            o->diag_json = 1;
        } else if (!strcmp(a, "--check")) {
            if (o->cmd == WKY_CMD_FMT) o->fmt_check = 1;
            else o->has_check_only = 1;
        } else if (!strcmp(a, "--stdout") && o->cmd == WKY_CMD_FMT) {
            o->fmt_stdout = 1;
        } else if (!strcmp(a, "-g") || !strcmp(a, "--debug")) {
            o->debug = 1;
        } else if (!strcmp(a, "--lto")) {
            o->lto = 1;
        } else if (!strcmp(a, "-c")) {
            o->compile_only = 1;
        } else if (!strcmp(a, "--shared")) {
            o->shared = 1;
        } else if (!strcmp(a, "--static-library")) {
            o->static_lib = 1;
        } else if (!strcmp(a, "--link-c++")) {
            o->link_cxx = 1;
        } else if (!strcmp(a, "--native") || !strcmp(a, "--cpu=native")) {
            o->target_cpu = "native";
        } else if (!strncmp(a, "--target-cpu=", 13)) {
            o->target_cpu = a + 13;
        } else if (!strcmp(a, "--target-cpu")) {
            REQUIRE_NEXT_ARG(a);
            o->target_cpu = argv[++i];
        } else if (!strncmp(a, "-march=", 7)) {
            o->target_cpu = a + 7;
        } else if (!strncmp(a, "--bounds-check=", 15)) {
            o->bounds_check = a + 15;
        } else if (a[0] == '-' && a[1] == 'O' && a[2] >= '0' && a[2] <= '3' && !a[3]) {
            o->opt_level = a[2] - '0';
        } else if (!strcmp(a, "-v") || !strcmp(a, "--verbose")) {
            o->verbose = 1;
        } else if (!strcmp(a, "-q") || !strcmp(a, "--quiet")) {
            o->quiet = 1;
        } else if (!strcmp(a, "--dry-run") || !strcmp(a, "--print-cmd")) {
            o->dry_run = 1;
        } else if (a[0] == '-') {
            if (!strcmp(a, "--emit-deps")) o->has_emit_deps = 1;
            if (!strcmp(a, "--emit-obj")) { o->has_emit_obj = 1; o->has_emit_artifact = 1; }
            if (!strcmp(a, "--emit-bc") || !strcmp(a, "--emit-ir") || !strcmp(a, "--emit-interface"))
                o->has_emit_artifact = 1;
            if (is_analysis_only_flag(a)) o->has_analysis_only = 1;
            sv_push(&o->extra_flags, a);
            if (still_flag_takes_value(a)) {
                REQUIRE_NEXT_ARG(a);
                sv_push(&o->extra_flags, argv[++i]);
            }
        } else {
            /* Classify positional file inputs automatically. */
            if (wky_has_ext(a, ".o") || wky_has_ext(a, ".a")) {
                sv_push(&o->obj_inputs, a);
            } else if (wky_has_ext(a, ".bc")) {
                sv_push(&o->bc_inputs, a);
            } else if (wky_has_ext(a, ".c") || wky_has_ext(a, ".cc") ||
                       wky_has_ext(a, ".cpp") || wky_has_ext(a, ".cxx")) {
                sv_push(&o->c_inputs, a);
            } else if (wky_has_ext(a, ".wgen")) {
                o->genesis_file = a;
            } else if (wky_has_ext(a, ".toml")) {
                const char *bn = wky_basename_ptr(a);
                if (!strcmp(bn, "policy.toml") || !strcmp(bn, "release-policy.toml"))
                    o->release_policy = a;
                else
                    o->manifest_override = a;
            } else {
                sv_push(&o->wky_inputs, a);
            }
        }
    }
#undef REQUIRE_NEXT_ARG

    if (saw_release) {
        if (saw_draft) {
            fprintf(stderr, "wky: --draft is forbidden with --release\n");
            return 0;
        }
        if (saw_contracts) {
            fprintf(stderr, "wky: --contracts cannot weaken `wky release`\n");
            return 0;
        }
        if (o->no_asm_gate) {
            fprintf(stderr, "wky: --no-asm-gate is forbidden in release builds\n");
            return 0;
        }
        if (o->bounds_check && !strcmp(o->bounds_check, "never")) {
            fprintf(stderr, "wky: --bounds-check=never is forbidden in release builds\n");
            return 0;
        }
    }
    if (saw_strict) {
        if (saw_draft) {
            fprintf(stderr, "wky: --draft is forbidden with --strict\n");
            return 0;
        }
        if (saw_contracts) {
            fprintf(stderr, "wky: --contracts cannot weaken --strict\n");
            return 0;
        }
    }
    return 1;
}
