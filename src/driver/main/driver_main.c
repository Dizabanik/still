#include "main_internal.h"

#ifdef WKY_COLLECTIONS_LIB_FROM_BIN
#ifdef __APPLE__
#include <mach-o/dyld.h>
#endif

static int runtime_link_dir(const char *library, char flag[PATH_MAX + 2]) {
	char executable[PATH_MAX];
#ifdef __APPLE__
	uint32_t size = sizeof(executable);
	if (_NSGetExecutablePath(executable, &size) != 0) return 0;
#else
	ssize_t size = readlink("/proc/self/exe", executable, sizeof(executable) - 1);
	if (size <= 0 || (size_t)size == sizeof(executable) - 1) return 0;
	executable[size] = '\0';
#endif
	char path[PATH_MAX];
	if (!realpath(executable, path)) return 0;
	char *slash = strrchr(path, '/');
	if (!slash) return 0;
	*slash = '\0';
	char archive[PATH_MAX];
	int n = snprintf(archive, sizeof(archive), "%s/%s", path, library);
	if (n > 0 && (size_t)n < sizeof(archive) && access(archive, R_OK) == 0) {
		snprintf(flag, PATH_MAX + 2, "-L%s", path);
		return 1;
	}
	n = snprintf(flag, PATH_MAX + 2, "-L%s/%s", path, WKY_COLLECTIONS_LIB_FROM_BIN);
	return n > 0 && n < PATH_MAX + 2;
}
#endif

int main(int argc, char **argv) {
	const char *src_path = NULL;
	const char *out_name = NULL;
	const char *c_header = NULL;
	const char *emit_obj = NULL;
	const char *emit_bc = NULL;
	const char *emit_ir = NULL;
	const char *emit_deps = NULL;
	const char *emit_interface = NULL;
	int emit_mir = 0;
	int check_mir = 0;
	const char *emit_mir_ir = NULL;
	const char *emit_mir_obj = NULL;
	int build_mir = 0;
	const char *manifest_path = NULL;
	const char *target_cpu = NULL;
	int strict_cert = 0;
	int release_mode = 0;
	const char *release_policy_path = NULL;
	const char *emit_release_manifest = NULL;
	int draft_mode = 0;
	int verify_contracts = 0;
	int verify_all = 0;
	int verify_inventory = 0;
	int explain_facts = 0;
	int explain_contracts = 0;
	int reinstate_checks = 0;
	int migrate_contracts = 0;
	int vir_check = 0;
	int vir_math_int = 0;
	int vc_cache_enable = 1;
	const char *vc_cache_dir = NULL;
	int vc_cache_stats = 0;
	int check_genesis = 0;
	const char *genesis_file = NULL;
	int asm_gate = 0;
	int forbid_entry_traps = 0;
	const char *asm_gate_obj = NULL;
	uint64_t max_stack_bytes = 65536u;
	int check_ct = 0;
	const char *spec_bind_path = NULL;
	const char *emit_c_shells = NULL;
	const char *emit_lean_challenge = NULL;
	const char *emit_lean_model = NULL;
	const char *verify_lean_model = NULL;
	const char *lean_model_cache = NULL;
	int use_lean_cache = 1;
	int lean_fallback_mode = 0; /* 0=off, 1=auto, 2=require */
	int only_lean_shards = 0;
	const char *interp_func = NULL;
	const char *interp_args = NULL;
	const char *check_alethe_path = NULL;
	const char *alethe_problem_path = NULL;
	int require_carcara = 0;
	const char *check_cpc_path = NULL;
	const char *cpc_problem_path = NULL;
	const char *cpc_sig_path = NULL;
	int require_ethos = 0;
	int qed_leaf = 0;
	const char *qed_challenge = NULL;
	const char *qed_candidate = NULL;
	const char *qed_challenge_mod = NULL;
	const char *qed_candidate_mod = NULL;
	const char *qed_search_path = NULL;
	const char *qed_env_audit = NULL;
	const char *qed_pins = NULL;
	const char *qed_cpc_sig = NULL;
	const char *qed_axioms = NULL;
	WkyCheckTier qed_tier = WKY_TIER_L1;
	int require_external_checkers = 0;
	int check_concurrency = 0;
	int sanitize_thread = 0;
	const char *meter_mesi_func = NULL;
	WkyMesiConfig mesi_cfg = { .cores = 4, .ops_per_core = 256, .seed = 0x574B59344D455349ULL };
	const char *anchor_base = NULL;
	const char *anchor_release = NULL;
	const char *delta_file = NULL;
	const char *today_override = NULL;
	const char *validate_package = NULL;
	int runtime_external = 0;
	int list_symbols = 0;
	const char *definition_spec = NULL;
	int opt_level = 2;
	int link_exe = 1;
	int debug_build = 0;
	int test_mode = 0;
	int enable_lto = 0;
	const char *pgo_gen = NULL;
	const char *pgo_use = NULL;
	int bounds_check_mode = 2; // safe by default; 1 = always, -1 = never
	int emit_hash = 0;
	int check_only = 0;
    const char *optimization_report=NULL;
	int json_diagnostics=0;
	const char *explain=NULL;
	int format=0, format_check=0;
    char *link_inputs[argc];
    char *link_flags[argc];
    const char *native_bitcode[argc];
    int link_input_count=0, link_flag_count=0;
    size_t native_bitcode_count=0;
    int link_cxx=0;
    int shared=0, archive=0;

	for (int i = 1; i < argc; i++) {
		if (strcmp(argv[i], "-o") == 0 && i + 1 < argc) {
			out_name = argv[++i];
        } else if (strcmp(argv[i], "--link-object") == 0 && i + 1 < argc) {
            link_inputs[link_input_count++]=argv[++i];
        } else if (strcmp(argv[i], "--link-bitcode") == 0 && i + 1 < argc) {
            native_bitcode[native_bitcode_count++]=argv[++i];
        } else if (strcmp(argv[i], "--link-c++") == 0) {
            link_cxx=1;
        } else if ((!strncmp(argv[i],"-L",2) || !strncmp(argv[i],"-l",2)) &&
                   (argv[i][2] || (i+1<argc && argv[i+1][0]!='-'))) {
            link_flags[link_flag_count++]=argv[i];
            if (!argv[i][2]) link_flags[link_flag_count++]=argv[++i];
        } else if (strcmp(argv[i], "--torch-ldflags") == 0) {
#if defined(WKY_TORCH_AVAILABLE) && WKY_TORCH_AVAILABLE
            printf("-L%s -lwky_torch -Wl,-rpath,%s\n", WKY_TORCH_BUILD_DIR, WKY_TORCH_BUILD_DIR);
            return 0;
#else
            fprintf(stderr, "still: built without LibTorch support (rebuild with -DSTILL_WITH_TORCH=ON)\n");
            return 1;
#endif
        } else if (strcmp(argv[i], "--shared") == 0) {
            shared=1;
        } else if (strcmp(argv[i], "--static-library") == 0) {
            archive=1;
        } else if (strcmp(argv[i], "--emit-c-header") == 0 && i + 1 < argc) {
            c_header=argv[++i];
        } else if (strcmp(argv[i], "--emit-obj") == 0 && i + 1 < argc) {
            emit_obj=argv[++i];
        } else if (strcmp(argv[i], "--emit-bc") == 0 && i + 1 < argc) {
            emit_bc=argv[++i];
        } else if (strcmp(argv[i], "--emit-ir") == 0 && i + 1 < argc) {
            emit_ir=argv[++i];
        } else if (strcmp(argv[i], "--emit-deps") == 0 && i + 1 < argc) {
            emit_deps=argv[++i];
        } else if (strcmp(argv[i], "--emit-interface") == 0 && i + 1 < argc) {
            emit_interface=argv[++i];
        } else if (strcmp(argv[i], "--emit-mir") == 0) {
            emit_mir = 1;
        } else if (strcmp(argv[i], "--check-mir") == 0) {
            check_mir = 1;
        } else if (strcmp(argv[i], "--emit-mir-ir") == 0 && i + 1 < argc) {
            emit_mir_ir = argv[++i];
        } else if (strcmp(argv[i], "--emit-mir-obj") == 0 && i + 1 < argc) {
            emit_mir_obj = argv[++i];
        } else if (strcmp(argv[i], "--build-mir") == 0) {
            build_mir = 1;
        } else if (strcmp(argv[i], "--manifest") == 0 && i + 1 < argc) {
            manifest_path = argv[++i];
        } else if (strcmp(argv[i], "--strict-cert") == 0) {
            strict_cert = 1;
        } else if (strcmp(argv[i], "--release") == 0) {
            release_mode = 1;
        } else if (strcmp(argv[i], "--release-policy") == 0 && i + 1 < argc) {
            release_policy_path = argv[++i];
        } else if (strcmp(argv[i], "--emit-release-manifest") == 0 && i + 1 < argc) {
            emit_release_manifest = argv[++i];
        } else if (strcmp(argv[i], "--draft") == 0) {
            draft_mode = 1;
        } else if (strncmp(argv[i], "--simd-target=", 14) == 0) {
            wky_set_simd_target_feature(argv[i] + 14);
        } else if (strncmp(argv[i], "--target-cpu=", 13) == 0) {
            target_cpu = argv[i] + 13;
        } else if (strcmp(argv[i], "--target-cpu") == 0 && i + 1 < argc) {
            target_cpu = argv[++i];
        } else if (strncmp(argv[i], "-march=", 7) == 0) {
            target_cpu = argv[i] + 7;
        } else if (strcmp(argv[i], "--simd-target") == 0 && i + 1 < argc) {
            wky_set_simd_target_feature(argv[++i]);
        } else if (strcmp(argv[i], "--verify-contracts") == 0) {
            verify_contracts = 1;
        } else if (strcmp(argv[i], "--verify-all") == 0) {
            verify_all = 1;
            verify_contracts = 1;
        } else if (strcmp(argv[i], "--verify-inventory") == 0) {
            verify_inventory = 1;
        } else if (strcmp(argv[i], "--explain-facts") == 0) {
            explain_facts = 1;
        } else if (strcmp(argv[i], "--explain-contracts") == 0) {
            explain_contracts = 1;
        } else if (strcmp(argv[i], "--reinstate-checks") == 0) {
            reinstate_checks = 1;
        } else if (strcmp(argv[i], "--migrate-contracts") == 0) {
            migrate_contracts = 1;
        } else if (strcmp(argv[i], "--vir-check") == 0) {
            vir_check = 1;
        } else if (strcmp(argv[i], "--vir-math-int") == 0) {
            vir_math_int = 1;
        } else if (strcmp(argv[i], "--no-vc-cache") == 0) {
            vc_cache_enable = 0;
        } else if (strncmp(argv[i], "--vc-cache-dir=", 15) == 0) {
            vc_cache_dir = argv[i] + 15;
        } else if (strcmp(argv[i], "--vc-cache-dir") == 0 && i + 1 < argc) {
            vc_cache_dir = argv[++i];
        } else if (strcmp(argv[i], "--vc-cache-stats") == 0) {
            vc_cache_stats = 1;
        } else if (strcmp(argv[i], "--diag-json") == 0) {
            json_diagnostics = 1;
        } else if (strcmp(argv[i], "--check-genesis") == 0) {
            check_genesis = 1;
        } else if (strcmp(argv[i], "--genesis-file") == 0 && i + 1 < argc) {
            genesis_file = argv[++i];
        } else if (strcmp(argv[i], "--asm-gate") == 0) {
            asm_gate = 1;
        } else if (strcmp(argv[i], "--forbid-entry-traps") == 0) {
            forbid_entry_traps = 1;
        } else if (strcmp(argv[i], "--asm-gate-obj") == 0 && i + 1 < argc) {
            asm_gate_obj = argv[++i];
        } else if (strcmp(argv[i], "--max-stack-bytes") == 0 && i + 1 < argc) {
            max_stack_bytes = strtoull(argv[++i], NULL, 0);
        } else if (strcmp(argv[i], "--check-ct") == 0) {
            check_ct |= 1;
        } else if (strcmp(argv[i], "--check-dit") == 0) {
            check_ct |= 3;
        } else if (strcmp(argv[i], "--spec-bind") == 0 && i + 1 < argc) {
            spec_bind_path = argv[++i];
        } else if (strcmp(argv[i], "--emit-c-shells") == 0 && i + 1 < argc) {
            emit_c_shells = argv[++i];
        } else if (strcmp(argv[i], "--emit-lean-challenge") == 0 && i + 1 < argc) {
            emit_lean_challenge = argv[++i];
        } else if (strcmp(argv[i], "--emit-lean-model") == 0 && i + 1 < argc) {
            emit_lean_model = argv[++i];
        } else if (strcmp(argv[i], "--verify-lean-model") == 0 && i + 1 < argc) {
            verify_lean_model = argv[++i];
        } else if (strcmp(argv[i], "--lean-model-cache") == 0 && i + 1 < argc) {
            lean_model_cache = argv[++i];
        } else if (strncmp(argv[i], "--lean-model-cache=", 19) == 0) {
            lean_model_cache = argv[i] + 19;
        } else if (strcmp(argv[i], "--no-lean-cache") == 0) {
            use_lean_cache = 0;
        } else if (strcmp(argv[i], "--auto-lean") == 0) {
            lean_fallback_mode = 1;
        } else if (strncmp(argv[i], "--lean-fallback=", 16) == 0) {
            const char *m = argv[i] + 16;
            if (!strcmp(m, "off")) lean_fallback_mode = 0;
            else if (!strcmp(m, "auto")) lean_fallback_mode = 1;
            else if (!strcmp(m, "require")) lean_fallback_mode = 2;
            else { fprintf(stderr, "still: --lean-fallback expects off, auto, or require\n"); return 2; }
        } else if (strcmp(argv[i], "--lean-fallback") == 0 && i + 1 < argc) {
            const char *m = argv[++i];
            if (!strcmp(m, "off")) lean_fallback_mode = 0;
            else if (!strcmp(m, "auto")) lean_fallback_mode = 1;
            else if (!strcmp(m, "require")) lean_fallback_mode = 2;
            else { fprintf(stderr, "still: --lean-fallback expects off, auto, or require\n"); return 2; }
        } else if (strcmp(argv[i], "--only-lean-shards") == 0) {
            only_lean_shards = 1;
        } else if (strcmp(argv[i], "--interp-func") == 0 && i + 1 < argc) {
            interp_func = argv[++i];
        } else if (strcmp(argv[i], "--interp-args") == 0 && i + 1 < argc) {
            interp_args = argv[++i];
        } else if (strcmp(argv[i], "--check-alethe") == 0 && i + 1 < argc) {
            check_alethe_path = argv[++i];
        } else if (strcmp(argv[i], "--alethe-problem") == 0 && i + 1 < argc) {
            alethe_problem_path = argv[++i];
        } else if (strcmp(argv[i], "--require-carcara") == 0) {
            require_carcara = 1;
        } else if (strcmp(argv[i], "--check-cpc") == 0 && i + 1 < argc) {
            check_cpc_path = argv[++i];
        } else if (strcmp(argv[i], "--cpc-problem") == 0 && i + 1 < argc) {
            cpc_problem_path = argv[++i];
        } else if (strcmp(argv[i], "--cpc-sig") == 0 && i + 1 < argc) {
            cpc_sig_path = argv[++i];
        } else if (strcmp(argv[i], "--require-ethos") == 0) {
            require_ethos = 1;
        } else if (strcmp(argv[i], "--qed-leaf") == 0) {
            qed_leaf = 1;
        } else if (strcmp(argv[i], "--qed-challenge") == 0 && i + 1 < argc) {
            qed_challenge = argv[++i];
        } else if (strcmp(argv[i], "--qed-candidate") == 0 && i + 1 < argc) {
            qed_candidate = argv[++i];
        } else if (strcmp(argv[i], "--qed-challenge-module") == 0 && i + 1 < argc) {
            qed_challenge_mod = argv[++i];
        } else if (strcmp(argv[i], "--qed-candidate-module") == 0 && i + 1 < argc) {
            qed_candidate_mod = argv[++i];
        } else if (strcmp(argv[i], "--qed-search-path") == 0 && i + 1 < argc) {
            qed_search_path = argv[++i];
        } else if (strcmp(argv[i], "--qed-env-audit") == 0 && i + 1 < argc) {
            qed_env_audit = argv[++i];
        } else if (strcmp(argv[i], "--qed-pins") == 0 && i + 1 < argc) {
            qed_pins = argv[++i];
        } else if (strcmp(argv[i], "--qed-cpc-sig") == 0 && i + 1 < argc) {
            qed_cpc_sig = argv[++i];
        } else if (strcmp(argv[i], "--qed-axioms") == 0 && i + 1 < argc) {
            qed_axioms = argv[++i];
        } else if (strcmp(argv[i], "--qed-tier") == 0 && i + 1 < argc) {
            const char *t = argv[++i];
            if (!strcmp(t, "L0")) qed_tier = WKY_TIER_L0;
            else if (!strcmp(t, "L1")) qed_tier = WKY_TIER_L1;
            else if (!strcmp(t, "L2")) qed_tier = WKY_TIER_L2;
            else { fprintf(stderr, "still: --qed-tier expects L0, L1, or L2\n"); return 2; }
        } else if (strcmp(argv[i], "--require-external-checkers") == 0) {
            require_external_checkers = 1;
        } else if (strcmp(argv[i], "--check-concurrency") == 0) {
            check_concurrency = 1;
        } else if (strcmp(argv[i], "--sanitize-thread") == 0) {
            sanitize_thread = 1;
        } else if (strcmp(argv[i], "--meter-mesi") == 0 && i + 1 < argc) {
            meter_mesi_func = argv[++i];
        } else if (strcmp(argv[i], "--mesi-cores") == 0 && i + 1 < argc) {
            mesi_cfg.cores = (uint32_t)strtoul(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--mesi-ops") == 0 && i + 1 < argc) {
            mesi_cfg.ops_per_core = (uint32_t)strtoul(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--mesi-seed") == 0 && i + 1 < argc) {
            mesi_cfg.seed = strtoull(argv[++i], NULL, 0);
        } else if (strcmp(argv[i], "--mesi-min-scaling") == 0 && i + 1 < argc) {
            mesi_cfg.min_scaling = strtod(argv[++i], NULL);
        } else if (strcmp(argv[i], "--mesi-max-skew") == 0 && i + 1 < argc) {
            mesi_cfg.max_skew = strtod(argv[++i], NULL);
        } else if (strcmp(argv[i], "--mesi-no-false-sharing") == 0) {
            mesi_cfg.enforce_false_sharing = 1;
            mesi_cfg.max_false_sharing = 0;
        } else if (strcmp(argv[i], "--anchor-base") == 0 && i + 1 < argc) {
            anchor_base = argv[++i];
        } else if (strcmp(argv[i], "--anchor-release") == 0 && i + 1 < argc) {
            anchor_release = argv[++i];
        } else if (strcmp(argv[i], "--delta-file") == 0 && i + 1 < argc) {
            delta_file = argv[++i];
        } else if (strcmp(argv[i], "--today") == 0 && i + 1 < argc) {
            today_override = argv[++i];
        } else if (strcmp(argv[i], "--validate-package") == 0 && i + 1 < argc) {
            validate_package = argv[++i];
        } else if (strncmp(argv[i], "--vcc", 5) == 0 &&
                   (argv[i][5] == '-' || argv[i][5] == '=' || argv[i][5] == '\0')) {
            fprintf(stderr,
                    "still: error: legacy VCC flag '%s' is not supported; the VCC backend has been retired (use the supported LLVM 21 backend)\n",
                    argv[i]);
            return 2;
        } else if (strncmp(argv[i], "--runtime-mode=", 15) == 0) {
            const char *rm = argv[i] + 15;
            if (!strcmp(rm, "embed")) runtime_external = 0;
            else if (!strcmp(rm, "external")) runtime_external = 1;
            else { fprintf(stderr, "still: --runtime-mode expects embed or external\n"); return 2; }
        } else if (strcmp(argv[i], "--symbols") == 0) {
            list_symbols = 1;
        } else if (strcmp(argv[i], "--definition") == 0 && i + 1 < argc) {
            definition_spec = argv[++i];
		} else if (strcmp(argv[i], "-c") == 0) {
			link_exe = 0;
		} else if (strcmp(argv[i], "--debug") == 0 || strcmp(argv[i], "-g") == 0) {
			debug_build = 1;
		} else if (strcmp(argv[i], "--test") == 0) {
			test_mode = 1;
		} else if (strcmp(argv[i], "--lto") == 0) {
			enable_lto = 1;
		} else if (strncmp(argv[i], "--pgo-gen", 9) == 0) {
			if (argv[i][9] == '=')
				pgo_gen = &argv[i][10];
			else
				pgo_gen = "default.profraw";
		} else if (strncmp(argv[i], "--pgo-use", 9) == 0) {
			if (argv[i][9] == '=')
				pgo_use = &argv[i][10];
			else if (i + 1 < argc && argv[i + 1][0] != '-')
				pgo_use = argv[++i];
		} else if (strncmp(argv[i], "--bounds-check=", 15) == 0) {
			const char *bm = &argv[i][15];
			if (strcmp(bm, "always") == 0)
				bounds_check_mode = 1;
			else if (strcmp(bm, "safe") == 0)
				bounds_check_mode = 2;
			else if (strcmp(bm, "never") == 0)
				bounds_check_mode = -1;
		} else if (strcmp(argv[i], "--emit-hash") == 0) {
			emit_hash = 1;
		} else if (strcmp(argv[i], "--check") == 0) {
			check_only = 1;
        } else if (!strcmp(argv[i],"--optimization-report")) {
            optimization_report="optimization.json";
        } else if (!strncmp(argv[i],"--optimization-report=",22)) {
            optimization_report=argv[i]+22;
            if (!*optimization_report) { fprintf(stderr,"still: optimization report path is empty\n"); return 2; }
		} else if (!strcmp(argv[i],"--diagnostic-format=json")) {
			json_diagnostics=1;
		} else if (!strcmp(argv[i],"--diagnostic-format=text")) {
			json_diagnostics=0;
		} else if (!strcmp(argv[i],"--explain") && i+1<argc) {
			explain=argv[++i];
		} else if (!strcmp(argv[i],"--format") || !strcmp(argv[i],"--fmt")) {
			format=1;
		} else if (!strcmp(argv[i],"--format-check")) {
			format=1; format_check=1;
		} else if (strcmp(argv[i], "--color=always") == 0 ||
				   strcmp(argv[i], "--color=auto") == 0) {
			timbr_color_override =
				strcmp(argv[i], "--color=always") == 0 ? 1 : 0;
		} else if (strcmp(argv[i], "--color=never") == 0) {
			timbr_color_override = -1;
		} else if (strncmp(argv[i], "-O", 2) == 0 &&
				   argv[i][2] >= '0' && argv[i][2] <= '3' && !argv[i][3]) {
			opt_level = argv[i][2] - '0';
		} else if (strcmp(argv[i], "--version") == 0) {
			printf("still %s\n", STILL_VERSION);
			return 0;
		} else if (strcmp(argv[i], "-h") == 0 ||
				   strcmp(argv[i], "--help") == 0) {
			usage(argv[0]);
			return 0;
		} else if (argv[i][0] == '-') {
			fprintf(stderr, "still: unknown option '%s'\n", argv[i]);
			usage(argv[0]);
			return 2;
		} else {
			src_path = argv[i];
		}
	}

	still_diag_set_json(json_diagnostics);
	if (explain) return still_diag_explain(explain);
	if (validate_package) {
		Arena pkg_arena;
		arena_init(&pkg_arena, 16384);
		WkyPackage pkg;
		char err[256] = "";
		int ok = wky_package_load(&pkg_arena, validate_package, &pkg, err, sizeof(err));
		if (!ok) {
			fprintf(stderr, "still: invalid package manifest '%s': %s\n", validate_package, err);
			arena_free(&pkg_arena);
			return 1;
		}
		printf("{\"name\":\"%s\",\"version\":\"%s\",\"entry\":\"%s\",\"hash\":\"%s\",\"deps\":%zu}\n",
		       pkg.name, pkg.version, pkg.entry, pkg.manifest_hash_hex, pkg.dep_count);
		arena_free(&pkg_arena);
		return 0;
	}
	if (asm_gate_obj) {
		Arena ag_arena;
		arena_init(&ag_arena, 65536);
		WkyAsmReport rep;
		char aerr[1024] = "";
		WkyAsmStatus st = wky_asm_gate_check_file(&ag_arena, asm_gate_obj, NULL,
		                                          max_stack_bytes, check_ct, &rep,
		                                          aerr, sizeof(aerr));
		if (st != WKY_ASM_OK) {
			if (json_diagnostics) {
				emit_verify_diag_json("asm_gate", "E0009",
				                      rep.err_file ? rep.err_file : asm_gate_obj,
				                      rep.err_line, rep.err_col,
				                      rep.err_func, aerr, NULL, rep.err_hint,
				                      NULL, 0, 0, NULL);
			} else {
				fprintf(stderr, "still: asm-gate FAILED (%d): %s\n", (int)st, aerr);
			}
			arena_free(&ag_arena);
			return 1;
		}
		printf("asm-gate: PASS (%s, %u funcs, worst_stack=%llu bytes%s%s)\n",
		       rep.arch == WKY_ASM_ARCH_ARM64 ? "arm64" : "x86-64",
		       rep.funcs_checked, (unsigned long long)rep.worst_stack_bytes,
		       rep.worst_func ? " at " : "", rep.worst_func ? rep.worst_func : "");
		arena_free(&ag_arena);
		return 0;
	}
	if (check_alethe_path) {
		Arena al_arena;
		arena_init(&al_arena, 65536);
		WkyAletheReport rep;
		char aerr[1024] = "";
		WkyAletheStatus st = wky_alethe_verify_proof(&al_arena, alethe_problem_path,
		                                             check_alethe_path, NULL,
		                                             require_carcara, &rep,
		                                             aerr, sizeof(aerr));
		if (st != WKY_ALETHE_OK) {
			fprintf(stderr, "still: alethe check FAILED (%d): %s\n", (int)st, aerr);
			arena_free(&al_arena);
			return 1;
		}
		printf("alethe: PASS (steps=%u, assumes=%u, trust=%u, carcara=%s)\n",
		       rep.step_count, rep.assume_count, rep.trust_count,
		       rep.carcara_passed ? "pass" : (rep.carcara_invoked ? "fail" : "unavailable"));
		arena_free(&al_arena);
		return 0;
	}
	if (check_cpc_path) {
		WkyAletheReport rep;
		char cerr[1024] = "";
		WkyAletheStatus st = wky_ethos_verify_cpc(cpc_problem_path, check_cpc_path,
		                                          cpc_sig_path, require_ethos,
		                                          &rep, cerr, sizeof(cerr));
		if (st != WKY_ALETHE_OK) {
			fprintf(stderr, "still: cpc check FAILED (%d): %s\n", (int)st, cerr);
			return 1;
		}
		printf("cpc: PASS (ethos=%s)\n", rep.carcara_passed ? "correct" : "unavailable");
		return 0;
	}
	if (qed_leaf) {
		Arena q_arena;
		arena_init(&q_arena, 65536);
		WkyQedConfig cfg = {
			.challenge_path = qed_challenge,
			.candidate_path = qed_candidate,
			.challenge_module = qed_challenge_mod,
			.candidate_module = qed_candidate_mod,
			.lean_search_path = qed_search_path,
			.env_audit_script = qed_env_audit,
			.pins_path = qed_pins,
			.cpc_sig_path = qed_cpc_sig ? qed_cpc_sig : cpc_sig_path,
			.axioms_json_path = qed_axioms,
			.tier = qed_tier,
			.require_external_checkers = require_external_checkers
		};
		WkyQedReport rep;
		char qerr[1024] = "";
		WkyQedStatus st = wky_qed_leaf_run(&q_arena, &cfg, &rep, qerr, sizeof(qerr));
		if (st != WKY_QED_OK) {
			if (json_diagnostics) {
				emit_verify_diag_json("qed_leaf", "E0009",
				                      rep.wky_src_file[0] ? rep.wky_src_file
				                          : (qed_candidate ? qed_candidate : qed_challenge),
				                      rep.wky_src_line, rep.wky_src_col,
				                      rep.wky_src_fn[0] ? rep.wky_src_fn : NULL,
				                      qerr, NULL, NULL, NULL, 0, 0, NULL);
			} else {
				fprintf(stderr, "still: qed-leaf FAILED (%d): %s\n", (int)st, qerr);
			}
			arena_free(&q_arena);
			return 1;
		}
		printf("qed-leaf: PASS (tier=L%d, pins=%u, challenge=%.16s, cpc_tree=%.16s, env_audit=%d, con_leche=%d, con_ron=%d, con_agua=%d, lake=%d)\n",
		       (int)qed_tier, rep.pins_checked,
		       rep.challenge_sha256[0] ? rep.challenge_sha256 : "none",
		       rep.cpc_tree_sha256[0] ? rep.cpc_tree_sha256 : "none",
		       rep.env_audit_status,
		       rep.con_leche_status, rep.con_ron_status,
		       rep.con_agua_status, rep.lake_paranoid_status);
		arena_free(&q_arena);
		return 0;
	}
    if (!src_path && !manifest_path) {
		usage(argv[0]);
		return 2;
    }
    if (release_mode) {
        if (draft_mode) {
            fprintf(stderr, "still: --draft is development-only and forbidden with --release\n");
            return 2;
        }
        if (bounds_check_mode < 0) {
            fprintf(stderr, "still: --bounds-check=never is forbidden with --release\n");
            return 2;
        }
        strict_cert = 1;
        verify_all = 1;
        verify_contracts = 1;
        forbid_entry_traps = 1;
        asm_gate = 1;
        check_concurrency = 1;
        vc_cache_enable = 0;
    }
    if ((shared || archive) && (!link_exe || !out_name || (shared && archive) ||
        (archive && (link_input_count || link_flag_count)))) {
        fprintf(stderr,"still: select one library mode with -o; static archives take only the Whisky object\n");
        return 2;
    }
    if (archive && out_name[0] == '-') {
        fprintf(stderr,"still: prefix an archive path beginning with '-' with './'\n");
        return 2;
    }
    if (optimization_report && (check_only || format)) {
        fprintf(stderr,"still: optimization reports require code generation; --check and --format do not write artifacts\n");
        return 2;
    }
    if (c_header && (check_only || format || !*c_header)) {
        fprintf(stderr,"still: --emit-c-header requires an output path and code generation\n");
        return 2;
    }
    int query_mode = list_symbols || definition_spec;
    int explicit_out_name = (out_name != NULL);
    int isolate_artifacts = emit_obj || emit_bc || emit_ir || emit_deps || emit_interface;
    if ((emit_obj && !*emit_obj) || (emit_bc && !*emit_bc) || (emit_ir && !*emit_ir) ||
        (emit_deps && !*emit_deps) || (emit_interface && !*emit_interface)) {
        fprintf(stderr,"still: explicit artifact path cannot be empty\n");
        return 2;
    }
    if (isolate_artifacts && (check_only || format || query_mode)) {
        fprintf(stderr,"still: artifact outputs require code generation\n");
        return 2;
    }

	timbr_init();
	// One summary line per process, on every exit path (parser errors exit
	// from main; codegen errors call exit(1) deep inside emission).
	atexit(still_diag_summary);

    Arena a;
    arena_init(&a, 1024 * 1024 * 10);
    /* Optional wky.toml support: single-file builds work with zero manifest.
     * Directory input `<dir>/` auto-detects `<dir>/wky.toml`. */
    WkyPackage active_pkg;
    int has_active_pkg = 0;
    char spec_mir_hash[65] = "";
    if (!manifest_path && src_path) {
        struct stat st;
        if (!stat(src_path, &st) && S_ISDIR(st.st_mode)) {
            size_t len = strlen(src_path) + sizeof("/wky.toml");
            char *cand = arena_alloc(&a, len);
            snprintf(cand, len, "%s/wky.toml", src_path);
            manifest_path = cand;
        }
    }
    if (manifest_path) {
        char perr[256] = "";
        if (!wky_package_load(&a, manifest_path, &active_pkg, perr, sizeof(perr))) {
            fprintf(stderr, "still: invalid package manifest '%s': %s\n", manifest_path, perr);
            arena_free(&a);
            return 1;
        }
        has_active_pkg = 1;
        if (active_pkg.kind == WKY_PKG_IMPL) {
            if (!verify_spec_package_for_impl(&a, manifest_path, &active_pkg, spec_mir_hash)) {
                arena_free(&a);
                return 1;
            }
        }
        src_path = resolve_manifest_rel(&a, manifest_path, active_pkg.entry);
    }
    if (!out_name && link_exe) {
        const char *stem_end=strrchr(src_path,'.');
        size_t length=stem_end ? (size_t)(stem_end-src_path) : strlen(src_path);
        char *name=arena_alloc(&a,length+1);
        memcpy(name,src_path,length); name[length]='\0'; out_name=name;
    }

	char **import_deps = NULL;
	size_t import_dep_count = 0;
	char *expanded = expand_imports_with_deps(src_path, &a, &import_deps, &import_dep_count);
	still_diag_set_source(expanded,(int)strlen(expanded));
	char source_hash_hex[65];
	still_sha256_hex((const unsigned char *)expanded, strlen(expanded), source_hash_hex);

	Lexer lex;
	// src_path is const (argv); the lexer wants a char* it never mutates.
	char *owned_path = arena_strdup(&a, src_path);
	lexer_init(&lex, expanded, &a, owned_path); // expanded is malloc'd, lexer treats it as read-only

	Parser p;
	parser_init(&p, &lex, &a);

	ASTNode *root = parse_program(&p);

	if (p.had_error || lex.had_error)
		exit(1); // atexit hook prints the summary
	if (format) {
		char *original=read_file(src_path);
		char *formatted=format_source(original,src_path,&a);
		if (!formatted) return 1;
		int needs_format=strcmp(original,formatted)!=0;
		if (!format_check) fputs(formatted,stdout);
		free(original); free(formatted); free(expanded); arena_free(&a);
		return format_check && needs_format ? 1 : 0;
	}
	if (query_mode) {
		int rc = list_symbols ? emit_symbols_json(root, src_path)
		                      : emit_definition_json(root, src_path, definition_spec);
		free(expanded);
		arena_free(&a);
		return rc;
	}
	/* Unified wky_mir compilation pipeline (sole backend — zero legacy fallback). */
	char today_buf[16];
	const char *today_iso = today_override;
	if (!today_iso) {
		time_t now = time(NULL);
		struct tm tmv;
		gmtime_r(&now, &tmv);
		snprintf(today_buf, sizeof(today_buf), "%04d-%02d-%02d",
		         tmv.tm_year + 1900, tmv.tm_mon + 1, tmv.tm_mday);
		today_iso = today_buf;
	}
	if (strict_cert && draft_mode) {
		fprintf(stderr, "still: --draft is forbidden under --strict-cert\n");
		free(expanded);
		arena_free(&a);
		return 1;
	}

	int has_analysis_tool_flag = emit_mir || check_mir || emit_mir_ir || emit_mir_obj ||
	                             verify_contracts || strict_cert || vir_check || check_genesis || genesis_file ||
	                             asm_gate || anchor_base || anchor_release || check_concurrency ||
	                             meter_mesi_func || spec_bind_path || emit_c_shells ||
	                             emit_lean_challenge || interp_func;
	int explicit_build_flag = build_mir || check_only || emit_obj || emit_bc || emit_ir ||
	                          emit_deps || emit_interface || c_header || optimization_report ||
	                          shared || archive || test_mode || !link_exe ||
	                          (explicit_out_name && !emit_mir_obj);
	int want_default_build = !has_analysis_tool_flag || explicit_build_flag;

	MirDiagList diags;
	mir_diag_init(&diags, &a);
	MirModule *mir = mir_build_from_ast(&a, src_path, root, &diags);
	if (migrate_contracts) {
		int mrc = run_migrate_contracts(src_path, mir);
		free(expanded);
		arena_free(&a);
		return mrc;
	}
	mir->strict_cert = strict_cert;
	mir->release_mode = release_mode;
	mir->draft_mode = draft_mode;
	WkyReleasePolicy release_policy = {0};
	const WkyReleasePolicy *release_policy_ptr = NULL;
	if (release_policy_path) {
		char rperr[512] = "";
		if (!wky_release_policy_load(&a, release_policy_path, &release_policy, rperr, sizeof(rperr))) {
			fprintf(stderr, "still: invalid release policy: %s\n", rperr);
			free(expanded);
			arena_free(&a);
			return 2;
		}
		release_policy_ptr = &release_policy;
	}
	WkyContractCacheStats last_cstats = {0};
	int conc_checked = 0;
	int asm_checked = 0;
	mir->forbid_entry_traps = forbid_entry_traps;
	mir->sanitize_thread = sanitize_thread;
	mir->today_iso = today_iso;
	mir->uses_print |= p.uses_print;
	mir->debug_build = debug_build;
	mir->test_mode = test_mode;
	mir->bounds_check_mode = bounds_check_mode;
	mir->runtime_external = runtime_external;
	if (has_active_pkg) {
		mir->package_name = active_pkg.name;
		mir->is_spec_package = (active_pkg.kind == WKY_PKG_SPEC);
	}

	int need_verify = want_default_build || check_mir || emit_mir_ir || emit_mir_obj ||
	                  strict_cert || release_mode || verify_contracts || vir_check || check_genesis || genesis_file ||
	                  asm_gate || anchor_base || anchor_release || check_concurrency ||
	                  spec_bind_path || emit_c_shells || emit_lean_challenge || interp_func;
	mir->verify_all = verify_all;
	mir->verify_contracts = verify_contracts;
	mir->lean_fallback_mode = lean_fallback_mode;
	mir->lean_fallback_cache_dir = lean_model_cache ? lean_model_cache : vc_cache_dir;
	mir->lean_fallback_proof = verify_lean_model;
	mir->lean_fallback_no_cache = (!use_lean_cache || !vc_cache_enable || strict_cert || release_mode);
	mir->source_path = src_path;
	mir->explain_facts = explain_facts;
	mir->explain_contracts = explain_contracts;
	mir->reinstate_checks = reinstate_checks;
	load_generic_metadata(&a, mir, &p);
    if (!draft_mode && !diags.count && !verify_generic_templates(&a, mir, &p)) {
        free(expanded);
        arena_free(&a);
        return 1;
    }
    if (release_mode) {
        for (const MirGenericFunction *generic = mir->generic_functions; generic; generic = generic->next) {
            if (!generic->is_pub || generic->is_library || generic->proved_all) continue;
            fprintf(stderr, "%s:%u: release requires proof for all instances of public generic '%s'\n",
                    generic->file, generic->line, generic->name);
            free(expanded);
            arena_free(&a);
            return 1;
        }
    }
	int ok = need_verify ? mir_verify_module(mir, &diags) : (diags.count == 0);
	if (emit_mir) {
		char hash[65];
		mir_hash_module(mir, hash);
		fputs(mir_print_module(&a, mir), stdout);
		printf("// wky_mir_sha256: %s\n", hash);
		if (spec_mir_hash[0]) printf("// wky_spec_mir_sha256: %s\n", spec_mir_hash);
	}
	if ((need_verify || diags.count > 0) && !ok) {
		for (MirDiagnostic *d = diags.head; d; d = d->next) {
			const char *df = d->file ? d->file : src_path;
			uint32_t dc = d->col ? d->col : 1u;
			if (json_diagnostics) {
				emit_verify_diag_json("mir", mir_diag_code_str(d->code, d->message),
				                      df, d->line, dc, d->func_name,
				                      d->message, NULL, d->note,
				                      df, d->secondary_line, d->secondary_col, d->secondary_msg);
			} else {
				fprintf(stderr, "%s:%u:%u: MIR error [%d] in %s (line %u): %s\n",
				        df, d->line, dc, (int)d->code, d->func_name, d->line, d->message);
				print_source_line_snippet(stderr, df, d->line, dc);
				if (d->secondary_line > 0 && d->secondary_msg) {
					uint32_t sc = d->secondary_col ? d->secondary_col : 1u;
					fprintf(stderr, "%s:%u:%u: note: %s\n", df, d->secondary_line, sc, d->secondary_msg);
					print_source_line_snippet(stderr, df, d->secondary_line, sc);
				}
				if (d->note) fprintf(stderr, "  hint: %s\n", d->note);
			}
		}
		if (verify_inventory) wky_verify_print_inventory(stdout, mir, json_diagnostics);
		free(expanded);
		arena_free(&a);
		return 1;
	}
	if (need_verify) {
		WkyConcReport crep;
		char conc_err[1024] = "";
		WkyConcStatus cst = wky_concurrency_verify_module(&a, mir, &crep, conc_err, sizeof(conc_err));
		if (cst != WKY_CONC_OK) {
			if (json_diagnostics) {
				emit_verify_diag_json("concurrency", "E0009",
				                      crep.err_file ? crep.err_file : src_path,
				                      crep.err_line, crep.err_col,
				                      crep.err_func, conc_err, NULL, crep.err_hint,
				                      crep.err_file ? crep.err_file : src_path,
				                      crep.sec_line, crep.sec_col, crep.sec_msg);
			} else {
				const char *cf = crep.err_file ? crep.err_file : src_path;
				fprintf(stderr, "still: concurrency check FAILED (%d): %s\n", (int)cst, conc_err);
				if (crep.err_line > 0)
					print_source_line_snippet(stderr, cf, crep.err_line, crep.err_col ? crep.err_col : 1u);
				if (crep.sec_line > 0 && crep.sec_msg) {
					fprintf(stderr, "%s:%u:%u: note: %s\n",
					        cf, crep.sec_line, crep.sec_col ? crep.sec_col : 1u, crep.sec_msg);
					print_source_line_snippet(stderr, cf, crep.sec_line, crep.sec_col ? crep.sec_col : 1u);
				}
			}
			if (verify_inventory) wky_verify_print_inventory(stdout, mir, json_diagnostics);
			free(expanded);
			arena_free(&a);
			return 1;
		}
		if (check_concurrency) {
			printf("concurrency: PASS (funcs=%u, lock_ops=%u, linearizable=%u, sharded=%u, lock_free=%u, wait_free=%u, cpc_ethos=%d)\n",
			       crep.funcs_checked, crep.lock_ops_checked,
			       crep.linearizable_funcs_checked, crep.sharded_funcs_certified,
			       crep.lock_free_funcs_checked, crep.wait_free_funcs_checked,
			       crep.cpc_ethos_certified);
		}
		conc_checked = 1;
	}
	if (meter_mesi_func) {
		WkyMesiReport mrep;
		char merr[1024] = "";
		WkyMesiStatus mst = wky_mesi_meter_func(mir, meter_mesi_func, &mesi_cfg, &mrep, merr, sizeof(merr));
		if (mst != WKY_MESI_OK) {
			fprintf(stderr, "still: mesi-meter FAILED (%d): %s\n", (int)mst, merr);
			free(expanded);
			arena_free(&a);
			return 1;
		}
		printf("mesi-meter: PASS (%s, cores=%u, ops=%llu, stride=%uB, scaling=%.2fx, invalidations=%llu, false_sharing=%llu, stalls=%llu, shards=%llu, skew=%.2fx)\n",
		       meter_mesi_func, mrep.cores, (unsigned long long)mrep.total_ops,
		       mrep.effective_lock_stride, mrep.scaling_efficiency,
		       (unsigned long long)mrep.mesi_invalidations,
		       (unsigned long long)mrep.false_sharing_events,
		       (unsigned long long)mrep.lock_contention_stalls,
		       (unsigned long long)mrep.distinct_shards_hit,
		       mrep.shard_skew_ratio);
	}
	if (check_genesis || genesis_file) {
		WkyGenesisSpec gspec;
		const WkyGenesisSpec *gptr = NULL;
		char gerr[1024] = "";
		if (genesis_file) {
			if (!wky_genesis_parse_file(&a, genesis_file, &gspec, gerr, sizeof(gerr))) {
				fprintf(stderr, "still: invalid genesis file '%s': %s\n", genesis_file, gerr);
				free(expanded);
				arena_free(&a);
				return 1;
			}
			gptr = &gspec;
		}
		WkyGenesisStatus gs = wky_genesis_verify_module(&a, mir, gptr, stdout, gerr, sizeof(gerr));
		if (gs != WKY_GENESIS_OK) {
			fprintf(stderr, "still: genesis check FAILED (%d): %s\n", (int)gs, gerr);
			free(expanded);
			arena_free(&a);
			return 1;
		}
	}
	int auto_verify_contracts = (want_default_build && !draft_mode &&
	                             !emit_mir_ir && !emit_mir_obj &&
	                             mir_module_has_contract_annotations(mir));
	if (verify_contracts || strict_cert || auto_verify_contracts || explain_contracts) {
		WkyContractCacheOpts copts = {
			.enable_cache = vc_cache_enable,
			.cache_dir = vc_cache_dir
		};
		WkyContractCacheStats cstats = {0};
		WkyContractDiag cdiag = {0};
		char cerr[2048] = "";
		if (!verify_contracts && !strict_cert && !auto_verify_contracts && explain_contracts) {
			/* Reporting-only mode: infer summaries without failing ordinary builds. */
			(void)wky_verify_module_contracts_ex(&a, mir, 0, &copts, &cstats, &cdiag, cerr, sizeof(cerr));
			wky_verify_print_contract_explain(stdout, mir, json_diagnostics);
		} else {
			WkyContractStatus cs = wky_verify_module_contracts_ex(&a, mir,
			                                                      verify_contracts || auto_verify_contracts,
			                                                      &copts, &cstats, &cdiag,
			                                                      cerr, sizeof(cerr));
			if (cs != WKY_CONTRACT_OK) {
				if (json_diagnostics) {
					emit_verify_diag_json_ex(cdiag.kind ? cdiag.kind : "smt",
					                         cdiag.category, "E0009",
					                         cdiag.file ? cdiag.file : src_path,
					                         cdiag.line, cdiag.col,
					                         cdiag.func_name, cerr,
					                         cdiag.counterexample, cdiag.hint,
					                         NULL, 0, 0, NULL);
				} else {
					fprintf(stderr, "still: contract verification FAILED (%d) [%s]: %s\n",
					        (int)cs, cdiag.category ? cdiag.category : "verify", cerr);
				}
				if (explain_contracts) wky_verify_print_contract_explain(stdout, mir, json_diagnostics);
				if (verify_inventory) wky_verify_print_inventory(stdout, mir, json_diagnostics);
				free(expanded);
				arena_free(&a);
				return 1;
			}
			if (explain_contracts) wky_verify_print_contract_explain(stdout, mir, json_diagnostics);
		}
		last_cstats = cstats;
		if (vc_cache_stats) {
			printf("vc-cache: hits=%u misses=%u writes=%u funcs=%u proved_insns=%u obligations=%u elapsed_ms=%.2f\n",
			       cstats.cache_hits, cstats.cache_misses, cstats.cache_writes,
			       cstats.funcs_checked, cstats.insns_proved_trap_free,
			       cstats.obligations_checked, cstats.elapsed_ms);
		}
	}
	if (vir_check) {
		uint32_t vir_funcs = 0, vir_obs = 0;
		VirArithMode vmode = vir_math_int ? VIR_ARITH_MATH_INT : VIR_ARITH_BV;
		for (MirFunc *fn = mir->funcs; fn; fn = fn->next) {
			if (fn->is_extern || fn->block_count == 0) continue;
			if (fn->name && strcmp(fn->name, "__wky_globals_init") == 0) continue;
			VirFunc vf = {0};
			char verr[1024] = "";
			(void)dx_compile_func_contracts(&a, mir, fn, vmode == VIR_ARITH_MATH_INT, verr, sizeof(verr));
			if (!vir_verify_func_strict(&a, mir, fn, vmode, cpc_sig_path, &vf, verr, sizeof(verr))) {
				for (MirFunc *rf = mir->funcs; rf; rf = rf->next) {
					rf->depth_bound_proved = 0;
					if (rf->evidence.depth == WKY_PROP_VERIFIED && rf->assurance.max_depth > 0)
						rf->evidence.depth = WKY_PROP_UNRESOLVED;
				}
				if (strstr(verr, "[unsupported_semantics]")) fn->evidence.vir_cpc = WKY_PROP_UNSUPPORTED;
				else if (strstr(verr, "[solver_limit]") || strstr(verr, "[invalid_certificate]"))
					fn->evidence.vir_cpc = WKY_PROP_UNRESOLVED;
				else fn->evidence.vir_cpc = WKY_PROP_FAILED;
				fprintf(stderr, "still: vir check FAILED: %s\n", verr);
				if (verify_inventory) wky_verify_print_inventory(stdout, mir, json_diagnostics);
				free(expanded);
				arena_free(&a);
				return 1;
			}
			fn->evidence.vir_cpc = WKY_PROP_VERIFIED;
			if (vf.depth_bound_proved) {
				fn->depth_bound_proved = 1;
				fn->evidence.depth = WKY_PROP_VERIFIED;
			}
			vir_funcs++;
			vir_obs += vf.ob_count;
		}
		printf("vir: PASS (%u funcs, %u obligations certified via cvc5 CPC + Ethos, mode=%s)\n",
		       vir_funcs, vir_obs, vir_math_int ? "math_int" : "bv");
	}
	if (anchor_base || anchor_release) {
		WkyDeltaSpec dspec;
		const WkyDeltaSpec *dptr = NULL;
		char derr[1024] = "";
		if (delta_file) {
			if (!wky_delta_parse_file(&a, delta_file, &dspec, derr, sizeof(derr))) {
				fprintf(stderr, "still: invalid delta file '%s': %s\n", delta_file, derr);
				free(expanded);
				arena_free(&a);
				return 1;
			}
			dptr = &dspec;
		}
		const char *anchors[2] = { anchor_base, anchor_release };
		const char *labels[2] = { "merge-base", "release-epoch" };
		for (int ai = 0; ai < 2; ++ai) {
			if (!anchors[ai]) continue;
			MirDiagList adiags;
			mir_diag_init(&adiags, &a);
			MirModule *amod = load_and_build_mir(&a, anchors[ai], 0, today_iso, &adiags);
			if (!amod) {
				fprintf(stderr, "still: failed to parse anchor '%s'\n", anchors[ai]);
				free(expanded);
				arena_free(&a);
				return 1;
			}
			WkyDeltaStatus ds = wky_delta_verify_anchor(&a, labels[ai], amod, mir, dptr,
			                                            stdout, derr, sizeof(derr));
			if (ds != WKY_DELTA_OK) {
				int is_unknown = (ds == WKY_DELTA_ESCALATE_AUDIT || ds == WKY_DELTA_SOLVER_ERROR);
				const char *dcat = is_unknown ? "unknown_compatibility" : "breaking_delta";
				if (json_diagnostics) {
					uint32_t dl = 0, dc = 0;
					parse_loc_prefix(derr, &dl, &dc);
					emit_verify_diag_json_ex("delta", dcat, "E0009", src_path, dl, dc, NULL, derr,
					                         NULL, is_unknown ? "manual compatibility review required" : NULL,
					                         NULL, 0, 0, NULL);
				} else {
					fprintf(stderr, "still: delta check FAILED (%d) [%s]: %s%s\n",
					        (int)ds, dcat, derr,
					        is_unknown ? " (UNKNOWN compatibility — manual review required)" : "");
				}
				free(expanded);
				arena_free(&a);
				return 1;
			}
		}
	}
	if (spec_bind_path) {
		MirDiagList sdiags;
		mir_diag_init(&sdiags, &a);
		MirModule *smod = load_and_build_mir(&a, spec_bind_path, 0, today_iso, &sdiags);
		if (!smod) {
			fprintf(stderr, "still: failed to parse spec '%s'\n", spec_bind_path);
			free(expanded);
			arena_free(&a);
			return 1;
		}
		WkyBindReport brep;
		char berr[1024] = "";
		WkyBindStatus bs = wky_spec_bind_modules(&a, smod, mir, &brep, berr, sizeof(berr));
		if (bs != WKY_BIND_OK) {
			fprintf(stderr, "still: spec-bind FAILED (%d): %s\n", (int)bs, berr);
			free(expanded);
			arena_free(&a);
			return 1;
		}
		printf("spec-bind: PASS (funcs=%u, abi_structs=%u, opaque=%u, abi_digest=%s)\n",
		       brep.bound_funcs, brep.abi_structs_checked,
		       brep.opaque_modules_checked, brep.abi_digest_hex);
	}
	if (emit_c_shells) {
		char serr[512] = "";
		if (!wky_emit_c_entrypoint_shells(mir, emit_c_shells, serr, sizeof(serr))) {
			fprintf(stderr, "still: emit-c-shells FAILED: %s\n", serr);
			free(expanded);
			arena_free(&a);
			return 1;
		}
	}
	if (emit_lean_challenge) {
		char digest[65] = "", lerr[1024] = "";
		if (!wky_emit_lean_challenge(&a, mir, only_lean_shards, emit_lean_challenge,
		                             digest, lerr, sizeof(lerr))) {
			fprintf(stderr, "still: emit-lean-challenge FAILED: %s\n", lerr);
			free(expanded);
			arena_free(&a);
			return 1;
		}
		printf("lean-challenge: %s\n", digest);
	}
	if (emit_lean_model || verify_lean_model) {
		char mdigest[65] = "", merr[1024] = "";
		char tmp_model[128] = "";
		const char *mpath = emit_lean_model;
		if (!mpath) {
			snprintf(tmp_model, sizeof(tmp_model), "/tmp/wky-lm-%d.lean", (int)getpid());
			mpath = tmp_model;
		}
		if (!wky_emit_lean_model(&a, mir, mpath, mdigest, merr, sizeof(merr))) {
			fprintf(stderr, "still: emit-lean-model FAILED: %s\n", merr);
			if (tmp_model[0]) unlink(tmp_model);
			free(expanded);
			arena_free(&a);
			return 1;
		}
		if (emit_lean_model) printf("lean-model: %s\n", mdigest);
		if (verify_lean_model) {
			int hit = 0;
			if (!wky_verify_lean_model_cached(&a, mir, mpath, verify_lean_model,
			                                  lean_model_cache ? lean_model_cache : vc_cache_dir,
			                                  use_lean_cache && vc_cache_enable,
			                                  &hit, merr, sizeof(merr))) {
				fprintf(stderr, "still: verify-lean-model FAILED: %s\n", merr);
				if (tmp_model[0]) unlink(tmp_model);
				free(expanded);
				arena_free(&a);
				return 1;
			}
			printf("lean-model-verified: %s (%s)\n", mdigest, hit ? "cache-hit" : "checked");
		}
		if (tmp_model[0]) unlink(tmp_model);
	}
	if (interp_func) {
		unsigned __int128 iargs[16];
		uint32_t iargc = 0;
		if (interp_args && *interp_args) {
			char *dup = arena_strdup(&a, interp_args);
			char *tok = strtok(dup, ",");
			while (tok && iargc < 16) {
				while (*tok == ' ' || *tok == '\t') tok++;
				int neg = (*tok == '-');
				if (neg || *tok == '+') tok++;
				unsigned __int128 v = 0;
				if (tok[0] == '0' && (tok[1] == 'x' || tok[1] == 'X')) {
					for (const char *p = tok + 2; *p; ++p) {
						unsigned d = (*p >= '0' && *p <= '9') ? (unsigned)(*p - '0')
						           : (*p >= 'a' && *p <= 'f') ? (unsigned)(*p - 'a' + 10)
						           : (*p >= 'A' && *p <= 'F') ? (unsigned)(*p - 'A' + 10) : 16u;
						if (d == 16u) break;
						v = (v << 4) | d;
					}
				} else {
					for (const char *p = tok; *p >= '0' && *p <= '9'; ++p)
						v = v * 10u + (unsigned)(*p - '0');
				}
				iargs[iargc++] = neg ? ((unsigned __int128)0 - v) : v;
				tok = strtok(NULL, ",");
			}
		}
		unsigned __int128 rval = 0;
		char ierr[512] = "";
		WkyInterpStatus ist = mir_interp_call_u128(mir, interp_func, iargs, iargc, 1000000u,
		                                           &rval, ierr, sizeof(ierr));
		if (ist != WKY_INTERP_OK) {
			fprintf(stderr, "interp: TRAP %d%s%s\n", (int)ist,
			        ierr[0] ? ": " : "", ierr);
			free(expanded);
			arena_free(&a);
			return 10 + (int)ist;
		}
		char rbuf[48];
		if (rval == 0) {
			rbuf[0] = '0'; rbuf[1] = '\0';
		} else {
			char tmp[48]; int rn = 0;
			unsigned __int128 q = rval;
			while (q > 0 && rn < 47) { tmp[rn++] = (char)('0' + (unsigned)(q % 10u)); q /= 10u; }
			for (int ri = 0; ri < rn; ++ri) rbuf[ri] = tmp[rn - 1 - ri];
			rbuf[rn] = '\0';
		}
		printf("interp: %s\n", rbuf);
	}

	/* Standalone --emit-mir-ir / --emit-mir-obj without a full default build */
	if (!want_default_build) {
		if (emit_mir_ir || emit_mir_obj) {
			mir_elaborate_drops(mir);
			char err[512] = "";
			LLVMContextRef lctx = LLVMContextCreate();
			LLVMModuleRef lmod = wky_mir_to_llvm(mir, lctx, NULL, err, sizeof(err));
			if (!lmod) {
				fprintf(stderr, "still: mir_to_llvm failed: %s\n", err);
				LLVMContextDispose(lctx);
				free(expanded);
				arena_free(&a);
				return 1;
			}
			if (!wky_mir_optimize_and_emit(lmod, opt_level, emit_mir_ir, emit_mir_obj, err, sizeof(err))) {
				fprintf(stderr, "still: mir emit failed: %s\n", err);
				LLVMDisposeModule(lmod);
				LLVMContextDispose(lctx);
				free(expanded);
				arena_free(&a);
				return 1;
			}
			if ((asm_gate || strict_cert) && emit_mir_obj) {
				WkyAsmReport rep;
				char aerr[1024] = "";
				WkyAsmStatus ast = wky_asm_gate_check_file(&a, emit_mir_obj, mir,
				                                           max_stack_bytes, check_ct, &rep,
				                                           aerr, sizeof(aerr));
				if (ast != WKY_ASM_OK) {
					if (rep.err_func) {
						MirFunc *ef = mir_find_func(mir, rep.err_func);
						if (ef) ef->evidence.asm_gate = WKY_PROP_FAILED;
					}
					if (json_diagnostics) {
						emit_verify_diag_json("asm_gate", "E0009",
						                      rep.err_file ? rep.err_file : src_path,
						                      rep.err_line, rep.err_col,
						                      rep.err_func, aerr, NULL, rep.err_hint,
						                      NULL, 0, 0, NULL);
					} else {
						fprintf(stderr, "still: asm-gate FAILED (%d): %s\n", (int)ast, aerr);
					}
					if (verify_inventory) wky_verify_print_inventory(stdout, mir, json_diagnostics);
					LLVMDisposeModule(lmod);
					LLVMContextDispose(lctx);
					free(expanded);
					arena_free(&a);
					return 1;
				}
				for (MirFunc *mf = mir->funcs; mf; mf = mf->next) {
					if (mf->is_extern) { mf->evidence.asm_gate = WKY_PROP_NOT_APPLICABLE; continue; }
					int checked = (mf->assurance.is_boundary || mf->assurance.is_no_abort ||
					               mf->assurance.is_secret || check_ct);
					mf->evidence.asm_gate = checked ? WKY_PROP_VERIFIED : WKY_PROP_NOT_APPLICABLE;
				}
				asm_checked = 1;
			}
			LLVMDisposeModule(lmod);
			LLVMContextDispose(lctx);
		}
		if (release_mode || release_policy_ptr || emit_release_manifest) {
			WkyReleaseOpts ropts = {
				.still_version = STILL_VERSION,
				.source_file = src_path,
				.source_sha256 = source_hash_hex,
				.artifact_path = emit_mir_obj,
				.target_triple = NULL,
				.manifest_out_path = emit_release_manifest,
				.opt_level = opt_level,
				.release_mode = release_mode,
				.has_package = has_active_pkg,
				.package = has_active_pkg ? &active_pkg : NULL,
				.spec_mir_sha256 = spec_mir_hash,
				.policy = release_policy_ptr,
				.cache_stats = &last_cstats,
				.cache_enabled = (vc_cache_enable && !strict_cert && !release_mode),
				.concurrency_checked = conc_checked,
				.asm_gate_checked = asm_checked,
			};
			char rm_sha[65] = "", rm_err[1024] = "";
			WkyReleaseStatus rst = wky_release_enforce_and_emit(&a, mir, &ropts, rm_sha, rm_err, sizeof(rm_err));
			if (rst != WKY_REL_OK) {
				if (emit_mir_obj && release_mode) unlink(emit_mir_obj);
				fprintf(stderr, "still: release policy FAILED (%d): %s\n", (int)rst, rm_err);
				free(expanded);
				arena_free(&a);
				return 1;
			}
			if (emit_release_manifest && rm_sha[0])
				printf("release-manifest: %s (sha256=%s)\n", emit_release_manifest, rm_sha);
		}
		if (verify_inventory || verify_all) {
			wky_verify_print_inventory(stdout, mir, json_diagnostics);
		}
		free(expanded);
		arena_free(&a);
		return 0;
	}

	/* Default compilation path via wky_mir -> mir_elaborate_drops -> wky_mir_emit_all.
	 * Map legacy --build-mir / --emit-mir-ir / --emit-mir-obj aliases cleanly. */
	if (build_mir) {
		if (emit_mir_ir && !emit_ir) { emit_ir = emit_mir_ir; isolate_artifacts = 1; }
		if (emit_mir_obj && !emit_obj) { emit_obj = emit_mir_obj; isolate_artifacts = 1; }
		if (!emit_obj && !emit_bc && !emit_ir && !emit_deps && !emit_interface) {
			isolate_artifacts = 1;
		}
	}

	const char *final_object = emit_obj ? emit_obj : (!link_exe && out_name ? out_name : (isolate_artifacts ? NULL : "output.o"));
	const char *bc_out = emit_bc ? emit_bc : (isolate_artifacts ? NULL : "output.bc");
	const char *ir_out = emit_ir ? emit_ir : (isolate_artifacts ? NULL : "output.ll");
	if (!check_only && (c_header || out_name || isolate_artifacts)) {
		const char *outputs[] = {bc_out, ir_out, final_object, link_exe ? out_name : NULL,
		                         c_header, emit_deps, emit_interface};
		for (size_t i = 0; i < sizeof(outputs)/sizeof(*outputs); ++i) {
			if (!outputs[i]) continue;
			for (size_t j = 0; j < i; ++j) {
				if (outputs[j] && same_file(outputs[i],outputs[j])) {
					fprintf(stderr,"still: output paths conflict at '%s'\n",outputs[i]);
					free(expanded);
					arena_free(&a);
					return 2;
				}
			}
			if (same_file(outputs[i],src_path)) {
				fprintf(stderr,"still: output path conflicts with source '%s'\n",outputs[i]);
				free(expanded);
				arena_free(&a);
				return 2;
			}
			const char *last_module = NULL;
			for (ASTNode *node = root->next; node; node = node->next) {
				if (!node->module_name || node->module_name == last_module) continue;
				last_module = node->module_name;
				if (strcmp(last_module,src_path) && same_file(outputs[i],last_module)) {
					fprintf(stderr,"still: output path conflicts with source '%s'\n",outputs[i]);
					free(expanded);
					arena_free(&a);
					return 2;
				}
			}
			for (int j = 0; j < link_input_count; ++j) {
				if (same_file(outputs[i],link_inputs[j])) {
					fprintf(stderr,"still: output path conflicts with link input '%s'\n",outputs[i]);
					free(expanded);
					arena_free(&a);
					return 2;
				}
			}
			for (size_t j = 0; j < native_bitcode_count; ++j) {
				if (same_file(outputs[i],native_bitcode[j])) {
					fprintf(stderr,"still: output path conflicts with bitcode input '%s'\n",outputs[i]);
					free(expanded);
					arena_free(&a);
					return 2;
				}
			}
		}
	}

	char temp_dir_buf[PATH_MAX] = "";
	const char *temp_obj_path = NULL;
	/* A link must read the object from this invocation even when several
	 * builds publish the legacy output.o in the same working directory. */
	const char *obj_for_compiler = link_exe && !emit_obj ? NULL : final_object;
	if (!check_only && !obj_for_compiler && link_exe) {
		const char *tmp_base = final_object ? "." : getenv("TMPDIR");
		if (!tmp_base || !*tmp_base) tmp_base = "/tmp";
		int created = 0;
		for (unsigned attempt = 0; attempt < 64; ++attempt) {
			snprintf(temp_dir_buf, sizeof(temp_dir_buf), "%s/still-art-%ld-%u",
			         tmp_base, (long)getpid(), attempt);
			if (mkdir(temp_dir_buf, 0700) == 0) { created = 1; break; }
			if (errno != EEXIST) break;
		}
		if (!created) {
			fprintf(stderr, "still: cannot create temporary directory: %s\n", strerror(errno));
			free(expanded);
			arena_free(&a);
			return 2;
		}
		size_t tlen = strlen(temp_dir_buf) + sizeof("/module.o");
		char *tobj = arena_alloc(&a, tlen);
		snprintf(tobj, tlen, "%s/module.o", temp_dir_buf);
		temp_obj_path = tobj;
		obj_for_compiler = tobj;
	}

	mir_elaborate_drops(mir);
	if (opt_level >= 2 && !mir->draft_mode && !check_only)
		mir_range_opt(mir);
	int internalize_exe = (link_exe && !final_object && !ir_out && !bc_out &&
	                       !c_header && !emit_interface && !mir->test_mode &&
	                       mir_find_func(mir, "main") != NULL) ? 1 : 0;
	WkyEmitOpts eopts = {
		.opt_level = opt_level,
		.enable_lto = enable_lto,
		.internalize_exe = internalize_exe,
		.emit_hash = emit_hash,
		.runtime_external = runtime_external,
		.check_only = check_only,
		.target_triple = NULL,
		.target_cpu = target_cpu,
		.pgo_gen = pgo_gen,
		.pgo_use = pgo_use,
		.ir_path = check_only ? NULL : ir_out,
		.bc_path = check_only ? NULL : bc_out,
		.obj_path = check_only ? NULL : obj_for_compiler,
		.published_obj_path = temp_obj_path ? final_object : NULL,
		.c_header_path = check_only ? NULL : c_header,
		.interface_path = check_only ? NULL : emit_interface,
		.opt_report_path = check_only ? NULL : optimization_report,
		.executable_path = link_exe ? out_name : NULL,
		.deps_path = emit_deps,
		.source_file = src_path,
		.source_hash_hex = source_hash_hex,
		.import_deps = import_deps,
		.import_dep_count = import_dep_count,
		.native_bitcode = native_bitcode,
		.native_bitcode_count = native_bitcode_count,
	};
	char target_triple[256] = "";
	char emit_err[1024] = "";
	if (!wky_mir_emit_all(mir, &eopts, target_triple, sizeof(target_triple),
	                      emit_err, sizeof(emit_err))) {
		if (json_diagnostics) {
			emit_verify_diag_json("codegen", "E0007", src_path, 0, 1, NULL, emit_err,
			                      NULL, NULL, NULL, 0, 0, NULL);
		} else {
			fprintf(stderr, "still: %s\n", emit_err);
		}
		if (temp_obj_path) { unlink(temp_obj_path); rmdir(temp_dir_buf); }
		free(expanded);
		arena_free(&a);
		return 1;
	}
	if (check_only) {
		if (release_mode || release_policy_ptr || emit_release_manifest) {
			WkyReleaseOpts ropts = {
				.still_version = STILL_VERSION,
				.source_file = src_path,
				.source_sha256 = source_hash_hex,
				.artifact_path = NULL,
				.target_triple = target_triple,
				.manifest_out_path = emit_release_manifest,
				.opt_level = opt_level,
				.release_mode = release_mode,
				.has_package = has_active_pkg,
				.package = has_active_pkg ? &active_pkg : NULL,
				.spec_mir_sha256 = spec_mir_hash,
				.policy = release_policy_ptr,
				.cache_stats = &last_cstats,
				.cache_enabled = (vc_cache_enable && !strict_cert && !release_mode),
				.concurrency_checked = conc_checked,
				.asm_gate_checked = asm_checked,
			};
			char rm_sha[65] = "", rm_err[1024] = "";
			WkyReleaseStatus rst = wky_release_enforce_and_emit(&a, mir, &ropts, rm_sha, rm_err, sizeof(rm_err));
			if (rst != WKY_REL_OK) {
				fprintf(stderr, "still: release policy FAILED (%d): %s\n", (int)rst, rm_err);
				free(expanded);
				arena_free(&a);
				return 1;
			}
			if (emit_release_manifest && rm_sha[0])
				printf("release-manifest: %s (sha256=%s)\n", emit_release_manifest, rm_sha);
		}
		if (verify_inventory || verify_all) {
			wky_verify_print_inventory(stdout, mir, json_diagnostics);
		}
		free(expanded);
		arena_free(&a);
		return 0;
	}

	int run_asm_gate = (asm_gate || strict_cert || check_ct ||
	                    (!draft_mode && mir_module_has_secret(mir))) &&
	                   obj_for_compiler != NULL;
	if (run_asm_gate) {
		WkyAsmReport rep;
		char aerr[1024] = "";
		WkyAsmStatus ast = wky_asm_gate_check_file(&a, obj_for_compiler, mir,
		                                           max_stack_bytes, check_ct, &rep,
		                                           aerr, sizeof(aerr));
		if (ast != WKY_ASM_OK) {
			if (rep.err_func) {
				MirFunc *ef = mir_find_func(mir, rep.err_func);
				if (ef) ef->evidence.asm_gate = WKY_PROP_FAILED;
			}
			if (json_diagnostics) {
				emit_verify_diag_json("asm_gate", "E0009",
				                      rep.err_file ? rep.err_file : src_path,
				                      rep.err_line, rep.err_col,
				                      rep.err_func, aerr, NULL, rep.err_hint,
				                      NULL, 0, 0, NULL);
			} else {
				fprintf(stderr, "still: asm-gate FAILED (%d): %s\n", (int)ast, aerr);
			}
			if (verify_inventory) wky_verify_print_inventory(stdout, mir, json_diagnostics);
			if (temp_obj_path) { unlink(temp_obj_path); rmdir(temp_dir_buf); }
			free(expanded);
			arena_free(&a);
			return 1;
		}
		for (MirFunc *mf = mir->funcs; mf; mf = mf->next) {
			if (mf->is_extern) { mf->evidence.asm_gate = WKY_PROP_NOT_APPLICABLE; continue; }
			int checked = (mf->assurance.is_boundary || mf->assurance.is_no_abort ||
			               mf->assurance.is_secret || check_ct);
			mf->evidence.asm_gate = checked ? WKY_PROP_VERIFIED : WKY_PROP_NOT_APPLICABLE;
		}
		asm_checked = 1;
	}

	if (emit_deps) {
		const char *dep_target = link_exe ? out_name : (obj_for_compiler ? obj_for_compiler : (emit_bc ? emit_bc : emit_ir));
		if (emit_depfile(emit_deps, dep_target, import_deps, import_dep_count) != 0) {
			if (temp_obj_path) { unlink(temp_obj_path); rmdir(temp_dir_buf); }
			free(expanded);
			arena_free(&a);
			return 2;
		}
	}

	if (!link_exe) {
		const char *art_out = obj_for_compiler ? obj_for_compiler : (emit_bc ? emit_bc : emit_ir);
		if (release_mode || release_policy_ptr || emit_release_manifest) {
			WkyReleaseOpts ropts = {
				.still_version = STILL_VERSION,
				.source_file = src_path,
				.source_sha256 = source_hash_hex,
				.artifact_path = art_out,
				.target_triple = target_triple,
				.manifest_out_path = emit_release_manifest,
				.opt_level = opt_level,
				.release_mode = release_mode,
				.has_package = has_active_pkg,
				.package = has_active_pkg ? &active_pkg : NULL,
				.spec_mir_sha256 = spec_mir_hash,
				.policy = release_policy_ptr,
				.cache_stats = &last_cstats,
				.cache_enabled = (vc_cache_enable && !strict_cert && !release_mode),
				.concurrency_checked = conc_checked,
				.asm_gate_checked = asm_checked,
			};
			char rm_sha[65] = "", rm_err[1024] = "";
			WkyReleaseStatus rst = wky_release_enforce_and_emit(&a, mir, &ropts, rm_sha, rm_err, sizeof(rm_err));
			if (rst != WKY_REL_OK) {
				if (art_out && release_mode) unlink(art_out);
				fprintf(stderr, "still: release policy FAILED (%d): %s\n", (int)rst, rm_err);
				free(expanded);
				arena_free(&a);
				return 1;
			}
			if (emit_release_manifest && rm_sha[0])
				printf("release-manifest: %s (sha256=%s)\n", emit_release_manifest, rm_sha);
		}
		if (obj_for_compiler) printf("[Whisky] Wrote '%s'\n",obj_for_compiler);
		else if (emit_bc) printf("[Whisky] Wrote '%s'\n",emit_bc);
		else if (emit_ir) printf("[Whisky] Wrote '%s'\n",emit_ir);
		else printf("[Whisky] Wrote output.bc\n");
		if (verify_inventory || verify_all) {
			wky_verify_print_inventory(stdout, mir, json_diagnostics);
		}
		free(expanded);
		arena_free(&a);
		return 0;
	}

	const char *link_obj = obj_for_compiler ? obj_for_compiler : "output.o";
	char *eff_flags[argc + 17];
	int eff_flag_count = link_flag_count;
	for (int fi = 0; fi < link_flag_count; ++fi) eff_flags[fi] = link_flags[fi];
	char torch_L[512], torch_rpath[512];
	if (mir->uses_torch && !archive) {
#if defined(WKY_TORCH_AVAILABLE) && WKY_TORCH_AVAILABLE
		snprintf(torch_L, sizeof(torch_L), "-L%s", WKY_TORCH_BUILD_DIR);
		snprintf(torch_rpath, sizeof(torch_rpath), "-Wl,-rpath,%s", WKY_TORCH_BUILD_DIR);
		eff_flags[eff_flag_count++] = torch_L;
		eff_flags[eff_flag_count++] = "-lwky_torch";
		eff_flags[eff_flag_count++] = torch_rpath;
#else
		fprintf(stderr, "still: program uses PyTorch, but still was built without LibTorch support\n");
		if (temp_obj_path) { unlink(temp_obj_path); rmdir(temp_dir_buf); }
		free(expanded);
		arena_free(&a);
		return 1;
#endif
	}
#ifdef WKY_COLLECTIONS_LIB_FROM_BIN
	char collections_L[PATH_MAX + 2];
	int uses_kama = mir_find_func(mir, "wky_std_hash_index_new") ||
	                mir_find_func(mir, "wky_kama_u64_map_create") ||
	                mir_find_func(mir, "wky_kama_u64_set_create");
	int uses_abseil = mir_find_func(mir, "wky_std_ordered_index_new") ||
	                  mir_find_func(mir, "wky_absl_btree_map_create") ||
	                  mir_find_func(mir, "wky_absl_btree_set_create") ||
	                  mir_find_func(mir, "wky_absl_small_vec_create");
	if (!archive && (uses_kama || uses_abseil ||
	                 mir_find_func(mir, "wky_std_float_key") ||
	                 mir_find_func(mir, "wky_col_ctx_create"))) {
		if (runtime_link_dir("libwky_col_alloc.a", collections_L)) eff_flags[eff_flag_count++] = collections_L;
		if (uses_kama) eff_flags[eff_flag_count++] = "-lwky_kama";
		if (uses_abseil) {
			eff_flags[eff_flag_count++] = "-lwky_absl";
			link_cxx = 1;
		}
		eff_flags[eff_flag_count++] = "-lwky_col_alloc";
	}
#endif
#if defined(WKY_COLLECTIONS_LIB_FROM_BIN) || defined(WKY_NATIVE_BUILD_DIR)
	const struct {
		const char *archive, *linker_flag;
		const char *symbols[5];
	} native_modules[] = {
		{"libwky_concurrency.a", "-lwky_concurrency",
		 {"wky_chan_select_recv", "wky_mutex_new", "wky_mutex_destroy", "wky_task_scope_create"}},
		{"libwky_fs_posix.a", "-lwky_fs_posix", {"wky_fs_open_dir"}},
		{"libwky_net_posix.a", "-lwky_net_posix", {"wky_net_close"}},
		{"libwky_sys_posix.a", "-lwky_sys_posix",
		 {"wky_sys_pid", "wky_sys_monotonic_ns", "wky_sys_entropy", "wky_proc_spawn"}}
	};
	enum { native_count = sizeof(native_modules) / sizeof(native_modules[0]) };
#ifdef WKY_COLLECTIONS_LIB_FROM_BIN
	char native_dirs[native_count][PATH_MAX + 2];
#else
	int added_native_dir = 0;
#endif
	int mir_uses_conc_rt = 0;
	for (const MirFunc *mf = mir->funcs; mf && !mir_uses_conc_rt; mf = mf->next) {
		for (uint32_t bi = 0; bi < mf->block_count && !mir_uses_conc_rt; ++bi) {
			for (uint32_t ii = 0; ii < mf->blocks[bi].inst_count; ++ii) {
				MirOpcode mop = mf->blocks[bi].insts[ii].op;
				if (mop == MIR_OP_ATOMIC_WAIT || mop == MIR_OP_ATOMIC_NOTIFY ||
				    mop == MIR_OP_LOCK_ACQUIRE || mop == MIR_OP_LOCK_RELEASE ||
				    mop == MIR_OP_SEND || mop == MIR_OP_CHAN_RECV ||
				    mop == MIR_OP_TASK_SCOPE_BEGIN || mop == MIR_OP_TASK_SPAWN ||
				    mop == MIR_OP_TASK_SCOPE_JOIN || mop == MIR_OP_CANCEL_CHECK ||
				    mop == MIR_OP_REQUEST_CANCEL || mop == MIR_OP_FREEZE) {
					mir_uses_conc_rt = 1;
					break;
				}
			}
		}
	}
	for (size_t i = 0; !archive && i < native_count; ++i) {
		const char *const *symbol = native_modules[i].symbols;
		while (*symbol && !mir_find_func(mir, *symbol)) ++symbol;
		if (!*symbol && !(i == 0 && mir_uses_conc_rt)) continue;
#ifdef WKY_COLLECTIONS_LIB_FROM_BIN
		if (runtime_link_dir(native_modules[i].archive, native_dirs[i]))
			eff_flags[eff_flag_count++] = native_dirs[i];
#else
		if (!added_native_dir) {
			eff_flags[eff_flag_count++] = "-L" WKY_NATIVE_BUILD_DIR;
			added_native_dir = 1;
		}
#endif
		eff_flags[eff_flag_count++] = (char *)native_modules[i].linker_flag;
	}
#endif
	int rc = archive ? archive_object(link_obj,out_name) :
        link_object(link_obj,out_name,enable_lto,pgo_gen!=NULL,target_triple,
                    link_inputs,link_input_count,eff_flags,eff_flag_count,link_cxx,shared);
	if (temp_obj_path) {
		if (!rc && final_object && rename(temp_obj_path, final_object) != 0) {
			fprintf(stderr, "still: cannot publish object '%s': %s\n", final_object, strerror(errno));
			rc = 2;
		}
		unlink(temp_obj_path);
		rmdir(temp_dir_buf);
	}
	if (rc != 0) {
		fprintf(stderr, "still: linking failed\n");
		free(expanded);
		arena_free(&a);
		return 2;
	}
	if (release_mode || release_policy_ptr || emit_release_manifest) {
		WkyReleaseOpts ropts = {
			.still_version = STILL_VERSION,
			.source_file = src_path,
			.source_sha256 = source_hash_hex,
			.artifact_path = out_name,
			.target_triple = target_triple,
			.manifest_out_path = emit_release_manifest,
			.opt_level = opt_level,
			.release_mode = release_mode,
			.has_package = has_active_pkg,
			.package = has_active_pkg ? &active_pkg : NULL,
			.spec_mir_sha256 = spec_mir_hash,
			.policy = release_policy_ptr,
			.cache_stats = &last_cstats,
			.cache_enabled = (vc_cache_enable && !strict_cert && !release_mode),
			.concurrency_checked = conc_checked,
			.asm_gate_checked = asm_checked,
		};
		char rm_sha[65] = "", rm_err[1024] = "";
		WkyReleaseStatus rst = wky_release_enforce_and_emit(&a, mir, &ropts, rm_sha, rm_err, sizeof(rm_err));
		if (rst != WKY_REL_OK) {
			if (out_name && release_mode) unlink(out_name);
			fprintf(stderr, "still: release policy FAILED (%d): %s\n", (int)rst, rm_err);
			free(expanded);
			arena_free(&a);
			return 1;
		}
		if (emit_release_manifest && rm_sha[0])
			printf("release-manifest: %s (sha256=%s)\n", emit_release_manifest, rm_sha);
	}
	printf("[Whisky] Built '%s'\n", out_name);
	if (verify_inventory || verify_all) {
		wky_verify_print_inventory(stdout, mir, json_diagnostics);
	}
	free(expanded);
	arena_free(&a);
	return 0;
}
