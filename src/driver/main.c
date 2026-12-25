#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#include "still/arena.h"
#include "still/diagnostics.h"
#include "still/alethe_carcara.h"
#include "still/asm_gate.h"
#include "still/concurrency_check.h"
#include "still/contract_check.h"
#include "still/delta_check.h"
#include "still/genesis_check.h"
#include "still/lean_export.h"
#include "still/mesi_meter.h"
#include "still/driver.h"
#include "still/lexer.h"
#include "still/mir.h"
#include "still/mir_build.h"
#include "still/mir_interp.h"
#include "still/mir_to_llvm.h"
#include "still/package.h"
#include "still/parser.h"
#include "still/qed_leaf.h"
#include "still/spec_binder.h"
#include "still/vir.h"
#include "support/sha256.h"
#include <timbr.h>
#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <spawn.h>
#include <sys/wait.h>
#include <sys/stat.h>
#include <unistd.h>
#include <errno.h>
#include <limits.h>
extern char **environ;

static int link_object(const char *obj_path,const char *output,int lto,int profile,const char *target,
                       char **link_inputs,int link_input_count,char **link_flags,
                       int link_flag_count,int link_cxx,int shared) {
	char **args=calloc((size_t)link_input_count+link_flag_count+14,sizeof(*args));
    if (!args) { fputs("still: out of memory while linking\n",stderr); return 2; } int count=0;
	args[count++]=link_cxx ? "clang++" : "clang"; args[count++]="-pthread";
#ifdef __APPLE__
	args[count++]="-target"; args[count++]=(char *)target;
#endif
	if (lto) args[count++]="-flto";
	if (profile) args[count++]="-fprofile-instr-generate";
	if (shared) {
#ifdef __APPLE__
		args[count++]="-dynamiclib";
#else
		args[count++]="-shared";
#endif
	}
	args[count++]=(char *)obj_path;
    for (int i=0; i<link_input_count; ++i) {
        if (link_inputs[i][0]=='-') {
            fputs("still: prefix a link object name beginning with '-' with './'\n",stderr);
            free(args);
            return 2;
        }
        args[count++]=link_inputs[i];
    }
    for (int i=0; i<link_flag_count; ++i) args[count++]=link_flags[i];
#ifndef __APPLE__
	// LLVM intrinsics and C math declarations can lower to libm calls,
	// particularly at O0. Keep the library after the object for ELF linkers.
	args[count++]="-lm";
#endif
	args[count++]="-o"; args[count++]=(char *)output; args[count]=NULL;
	pid_t child;
	int result=posix_spawnp(&child,args[0],NULL,NULL,args,environ);
	if (result==ENOENT) { args[0]=link_cxx ? "c++" : "cc"; result=posix_spawnp(&child,args[0],NULL,NULL,args,environ); }
	free(args);
	if (result) { fprintf(stderr,"still: cannot start linker: %s\n",strerror(result)); return 2; }
	int status;
	while (waitpid(child,&status,0)<0) if (errno!=EINTR) return 2;
	return WIFEXITED(status) && WEXITSTATUS(status)==0 ? 0 : 2;
}

static int archive_object(const char *obj_path,const char *output) {
    size_t size = strlen(output) + sizeof(".XXXXXX");
    char *temporary = malloc(size);
    if (!temporary) return 2;
    snprintf(temporary,size,"%s.XXXXXX",output);
    int fd = mkstemp(temporary);
    if (fd < 0) {
        fprintf(stderr,"still: cannot prepare archive '%s': %s\n",output,strerror(errno));
        free(temporary);
        return 2;
    }
    // Both BSD and GNU ar accept the standard empty archive signature.
    static const char magic[] = "!<arch>\n";
    int error = write(fd,magic,sizeof(magic)-1) != sizeof(magic)-1;
    error |= close(fd) != 0;
    char *args[] = {"ar","rcs",temporary,(char *)obj_path,NULL};
    pid_t pid;
    if (!error) error = posix_spawnp(&pid,args[0],NULL,NULL,args,environ);
    if (!error) {
        int status;
        pid_t waited;
        do { waited=waitpid(pid,&status,0); } while (waited<0 && errno==EINTR);
        error = waited<0 || !WIFEXITED(status) || WEXITSTATUS(status);
    }
    if (!error) error = rename(temporary,output) != 0;
    if (error) {
        fprintf(stderr,"still: could not write archive '%s'\n",output);
        unlink(temporary);
    }
    free(temporary);
    return error ? 2 : 0;
}

static int canonical_path(const char *path, char result[PATH_MAX]) {
    if (realpath(path,result)) return 1;
    char directory[PATH_MAX], resolved[PATH_MAX];
    const char *slash = strrchr(path,'/');
    const char *base = slash ? slash + 1 : path;
    const char *parent = ".";
    if (slash == path) parent = "/";
    else if (slash) {
        size_t length = (size_t)(slash-path);
        if (length >= sizeof(directory)) return 0;
        memcpy(directory,path,length);
        directory[length] = '\0';
        parent = directory;
    }
    if (!realpath(parent,resolved)) return 0;
    int length = snprintf(result,PATH_MAX,"%s%s%s",resolved,strcmp(resolved,"/") ? "/" : "",base);
    return length >= 0 && length < PATH_MAX;
}

static char *resolve_manifest_rel(Arena *arena, const char *manifest_path, const char *rel) {
	if (rel[0] == '/') return arena_strdup(arena, rel);
	const char *slash = strrchr(manifest_path, '/');
	if (!slash) return arena_strdup(arena, rel);
	size_t dlen = (slash == manifest_path) ? 1 : (size_t)(slash - manifest_path);
	size_t rlen = strlen(rel);
	char *out = arena_alloc(arena, dlen + rlen + 2);
	memcpy(out, manifest_path, dlen);
	out[dlen] = '/';
	memcpy(out + dlen + 1, rel, rlen + 1);
	return out;
}

static int verify_spec_package_for_impl(Arena *a, const char *impl_manifest,
                                        const WkyPackage *impl_pkg,
                                        char spec_hash_out[65]) {
	char *spec_manifest = resolve_manifest_rel(a, impl_manifest, impl_pkg->spec_path);
	WkyPackage spec_pkg;
	char err[256] = "";
	if (!wky_package_load(a, spec_manifest, &spec_pkg, err, sizeof(err))) {
		fprintf(stderr, "still: invalid spec manifest '%s': %s\n", spec_manifest, err);
		return 0;
	}
	if (spec_pkg.kind != WKY_PKG_SPEC) {
		fprintf(stderr, "still: package.spec '%s' must have kind = \"spec\"\n", spec_manifest);
		return 0;
	}
	char *spec_entry = resolve_manifest_rel(a, spec_manifest, spec_pkg.entry);
	char *spec_src = expand_imports(spec_entry, a);
	Lexer slex;
	lexer_init(&slex, spec_src, a, arena_strdup(a, spec_entry));
	Parser sp;
	parser_init(&sp, &slex, a);
	ASTNode *sroot = parse_program(&sp);
	if (sp.had_error || slex.had_error) {
		free(spec_src);
		return 0;
	}
	still_diag_set_source(spec_src, (int)strlen(spec_src));
	MirDiagList sdiags;
	mir_diag_init(&sdiags, a);
	MirModule *smir = mir_build_from_ast(a, spec_entry, sroot, &sdiags);
	smir->package_name = spec_pkg.name;
	smir->is_spec_package = 1;
	int ok = mir_verify_module(smir, &sdiags);
	if (!ok) {
		for (MirDiagnostic *d = sdiags.head; d; d = d->next)
			fprintf(stderr, "SPEC MIR error [%d] in %s (line %u): %s\n",
			        (int)d->code, d->func_name, d->line, d->message);
		free(spec_src);
		return 0;
	}
	mir_hash_module(smir, spec_hash_out);
	free(spec_src);
	return 1;
}

static const char *mir_diag_code_str(MirDiagCode code, const char *message) {
	switch (code) {
	case MIR_ERR_OWNERSHIP:
	case MIR_ERR_EXCLUSIVITY:
	case MIR_ERR_ORIGIN_ESCAPE:
	case MIR_ERR_ORIGIN_LOCK:
	case MIR_ERR_ORIGIN_BOUNDARY:
	case MIR_ERR_DISJOINTNESS:
	case MIR_ERR_REENTRANCY:
	case MIR_ERR_SEND_ORIGIN:
		return "E0010";
	case MIR_ERR_HYGIENE:
	case MIR_ERR_CONCURRENCY:
		return "E0009";
	case MIR_ERR_STRUCTURAL:
		if (message) {
			if (strstr(message, "undefined") || strstr(message, "cannot find") || strstr(message, "unknown "))
				return "E0002";
			if (strstr(message, "reserved"))
				return "E0003";
			if (strstr(message, "duplicate") || strstr(message, "already declared"))
				return "E0006";
		}
		return "E0003";
	default:
		return "E0007";
	}
}

static char *read_source_line_text(const char *file_path, uint32_t line) {
	if (!file_path || line == 0) return NULL;
	FILE *f = fopen(file_path, "rb");
	if (!f) return NULL;
	char buf[1024];
	uint32_t cur = 0;
	while (fgets(buf, sizeof(buf), f)) {
		cur++;
		if (cur == line) {
			size_t len = strlen(buf);
			while (len > 0 && (buf[len - 1] == '\n' || buf[len - 1] == '\r')) buf[--len] = '\0';
			fclose(f);
			char *out = malloc(len + 1);
			if (out) { memcpy(out, buf, len + 1); }
			return out;
		}
	}
	fclose(f);
	return NULL;
}

static void emit_verify_diag_json_ex(const char *category, const char *outcome_category,
                                     const char *code_str,
                                     const char *file, uint32_t line, uint32_t col,
                                     const char *func_name, const char *message,
                                     const char *counterexample, const char *hint,
                                     const char *sec_file, uint32_t sec_line, uint32_t sec_col,
                                     const char *sec_msg) {
	FILE *out = stderr;
	const char *mapped_file = file ? file : "<wky>";
	char *src_line = read_source_line_text(file, line);
	uint32_t c = col ? col : 1u;
	fputs("{\"type\":\"diagnostic\",\"level\":\"error\",\"category\":", out);
	still_diag_json_string(out, category ? category : "verify");
	if (outcome_category && *outcome_category) {
		fputs(",\"outcome_category\":", out);
		still_diag_json_string(out, outcome_category);
	}
	if (code_str && *code_str) {
		fputs(",\"code\":", out);
		still_diag_json_string(out, code_str);
	}
	fputs(",\"func\":", out);
	still_diag_json_string(out, func_name ? func_name : "");
	fputs(",\"message\":", out);
	still_diag_json_string(out, message ? message : "");
	fputs(",\"location\":{\"file\":", out);
	still_diag_json_string(out, mapped_file);
	fprintf(out, ",\"line\":%u,\"col\":%u,\"column\":%u,\"column_unit\":\"byte\",\"length\":1,\"source_line\":",
	        line, c, c);
	still_diag_json_string(out, src_line ? src_line : "");
	fputc('}', out);
	free(src_line);
	if (sec_line > 0) {
		const char *sfile = sec_file ? sec_file : mapped_file;
		fputs(",\"secondary\":{\"file\":", out);
		still_diag_json_string(out, sfile);
		fprintf(out, ",\"line\":%u,\"col\":%u,\"message\":", sec_line, sec_col ? sec_col : 1u);
		still_diag_json_string(out, sec_msg ? sec_msg : "");
		fputc('}', out);
	}
	if (counterexample && *counterexample) {
		fputs(",\"counterexample\":", out);
		still_diag_json_string(out, counterexample);
	}
	if (hint && *hint) {
		fputs(",\"hint\":", out);
		still_diag_json_string(out, hint);
	}
	fputs("}\n", out);
}

static void emit_verify_diag_json(const char *category, const char *code_str,
                                  const char *file, uint32_t line, uint32_t col,
                                  const char *func_name, const char *message,
                                  const char *counterexample, const char *hint,
                                  const char *sec_file, uint32_t sec_line, uint32_t sec_col,
                                  const char *sec_msg) {
	emit_verify_diag_json_ex(category, NULL, code_str, file, line, col, func_name,
	                         message, counterexample, hint, sec_file, sec_line, sec_col, sec_msg);
}

static int mir_module_has_contract_annotations(const MirModule *m) {
	if (!m) return 0;
	if (mir_module_has_inv(m)) return 1;
	for (MirFunc *f = m->funcs; f; f = f->next) {
		if (f->is_extern || !f->blocks) continue;
		if (f->assurance.is_no_abort || f->assurance.is_boundary ||
		    f->assurance.is_total || f->decreases_expr ||
		    f->requires_expr || f->ensures_expr ||
		    f->ensures_ok_expr || f->ensures_err_expr || f->inv_expr ||
		    f->assurance.has_space_bounds || f->assurance.is_strong_fault_rollback)
			return 1;
	}
	return 0;
}

static int mir_module_has_secret(const MirModule *m) {
	if (!m) return 0;
	for (MirFunc *f = m->funcs; f; f = f->next) {
		if (!f->is_extern && f->blocks && f->assurance.is_secret) return 1;
	}
	return 0;
}

static void print_source_line_snippet(FILE *out, const char *file_path,
                                      uint32_t line, uint32_t col) {
	if (!file_path || line == 0) return;
	FILE *f = fopen(file_path, "rb");
	if (!f) return;
	char buf[512];
	uint32_t cur = 0;
	while (fgets(buf, sizeof(buf), f)) {
		cur++;
		if (cur == line) {
			size_t len = strlen(buf);
			while (len > 0 && (buf[len - 1] == '\n' || buf[len - 1] == '\r')) buf[--len] = '\0';
			if (len > 120) len = 120;
			fprintf(out, "  %4u | %.*s\n", line, (int)len, buf);
			if (col > 0 && col <= len + 1) {
				fprintf(out, "       | ");
				for (uint32_t i = 1; i < col; ++i)
					fputc(buf[i - 1] == '\t' ? '\t' : ' ', out);
				fputs("^\n", out);
			}
			break;
		}
	}
	fclose(f);
}

static void parse_loc_prefix(const char *msg, uint32_t *line_out, uint32_t *col_out) {
	*line_out = 0;
	*col_out = 0;
	if (!msg) return;
	const char *sep = strstr(msg, ": ");
	if (!sep) return;
	const char *c2 = sep;
	while (c2 > msg && c2[-1] != ':') c2--;
	if (c2 <= msg) return;
	const char *c1 = c2 - 1;
	while (c1 > msg && c1[-1] != ':') c1--;
	if (c1 <= msg) return;
	char *e1 = NULL, *e2 = NULL;
	unsigned long l = strtoul(c1, &e1, 10);
	unsigned long c = strtoul(c2, &e2, 10);
	if (e1 == c2 - 1 && e2 == sep && l > 0) {
		*line_out = (uint32_t)l;
		*col_out = (uint32_t)c;
	}
}

static MirModule *load_and_build_mir(Arena *a, const char *path, int strict_cert,
                                     const char *today_iso, MirDiagList *diags) {
	char *src = expand_imports(path, a);
	still_diag_set_source(src, (int)strlen(src));
	Lexer lex;
	lexer_init(&lex, src, a, arena_strdup(a, path));
	Parser p;
	parser_init(&p, &lex, a);
	ASTNode *root = parse_program(&p);
	if (p.had_error || lex.had_error) {
		free(src);
		return NULL;
	}
	MirModule *m = mir_build_from_ast(a, path, root, diags);
	m->strict_cert = strict_cert;
	m->today_iso = today_iso;
	free(src);
	return m;
}

static int same_file(const char *left, const char *right) {
    if (!strcmp(left,right)) return 1;
    struct stat a, b;
    if (!stat(left,&a) && !stat(right,&b) && a.st_dev==b.st_dev && a.st_ino==b.st_ino) return 1;
    char first[PATH_MAX], second[PATH_MAX];
    return canonical_path(left,first) && canonical_path(right,second) && !strcmp(first,second);
}

// Exit-code contract (uniform across the toolchain):
//   0  success
//   1  compilation failed -- any diagnostic from the parser or codegen
//   2  still itself failed -- usage error, unreadable file, link failure
static void usage(const char *prog) {
	printf("still - the Whisky compiler\n\n"
		   "Usage: %s [options] <source.wky>\n"
		   "\n"
		   "Options:\n"
		   "  -o <name>    output executable, object or library name\n"
		   "  -c           emit output.bc and output.o without linking\n"
           "  --link-object <path>  include a compiled native object\n"
           "  --link-bitcode <path>  optimize and link native LLVM bitcode\n"
           "  --link-c++   link using the C++ driver and standard library\n"
           "  -L <path>    add a native library search directory\n"
           "  -l <name>    link a native library by name\n"
           "  --shared -o <path>          build a shared library\n"
           "  --static-library -o <path>  archive the generated object\n"
           "  --emit-c-header <path>     write C/C++ prototypes for @c_abi exports\n"
           "  --emit-obj <path>          write native object to <path> (isolates artifacts)\n"
           "  --emit-bc <path>           write LLVM bitcode to <path> (isolates artifacts)\n"
           "  --emit-ir <path>           write LLVM IR to <path> (isolates artifacts)\n"
           "  --emit-deps <path>         write Make/Ninja depfile for transitive imports\n"
           "  --emit-interface <path>    write JSON module interface summary\n"
           "  --emit-mir                 print canonical wky_mir + SHA-256 hash to stdout\n"
           "  --check-mir                build and verify wky_mir ownership/origins/hygiene\n"
           "  --emit-mir-ir <path>       verify wky_mir and emit descriptor-free LLVM IR\n"
           "  --emit-mir-obj <path>      verify wky_mir and emit native object via mir_to_llvm\n"
           "  --build-mir                alias for default wky_mir build (no-op)\n"
           "  --manifest <wky.toml>      optional project manifest (recommended for *-spec/*-impl projects)\n"
           "  --strict-cert              enforce anti-gaming gate (ban unsafe/FFI/@draft/expired @experiment/@abort_on_oom)\n"
           "  --draft                    draft mode: keep all runtime traps and forbid trap elision / nsw / nuw\n"
           "  --verify-contracts         prove @requires/@ensures, @no_abort, and callee preconditions via Z3\n"
           "  --verify-all               verify every non-extern function as @no_abort + @total (unless @partial)\n"
           "  --verify-inventory         print verified / trusted_extern / unverified inventory\n"
           "  --explain-facts            print inferred facts and provenance during verification\n"
           "  --migrate-contracts        rewrite legacy ensures/post(x) clauses to explicit @contract_v2 on stdout\n"
           "  --vir-check                verify scalar M0 subset via custom SSA Vir + independent manifest + CPC/Ethos\n"
           "  --vir-math-int             use mathematical Int (QF_LIA) mode with --vir-check (unsigned/linear subset)\n"
           "  --no-vc-cache              disable per-function content-addressed VC cache (.wky-cache/shards/)\n"
           "  --vc-cache-dir=<path>      override per-function VC cache shard directory\n"
           "  --vc-cache-stats           print per-function VC cache hit/miss summary\n"
           "  --diag-json                emit structured JSON diagnostics (alias for --diagnostic-format=json)\n"
           "  --check-genesis            verify day-one spec strength (uniqueness, OkEq, stubs, domain projection)\n"
           "  --genesis-file <file.wgen> Genesis domain/error/refined-type projection sidecar\n"
           "  --asm-gate                 verify post-O3 machine code (traps, stack budget, @secret CT)\n"
           "  --forbid-entry-traps       reject release entry wrappers that can call __wky_precond_trap\n"
           "  --asm-gate-obj <path.o>    run post-O3 asm-gate standalone on an existing object file\n"
           "  --max-stack-bytes <N>      default post-O3 stack budget for asm-gate (default 65536)\n"
           "  --check-ct                 enforce constant-time instruction scan across all checked symbols\n"
           "  --check-dit                enforce ARM64 hardware DIT (`msr DIT, #1`) on checked symbols\n"
           "  --spec-bind <spec.wky>     bind locked *-spec module onto untrusted flat wky_mir\n"
           "  --emit-c-shells <out.c>    emit hardened extern \"C\" entrypoint wrapper shells\n"
           "  --emit-lean-challenge <f>  emit digest-locked Lean 4 Challenge.lean from spec boundaries\n"
           "  --only-lean-shards         restrict Challenge.lean export to @proof_shard(lean) functions\n"
           "  --interp-func <name>       evaluate a function in the deterministic wky_mir interpreter\n"
           "  --interp-args <csv>        comma-separated integer arguments for --interp-func\n"
           "  --check-alethe <proof>     strict zero-TRUST Alethe proof check (+ Carcara if installed)\n"
           "  --alethe-problem <smt2>    SMT-LIB2 problem file passed to Carcara\n"
           "  --require-carcara          fail closed if carcara binary is not on PATH\n"
           "  --check-cpc <proof.cpc>    verify CPC proof via Ethos 0.3.0 (rejects incomplete/trust)\n"
           "  --cpc-problem <smt2>       SMT-LIB2 reference problem passed to Ethos\n"
           "  --cpc-sig <Cpc.eo>         explicit CPC Eunoia signature file for Ethos\n"
           "  --require-ethos            fail closed if ethos binary or Cpc.eo is unavailable\n"
           "  --qed-leaf                 run QED_LEAF dual-ledger & multi-runtime release gate\n"
           "  --qed-challenge <file>     locked Challenge.lean file for --qed-leaf\n"
           "  --qed-candidate <file>     candidate Lean proof file for --qed-leaf\n"
           "  --qed-challenge-module <m> Lean .olean module name for con-leche/con-ron --compare\n"
           "  --qed-candidate-module <m> Lean .olean module name for post-elaboration env audit\n"
           "  --qed-search-path <dirs>   colon-separated LEAN_PATH for .olean audit & checkers\n"
           "  --qed-env-audit <script>   path to wky_lean_env_audit.lean\n"
           "  --qed-pins <file>          SHA-256 pin manifest for workspace integrity\n"
           "  --qed-cpc-sig <Cpc.eo>     explicit Cpc.eo signature pinned by QED_LEAF\n"
           "  --qed-axioms <file>        print-axioms allowlist report file\n"
           "  --qed-tier <L0|L1|L2>      verification tier for --qed-leaf (default L1)\n"
           "  --require-external-checkers fail closed if external checkers (con-leche/con-ron/con-agua/lake) are missing\n"
           "  --check-concurrency        run Phase 4 deadlock, linearizable, lock-free & sharded SMT verification\n"
           "  --sanitize-thread          attach LLVM sanitize_thread attribute to MIR-emitted functions for TSan\n"
           "  --meter-mesi <func>        run deterministic 4-core MESI cache-coherence & contention gate\n"
           "  --mesi-cores <N>           core count for --meter-mesi (default 4)\n"
           "  --mesi-ops <N>             operations per core for --meter-mesi (default 256)\n"
           "  --mesi-seed <N>            PRNG seed for --meter-mesi (0%%-jitter for fixed seed)\n"
           "  --mesi-min-scaling <F>     minimum scaling efficiency required by --meter-mesi\n"
           "  --mesi-max-skew <F>        maximum shard skew ratio permitted by --meter-mesi\n"
           "  --mesi-no-false-sharing    reject any cross-core false-sharing events in --meter-mesi\n"
           "  --anchor-base <file.wky>   verify exact contract delta against merge-base anchor (uses Z3)\n"
           "  --anchor-release <file.wky> verify exact contract delta against release-epoch anchor (uses Z3)\n"
           "  --delta-file <file.wdelta> ephemeral Primitive Delta DSL spec for breaking contract changes\n"
           "  --today <YYYY-MM-DD>       override date used to check @experiment(expires = ...)\n"
           "  --validate-package <toml>  validate a wky.toml manifest and print its SHA-256 hash\n"
           "  --runtime-mode=<embed|external>  embed runtime bitcode (default) or reference external libwky_runtime\n"
           "  --symbols                  print JSON symbol inventory without writing artifacts\n"
           "  --definition <[file:]line:col>  lookup symbol declaration as JSON\n"
		   "  --debug/-g   runtime bounds checks (trap on violation)\n"
		   "  --test       run @test functions instead of main\n"
		   "  -O0/-O1/-O2/-O3  optimization level passed through (default -O2)\n"
		   "  --lto        enable link-time optimization (LTO)\n"
		   "  --pgo-gen[=file]  instrument binary for profile generation\n"
		   "  --pgo-use=<file>  use profile data for optimization\n"
		   "  --bounds-check=<safe|always|never> bounds checking policy\n"
		   "  --emit-hash  emit deterministic SHA-256 hash of output module\n"
		   "  --check      validate without writing artifacts or invoking the linker\n"
           "  --optimization-report[=<file>]  write static IR facts (default optimization.json)\n"
		   "  --diagnostic-format=<text|json>  diagnostic output format\n"
		   "  --explain <E####|W####>  explain a stable diagnostic code\n"
		   "  --format     validate syntax and write canonical source to stdout\n"
		   "  --format-check  fail if source needs formatting\n"
		   "  --color=<when>   diagnostics color: auto|always|never (default auto)\n"
		   "  --version    print version and exit\n"
		   "  -h, --help   show this help\n",
		   prog);
}

static char *rewrite_v2_ens_expr(const char *s, size_t n,
                                 const char *const *muts, uint32_t mut_cnt) {
	char *out = malloc(n * 6 + 16);
	if (!out) return NULL;
	size_t o = 0, i = 0;
	while (i < n) {
		if (isalpha((unsigned char)s[i]) || s[i] == '_') {
			size_t st = i;
			while (i < n && (isalnum((unsigned char)s[i]) || s[i] == '_')) i++;
			size_t idl = i - st;
			int is_field = (st > 0 && s[st - 1] == '.');
			if (!is_field && ((idl == 4 && !strncmp(s + st, "post", 4)) ||
			                  (idl == 3 && !strncmp(s + st, "old", 3)))) {
				size_t j = i;
				while (j < n && (s[j] == ' ' || s[j] == '\t')) j++;
				if (j < n && s[j] == '(') {
					size_t p_open = j++;
					while (j < n && (s[j] == ' ' || s[j] == '\t')) j++;
					size_t id2 = j;
					while (j < n && (isalnum((unsigned char)s[j]) || s[j] == '_')) j++;
					size_t id2l = j - id2;
					size_t k = j;
					while (k < n && (s[k] == ' ' || s[k] == '\t')) k++;
					if (idl == 4 && id2l > 0 && k < n && s[k] == ')') {
						int is_m = 0;
						for (uint32_t m = 0; m < mut_cnt; ++m)
							if (strlen(muts[m]) == id2l && !strncmp(muts[m], s + id2, id2l)) { is_m = 1; break; }
						if (is_m) {
							memcpy(out + o, s + id2, id2l);
							o += id2l;
							i = k + 1;
							continue;
						}
					} else if (idl == 3 && id2l > 0 && k < n && s[k] == ')') {
						memcpy(out + o, s + st, (k + 1) - st);
						o += (k + 1) - st;
						i = k + 1;
						continue;
					}
					(void)p_open;
				}
			}
			int is_m = 0;
			if (!is_field) {
				for (uint32_t m = 0; m < mut_cnt; ++m)
					if (strlen(muts[m]) == idl && !strncmp(muts[m], s + st, idl)) { is_m = 1; break; }
			}
			if (is_m) {
				memcpy(out + o, "old(", 4); o += 4;
				memcpy(out + o, s + st, idl); o += idl;
				out[o++] = ')';
			} else {
				memcpy(out + o, s + st, idl); o += idl;
			}
		} else {
			out[o++] = s[i++];
		}
	}
	out[o] = '\0';
	return out;
}

static int run_migrate_contracts(const char *src_path, const MirModule *mir) {
	char *raw = read_file(src_path);
	if (!raw) return 1;
	size_t rlen = strlen(raw);
	size_t lcap = 64, lcnt = 0;
	char **lines = malloc(sizeof(*lines) * lcap);
	if (!lines) { free(raw); return 1; }
	size_t pos = 0;
	while (pos <= rlen) {
		size_t nl = pos;
		while (nl < rlen && raw[nl] != '\n') nl++;
		if (lcnt == lcap) {
			lcap *= 2;
			char **gl = realloc(lines, sizeof(*lines) * lcap);
			if (!gl) { free(lines); free(raw); return 1; }
			lines = gl;
		}
		size_t ll = nl - pos;
		lines[lcnt] = malloc(ll + 1);
		if (ll) memcpy(lines[lcnt], raw + pos, ll);
		lines[lcnt][ll] = '\0';
		lcnt++;
		if (nl >= rlen) break;
		pos = nl + 1;
	}
	free(raw);
	if (lcnt > 0 && lines[lcnt - 1][0] == '\0') { free(lines[--lcnt]); }
	unsigned char *add_v2 = calloc(lcnt ? lcnt : 1, 1);
	for (const MirFunc *fn = mir->funcs; fn; fn = fn->next) {
		if (fn->is_extern || fn->assurance.is_contract_v2 || fn->line == 0 || fn->line > lcnt) continue;
		if (!fn->ensures_expr && !fn->ensures_ok_expr && !fn->ensures_err_expr) continue;
		const char *muts[32]; uint32_t mcnt = 0;
		for (uint32_t pi = 0; pi < fn->param_count && mcnt < 32; ++pi) {
			if (fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT)
				muts[mcnt++] = fn->params[pi].name;
		}
		if (mcnt == 0) continue;
		size_t fl = fn->line - 1;
		size_t hdr_start = fl;
		while (hdr_start > 0) {
			const char *prev = lines[hdr_start - 1];
			while (*prev == ' ' || *prev == '\t') prev++;
			if (*prev == '@') hdr_start--;
			else break;
		}
		size_t hdr_end = fl;
		while (hdr_end < lcnt && !strchr(lines[hdr_end], '{')) hdr_end++;
		if (hdr_end >= lcnt) hdr_end = lcnt - 1;
		add_v2[hdr_start] = 1;
		for (size_t li = hdr_start; li <= hdr_end; ++li) {
			const char *ln = lines[li];
			const char *kws[] = { "@ensures_ok(", "@ensures_err(", "@ensures(", "ensures_ok ", "ensures_err ", "ensures " };
			for (size_t ki = 0; ki < sizeof(kws) / sizeof(*kws); ++ki) {
				const char *hit = strstr(ln, kws[ki]);
				if (!hit) continue;
				if (kws[ki][0] != '@' && hit > ln && (isalnum((unsigned char)hit[-1]) || hit[-1] == '_' || hit[-1] == '@'))
					continue;
				size_t p_off = (size_t)(hit - ln);
				size_t klen = strlen(kws[ki]);
				if (kws[ki][0] == '@') {
					size_t es = p_off + klen, e = es;
					int d = 1;
					while (ln[e] && d > 0) {
						if (ln[e] == '(') d++;
						else if (ln[e] == ')') { d--; if (!d) break; }
						e++;
					}
					if (d == 0) {
						char *rw = rewrite_v2_ens_expr(ln + es, e - es, muts, mcnt);
						if (rw) {
							size_t nl_len = es + strlen(rw) + strlen(ln + e) + 1;
							char *nl = malloc(nl_len);
							memcpy(nl, ln, es);
							strcpy(nl + es, rw);
							strcat(nl, ln + e);
							free(rw);
							free(lines[li]);
							lines[li] = nl;
							ln = lines[li];
						}
					}
				} else {
					size_t es = p_off + klen;
					size_t e = strlen(ln);
					char *rw = rewrite_v2_ens_expr(ln + es, e - es, muts, mcnt);
					if (rw) {
						size_t nl_len = es + strlen(rw) + 1;
						char *nl = malloc(nl_len);
						memcpy(nl, ln, es);
						strcpy(nl + es, rw);
						free(rw);
						free(lines[li]);
						lines[li] = nl;
						ln = lines[li];
					}
				}
				break;
			}
		}
	}
	for (size_t li = 0; li < lcnt; ++li) {
		if (add_v2[li]) fputs("@contract_v2\n", stdout);
		fputs(lines[li], stdout);
		fputc('\n', stdout);
		free(lines[li]);
	}
	free(lines);
	free(add_v2);
	return 0;
}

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
	int strict_cert = 0;
	int draft_mode = 0;
	int verify_contracts = 0;
	int verify_all = 0;
	int verify_inventory = 0;
	int explain_facts = 0;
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
        } else if (strcmp(argv[i], "--draft") == 0) {
            draft_mode = 1;
        } else if (strcmp(argv[i], "--verify-contracts") == 0) {
            verify_contracts = 1;
        } else if (strcmp(argv[i], "--verify-all") == 0) {
            verify_all = 1;
            verify_contracts = 1;
        } else if (strcmp(argv[i], "--verify-inventory") == 0) {
            verify_inventory = 1;
        } else if (strcmp(argv[i], "--explain-facts") == 0) {
            explain_facts = 1;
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
	mir->draft_mode = draft_mode;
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
	                  strict_cert || verify_contracts || vir_check || check_genesis || genesis_file ||
	                  asm_gate || anchor_base || anchor_release || check_concurrency ||
	                  spec_bind_path || emit_c_shells || emit_lean_challenge || interp_func;
	mir->verify_all = verify_all;
	mir->explain_facts = explain_facts;
	mir->generic_func_template_count = (uint32_t)p.generic_function_count;
	mir->generic_struct_template_count = (uint32_t)p.generic_struct_count;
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
	if (verify_contracts || strict_cert || auto_verify_contracts) {
		WkyContractCacheOpts copts = {
			.enable_cache = vc_cache_enable,
			.cache_dir = vc_cache_dir
		};
		WkyContractCacheStats cstats = {0};
		WkyContractDiag cdiag = {0};
		char cerr[2048] = "";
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
			if (verify_inventory) wky_verify_print_inventory(stdout, mir, json_diagnostics);
			free(expanded);
			arena_free(&a);
			return 1;
		}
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
				if (json_diagnostics) {
					uint32_t dl = 0, dc = 0;
					parse_loc_prefix(derr, &dl, &dc);
					emit_verify_diag_json("delta", "E0009", src_path, dl, dc, NULL, derr,
					                      NULL, NULL, NULL, 0, 0, NULL);
				} else {
					fprintf(stderr, "still: delta check FAILED (%d): %s\n", (int)ds, derr);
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
	if (interp_func) {
		uint64_t iargs[16];
		uint32_t iargc = 0;
		if (interp_args && *interp_args) {
			char *dup = arena_strdup(&a, interp_args);
			char *tok = strtok(dup, ",");
			while (tok && iargc < 16) {
				while (*tok == ' ' || *tok == '\t') tok++;
				iargs[iargc++] = (*tok == '-')
					? (uint64_t)strtoll(tok, NULL, 0)
					: (uint64_t)strtoull(tok, NULL, 0);
				tok = strtok(NULL, ",");
			}
		}
		uint64_t rval = 0;
		char ierr[512] = "";
		WkyInterpStatus ist = mir_interp_call(mir, interp_func, iargs, iargc, 1000000u,
		                                      &rval, ierr, sizeof(ierr));
		if (ist != WKY_INTERP_OK) {
			fprintf(stderr, "interp: TRAP %d%s%s\n", (int)ist,
			        ierr[0] ? ": " : "", ierr);
			free(expanded);
			arena_free(&a);
			return 10 + (int)ist;
		}
		printf("interp: %llu\n", (unsigned long long)rval);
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
			}
			LLVMDisposeModule(lmod);
			LLVMContextDispose(lctx);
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
	const char *obj_for_compiler = final_object;
	if (!check_only && !obj_for_compiler && link_exe) {
		const char *tmp_base = getenv("TMPDIR");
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
	WkyEmitOpts eopts = {
		.opt_level = opt_level,
		.enable_lto = enable_lto,
		.emit_hash = emit_hash,
		.runtime_external = runtime_external,
		.check_only = check_only,
		.target_triple = NULL,
		.pgo_gen = pgo_gen,
		.pgo_use = pgo_use,
		.ir_path = check_only ? NULL : ir_out,
		.bc_path = check_only ? NULL : bc_out,
		.obj_path = check_only ? NULL : obj_for_compiler,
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
	int rc = archive ? archive_object(link_obj,out_name) :
        link_object(link_obj,out_name,enable_lto,pgo_gen!=NULL,target_triple,
                    link_inputs,link_input_count,link_flags,link_flag_count,link_cxx,shared);
	if (temp_obj_path) {
		unlink(temp_obj_path);
		rmdir(temp_dir_buf);
	}
	if (rc != 0) {
		fprintf(stderr, "still: linking failed\n");
		free(expanded);
		arena_free(&a);
		return 2;
	}
	printf("[Whisky] Built '%s'\n", out_name);
	if (verify_inventory || verify_all) {
		wky_verify_print_inventory(stdout, mir, json_diagnostics);
	}
	free(expanded);
	arena_free(&a);
	return 0;
}
