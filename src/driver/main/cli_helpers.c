#include "main_internal.h"


int link_object(const char *obj_path,const char *output,int lto,int profile,const char *target,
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

int archive_object(const char *obj_path,const char *output) {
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

char *resolve_manifest_rel(Arena *arena, const char *manifest_path, const char *rel) {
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

int verify_spec_package_for_impl(Arena *a, const char *impl_manifest,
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

const char *mir_diag_code_str(MirDiagCode code, const char *message) {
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

void emit_verify_diag_json_ex(const char *category, const char *outcome_category,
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

void emit_verify_diag_json(const char *category, const char *code_str,
                                  const char *file, uint32_t line, uint32_t col,
                                  const char *func_name, const char *message,
                                  const char *counterexample, const char *hint,
                                  const char *sec_file, uint32_t sec_line, uint32_t sec_col,
                                  const char *sec_msg) {
	emit_verify_diag_json_ex(category, NULL, code_str, file, line, col, func_name,
	                         message, counterexample, hint, sec_file, sec_line, sec_col, sec_msg);
}

int mir_module_has_contract_annotations(const MirModule *m) {
	if (!m) return 0;
	if (mir_module_has_inv(m)) return 1;
	for (MirFunc *f = m->funcs; f; f = f->next) {
		if (f->is_extern || !f->blocks) continue;
		if (f->assurance.is_no_abort || f->assurance.is_boundary ||
		    f->assurance.is_total || f->assurance.is_math_fn || f->decreases_expr ||
		    f->requires_expr || f->ensures_expr ||
		    f->ensures_ok_expr || f->ensures_err_expr || f->inv_expr ||
		    f->assurance.has_space_bounds || f->assurance.is_strong_fault_rollback)
			return 1;
	}
	return 0;
}

int mir_module_has_secret(const MirModule *m) {
	if (!m) return 0;
	for (MirFunc *f = m->funcs; f; f = f->next) {
		if (!f->is_extern && f->blocks && f->assurance.is_secret) return 1;
	}
	return 0;
}

void print_source_line_snippet(FILE *out, const char *file_path,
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

void parse_loc_prefix(const char *msg, uint32_t *line_out, uint32_t *col_out) {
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

void load_generic_metadata(Arena *arena, MirModule *module, const Parser *parser) {
    module->generic_func_template_count = (uint32_t)parser->generic_function_count;
    module->generic_struct_template_count = (uint32_t)parser->generic_struct_count;
    MirGenericFunction **tail = &module->generic_functions;
    for (int i = 0; i < parser->generic_function_count; ++i) {
        const ASTNode *decl = parser->generic_functions[i];
        MirGenericFunction *generic = arena_alloc(arena, sizeof(*generic));
        generic->name = decl->data.func.name;
        const char *filename = NULL;
        int line = decl->line;
        still_diag_location(decl->line, &filename, &line);
        generic->file = filename ? arena_strdup(arena, filename) : module->source_file;
        generic->line = (uint32_t)line;
        generic->parameter_count = (unsigned)decl->data.func.type_param_count;
        generic->value_parameters = decl->data.func.value_parameters;
        generic->value_constraints = decl->data.func.value_constraints;
        generic->is_pub = decl->is_pub;
        generic->is_library = decl->module_name && driver_is_builtin_module(decl->module_name);
        for (unsigned j = 0; j < generic->parameter_count; ++j)
            generic->parameters[j] = decl->data.func.type_params[j];
        for (int j = 0; j < parser->function_instance_count; ++j) {
            const ParserFunctionInstance *instance = &parser->function_instances[j];
            if (instance->template != decl) continue;
            MirFunc *fn = (MirFunc *)mir_find_func(module, instance->function->data.func.name);
            if (!fn) continue;
            fn->generic_template = generic;
            for (unsigned k = 0; k < generic->parameter_count; ++k)
                if (generic->value_parameters & (1u << k))
                    fn->generic_values[k] = instance->arguments[k]->const_val;
            ++generic->instance_count;
        }
        *tail = generic;
        tail = &generic->next;
    }
}

int verify_generic_templates(Arena *arena, MirModule *module, Parser *parser) {
    MirGenericFunction *generic = module->generic_functions;
    for (int i = 0; i < parser->generic_function_count; ++i, generic = generic->next) {
        const ASTNode *source = parser->generic_functions[i];
        if (!source->data.func.verify_generic) continue;
        ASTNode *symbolic = parser_generic_proof_function(parser, source);
        if (!symbolic) {
            fprintf(stderr, "%s:%u: generic '%s' unverified: symbolic proof needs scalar parameters "
                            "and a single scalar return expression\n", generic->file, generic->line, generic->name);
            return 0;
        }
        ASTNode root = {.type = NODE_PROGRAM, .next = symbolic};
        MirDiagList diagnostics;
        mir_diag_init(&diagnostics, arena);
        MirModule *proof = mir_build_from_ast(arena, module->source_file, &root, &diagnostics);
        proof->strict_cert = module->strict_cert;
        proof->release_mode = module->release_mode;
        proof->today_iso = module->today_iso;
        char error[1024] = "symbolic proof could not lower the template";
        if (!diagnostics.count && mir_verify_module(proof, &diagnostics)) {
            WkyContractCacheOpts no_cache = {0};
            WkyContractDiag detail = {0};
            WkyContractStatus proof_status = wky_verify_module_contracts_ex(arena, proof, 1, &no_cache,
                NULL, &detail, error, sizeof(error));
            const MirFunc *fn = mir_find_func(proof, generic->name);
            if (proof_status == WKY_CONTRACT_OK && fn &&
                fn->evidence.no_abort == WKY_PROP_VERIFIED && fn->evidence.total == WKY_PROP_VERIFIED) {
                generic->proved_all = 1;
                memcpy(generic->proof_digest, fn->proof_digest, sizeof(generic->proof_digest));
                continue;
            }
        }
        fprintf(stderr, "%s:%u: generic '%s' unverified: %s\n", generic->file, generic->line,
                generic->name, diagnostics.head ? diagnostics.head->message : error);
        return 0;
    }
    return 1;
}

MirModule *load_and_build_mir(Arena *a, const char *path, int strict_cert,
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
	load_generic_metadata(a, m, &p);
	m->strict_cert = strict_cert;
	m->today_iso = today_iso;
	free(src);
	return m;
}

int same_file(const char *left, const char *right) {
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
void usage(const char *prog) {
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
           "  --release                  verified release build (strict-cert + verify-all + asm-gate + no cache + policy)\n"
           "  --release-policy <toml>    optional release policy file (stack/effects/extern allowlist/owner)\n"
           "  --emit-release-manifest <f> write artifact-bound JSON release manifest (wky_release_manifest_v1)\n"
           "  --draft                    draft mode: keep all runtime traps and forbid trap elision / nsw / nuw\n"
           "  --simd-target=<feat>       set native SIMD width/target (neon|sse4.2|avx2|avx512f)\n"
           "  --verify-contracts         prove @requires/@ensures, @no_abort, and callee preconditions via Z3\n"
           "  --verify-all               verify every non-extern function as @no_abort + @total (unless @partial)\n"
           "  --verify-inventory         print verified / trusted_extern / unverified inventory\n"
           "  --explain-facts            print inferred facts and provenance during verification\n"
           "  --explain-contracts        print inferred helper summaries, call discharge, and root closure\n"
           "  --reinstate-checks         emit every proof-elided check as an independent trap (differential test mode)\n"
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
           "  --emit-lean-model <f>      emit Aeneas-style pure functional Lean 4 model from safe MIR\n"
           "  --verify-lean-model <p>    verify Lean 4 proof <p> against extracted model (SHA-256 cached)\n"
           "  --lean-model-cache <dir>   cache directory for Lean 4 model proof receipts\n"
           "  --no-lean-cache            disable Lean 4 model proof caching\n"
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

int run_migrate_contracts(const char *src_path, const MirModule *mir) {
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

