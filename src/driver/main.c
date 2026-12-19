#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#include "still/arena.h"
#include "still/compiler.h"
#include "still/diagnostics.h"
#include "still/driver.h"
#include "still/lexer.h"
#include "still/parser.h"
#include "support/sha256.h"
#include <timbr.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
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
           "  --emit-cpp-header <path>   write a C++17 facade header for @c_abi exports\n"
           "  --emit-obj <path>          write native object to <path> (isolates artifacts)\n"
           "  --emit-bc <path>           write LLVM bitcode to <path> (isolates artifacts)\n"
           "  --emit-ir <path>           write LLVM IR to <path> (isolates artifacts)\n"
           "  --emit-deps <path>         write Make/Ninja depfile for transitive imports\n"
           "  --emit-interface <path>    write JSON module interface summary\n"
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
           "  --memory-metrics  instrument managed reference checks and stable guards\n"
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

int main(int argc, char **argv) {
	const char *src_path = NULL;
	const char *out_name = NULL;
	const char *c_header = NULL;
	const char *cpp_header = NULL;
	const char *emit_obj = NULL;
	const char *emit_bc = NULL;
	const char *emit_ir = NULL;
	const char *emit_deps = NULL;
	const char *emit_interface = NULL;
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
    int memory_metrics = 0;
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
        } else if (strcmp(argv[i], "--emit-cpp-header") == 0 && i + 1 < argc) {
            cpp_header=argv[++i];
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
        } else if (strcmp(argv[i], "--memory-metrics") == 0) {
            memory_metrics = 1;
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
    if (!src_path) {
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
    if (cpp_header && (check_only || format || !*cpp_header)) {
        fprintf(stderr,"still: --emit-cpp-header requires an output path and code generation\n");
        return 2;
    }
    int query_mode = list_symbols || definition_spec;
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
    const char *final_object = emit_obj ? emit_obj : (!link_exe && out_name ? out_name : (isolate_artifacts ? NULL : "output.o"));
    if (!check_only && (c_header || cpp_header || out_name || isolate_artifacts)) {
        const char *bc_out = emit_bc ? emit_bc : (isolate_artifacts ? NULL : "output.bc");
        const char *ir_out = emit_ir ? emit_ir : (isolate_artifacts ? NULL : "output.ll");
        const char *outputs[] = {bc_out, ir_out, final_object, link_exe ? out_name : NULL,
                                 c_header, cpp_header, emit_deps, emit_interface};
        for (size_t i = 0; i < sizeof(outputs)/sizeof(*outputs); ++i) {
            if (!outputs[i]) continue;
            for (size_t j = 0; j < i; ++j) {
                if (outputs[j] && same_file(outputs[i],outputs[j])) {
                    fprintf(stderr,"still: output paths conflict at '%s'\n",outputs[i]);
                    return 2;
                }
            }
            if (same_file(outputs[i],src_path)) {
                fprintf(stderr,"still: output path conflicts with source '%s'\n",outputs[i]);
                return 2;
            }
            const char *last_module = NULL;
            for (ASTNode *node = root->next; node; node = node->next) {
                if (!node->module_name || node->module_name == last_module) continue;
                last_module = node->module_name;
                if (strcmp(last_module,src_path) && same_file(outputs[i],last_module)) {
                    fprintf(stderr,"still: output path conflicts with source '%s'\n",outputs[i]);
                    return 2;
                }
            }
            for (int j = 0; j < link_input_count; ++j) {
                if (same_file(outputs[i],link_inputs[j])) {
                    fprintf(stderr,"still: output path conflicts with link input '%s'\n",outputs[i]);
                    return 2;
                }
            }
            for (size_t j = 0; j < native_bitcode_count; ++j) {
                if (same_file(outputs[i],native_bitcode[j])) {
                    fprintf(stderr,"still: output path conflicts with bitcode input '%s'\n",outputs[i]);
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
            return 2;
        }
        size_t tlen = strlen(temp_dir_buf) + sizeof("/module.o");
        char *tobj = arena_alloc(&a, tlen);
        snprintf(tobj, tlen, "%s/module.o", temp_dir_buf);
        temp_obj_path = tobj;
        obj_for_compiler = tobj;
    }

	StillCompiler compiler;
	still_init(&compiler, "wky_main", &a);
	compiler.test_mode = test_mode;
	compiler.uses_print = p.uses_print;
	still_set_debug(&compiler, debug_build);
	still_set_source_file(&compiler, src_path);
	compiler.enable_lto = enable_lto;
	compiler.pgo_gen = pgo_gen;
	compiler.pgo_use = pgo_use;
	compiler.bounds_check_mode = bounds_check_mode;
	compiler.emit_hash = emit_hash;
	compiler.check_only = check_only;
    compiler.memory_metrics = memory_metrics;
    compiler.optimization_report=optimization_report;
    compiler.executable_path=link_exe ? out_name : NULL;
    compiler.object_path=obj_for_compiler;
    compiler.bitcode_path=emit_bc;
    compiler.ir_path=emit_ir;
    compiler.deps_path=emit_deps;
    compiler.interface_path=emit_interface;
    compiler.isolate_artifacts=isolate_artifacts;
    compiler.runtime_external=runtime_external;
    compiler.import_deps=import_deps;
    compiler.import_dep_count=import_dep_count;
    compiler.source_hash_hex=source_hash_hex;
    compiler.c_header_path=c_header;
    compiler.cpp_header_path=cpp_header;
    compiler.native_bitcode=native_bitcode;
    compiler.native_bitcode_count=native_bitcode_count;
    compiler.opt_level = opt_level;
	// Codegen errors only know a line number; the source text lets them
	// render caret snippets like parser errors do.
	compiler.source_text = expanded;
	compiler.source_len = (int)strlen(expanded);
	still_compile(&compiler, root);
	still_optimize_and_write(&compiler, emit_bc ? emit_bc : "output.bc");
	if (check_only) return 0;
	if (emit_deps) {
		const char *dep_target = link_exe ? out_name : (obj_for_compiler ? obj_for_compiler : (emit_bc ? emit_bc : emit_ir));
		if (emit_depfile(emit_deps, dep_target, import_deps, import_dep_count) != 0) {
			if (temp_obj_path) { unlink(temp_obj_path); rmdir(temp_dir_buf); }
			return 2;
		}
	}

	if (!link_exe) {
		if (obj_for_compiler) printf("[Whisky] Wrote '%s'\n",obj_for_compiler);
		else if (emit_bc) printf("[Whisky] Wrote '%s'\n",emit_bc);
		else if (emit_ir) printf("[Whisky] Wrote '%s'\n",emit_ir);
		else printf("[Whisky] Wrote output.bc\n");
		return 0;
	}

	// Finish the requested native output with the platform toolchain.
	const char *link_obj = obj_for_compiler ? obj_for_compiler : "output.o";
	int rc = archive ? archive_object(link_obj,out_name) :
        link_object(link_obj,out_name,enable_lto,pgo_gen!=NULL,LLVMGetTarget(compiler.module),
                    link_inputs,link_input_count,link_flags,link_flag_count,link_cxx,shared);
	if (temp_obj_path) {
		unlink(temp_obj_path);
		rmdir(temp_dir_buf);
	}
	if (rc != 0) {
		fprintf(stderr, "still: linking failed\n");
		return 2;
	}
	printf("[Whisky] Built '%s'\n", out_name);

	return 0;
}
