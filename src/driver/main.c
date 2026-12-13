#include "still/arena.h"
#include "still/compiler.h"
#include "still/diagnostics.h"
#include "still/driver.h"
#include "still/lexer.h"
#include "still/parser.h"
#include <timbr.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <spawn.h>
#include <sys/wait.h>
#include <errno.h>
extern char **environ;

static int link_object(const char *output,int lto,int profile,const char *target,
                       char **link_inputs,int link_input_count) {
	char **args=calloc((size_t)link_input_count+12,sizeof(*args));
    if (!args) { fputs("still: out of memory while linking\n",stderr); return 2; } int count=0;
	args[count++]="clang"; args[count++]="-pthread";
#ifdef __APPLE__
	args[count++]="-target"; args[count++]=(char *)target;
#endif
	if (lto) args[count++]="-flto";
	if (profile) args[count++]="-fprofile-instr-generate";
	args[count++]="output.o";
    for (int i=0; i<link_input_count; ++i) {
        if (link_inputs[i][0]=='-') {
            fputs("still: prefix a link object name beginning with '-' with './'\n",stderr);
            free(args);
            return 2;
        }
        args[count++]=link_inputs[i];
    }
#ifndef __APPLE__
	// LLVM intrinsics and C math declarations can lower to libm calls,
	// particularly at O0. Keep the library after the object for ELF linkers.
	args[count++]="-lm";
#endif
	args[count++]="-o"; args[count++]=(char *)output; args[count]=NULL;
	pid_t child;
	int result=posix_spawnp(&child,args[0],NULL,NULL,args,environ);
	if (result==ENOENT) { args[0]="cc"; result=posix_spawnp(&child,args[0],NULL,NULL,args,environ); }
	if (result) { fprintf(stderr,"still: cannot start linker: %s\n",strerror(result)); return 2; }
	int status;
	while (waitpid(child,&status,0)<0) if (errno!=EINTR) return 2;
	return WIFEXITED(status) && WEXITSTATUS(status)==0 ? 0 : 2;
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
		   "  -o <name>    output executable name (default: source stem)\n"
		   "  -c           emit output.bc and output.o without linking\n"
           "  --link-object <path>  include a compiled native object\n"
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
    int link_input_count=0;

	for (int i = 1; i < argc; i++) {
		if (strcmp(argv[i], "-o") == 0 && i + 1 < argc) {
			out_name = argv[++i];
        } else if (strcmp(argv[i], "--link-object") == 0 && i + 1 < argc) {
            link_inputs[link_input_count++]=argv[++i];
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
    if (optimization_report && (check_only || format)) {
        fprintf(stderr,"still: optimization reports require code generation; --check and --format do not write artifacts\n");
        return 2;
    }

	timbr_init();
	// One summary line per process, on every exit path (parser errors exit
	// from main; codegen errors call exit(1) deep inside emission).
	atexit(still_diag_summary);

    Arena a;
    arena_init(&a, 1024 * 1024 * 10);
    if (!out_name) {
        const char *stem_end=strrchr(src_path,'.');
        size_t length=stem_end ? (size_t)(stem_end-src_path) : strlen(src_path);
        char *name=arena_alloc(&a,length+1);
        memcpy(name,src_path,length); name[length]='\0'; out_name=name;
    }

	char *expanded = expand_imports(src_path, &a);
	still_diag_set_source(expanded,(int)strlen(expanded));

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
    compiler.opt_level = opt_level;
	// Codegen errors only know a line number; the source text lets them
	// render caret snippets like parser errors do.
	compiler.source_text = expanded;
	compiler.source_len = (int)strlen(expanded);
	still_compile(&compiler, root);
	still_optimize_and_write(&compiler, "output.bc");
	if (check_only) return 0;

	if (!link_exe) {
		printf("[Whisky] Wrote output.bc\n");
		return 0;
	}

	// Link a native executable via the system C compiler.
	int rc = link_object(out_name,enable_lto,pgo_gen!=NULL,LLVMGetTarget(compiler.module),link_inputs,link_input_count);
	if (rc != 0) {
		fprintf(stderr, "still: linking failed\n");
		return 2;
	}
	printf("[Whisky] Built '%s'\n", out_name);

	return 0;
}
