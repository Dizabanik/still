#include "backend/internal.h"
#include "support/sha256.h"
#include <llvm-c/Error.h>

void still_optimize_and_write(StillCompiler *c, const char *filename) {
	still_di_finalize(c); // Finish metadata before verification or optimization.

	// Verify the module *before* any optimization runs. This catches
	// malformed metadata, type mismatches, and structural IR errors with
	// the most precise diagnostics (post-optimization errors are harder to
	// attribute).
	{
		char *error = NULL;
		if (LLVMVerifyModule(c->module, LLVMPrintMessageAction, &error)) {
			if (!c->check_only && getenv("STILL_DUMP_BAD"))
				LLVMPrintModuleToFile(c->module, "tmp/bad2.ll", NULL);
			still_diag_error_at(STILL_E_SEMANTIC,
						   c->source_filename ? c->source_filename : "<wky>",
						   NULL, 0, "LLVM module verification failed:\n%s",
						   error);
			LLVMDumpModule(c->module);
			LLVMDisposeMessage(error);
			exit(1);
		}
		if (error)
			LLVMDisposeMessage(error);
	}

	char *error_msg = NULL;
	LLVMTargetMachineRef machine = c->target_machine;
	wky_verify_safety(c, machine);
	if (c->check_only) {
		LLVMDisposeTargetMachine(machine);
		LLVMDisposeTargetData(c->target_data);
		c->target_machine = NULL;
		c->target_data = NULL;
		return;
    }

    wky_emit_c_abi(c);
    StillOptimizationSnapshot *report_before=still_report_snapshot(c);
    // Coroutine transforms must run before the main pipeline so coro-split
	// lowers the frame before inlining decisions are made. The pass
	// pipeline follows the -O level: O0 skips optimization entirely, O1/O2
	// use LLVM's curated defaults (O2 is still's default), and O3 layers
	// aggressive vectorization + unrolling on top.
    LLVMPassBuilderOptionsRef opts = LLVMCreatePassBuilderOptions();
    char pipeline[2048] = "";
    if (!getenv("STILL_NO_OPT")) {
		if (c->pgo_use) {
			char pgo_opt[1024];
			snprintf(pgo_opt, sizeof(pgo_opt), "-pgo-test-profile-file=%s", c->pgo_use);
			const char *pgo_argv[] = { "still", pgo_opt };
			LLVMParseCommandLineOptions(2, pgo_argv, "");
		}

		if (c->pgo_gen) {
			strcat(pipeline, "pgo-instr-gen,instrprof,");
		} else if (c->pgo_use) {
			strcat(pipeline, "pgo-instr-use,");
		}
		strcat(pipeline, "coro-early,coro-split,coro-elide,coro-cleanup");

		switch (c->opt_level) {
		case 0:
			break;
		case 1:
			strcat(pipeline, ",default<O1>");
			break;
		case 3:
			strcat(pipeline, ",default<O3>");
			break;
		default:
			strcat(pipeline, ",default<O2>");
			break;
		}
		if (c->enable_lto || c->opt_level == 3) {
			int lto_lvl = c->opt_level > 0 ? c->opt_level : 2;
			char lto_buf[32];
			snprintf(lto_buf, sizeof(lto_buf), ",lto<O%d>", lto_lvl);
			strcat(pipeline, lto_buf);
		}
		if (c->opt_level >= 2)
			strcat(pipeline, ",function(sroa,instcombine,simplifycfg)");
		LLVMErrorRef pass_error = LLVMRunPasses(c->module, pipeline, machine, opts);
		if (pass_error) {
			char *message = LLVMGetErrorMessage(pass_error);
			still_diag_error_at(STILL_E_SEMANTIC, c->source_filename, NULL, 0, "optimization failed: %s", message);
			LLVMDisposeErrorMessage(message);
			exit(1);
		}
	}
    LLVMDisposePassBuilderOptions(opts);
    still_report_write(c,report_before,*pipeline ? pipeline : "disabled by STILL_NO_OPT");

    if (LLVMWriteBitcodeToFile(c->module, filename) != 0) {
		still_diag_error_at(STILL_E_SEMANTIC,
					   c->source_filename ? c->source_filename : "<wky>", NULL,
                       0, "error writing bitcode");
        exit(1);
    }
	if (LLVMPrintModuleToFile(c->module, "output.ll", &error_msg)) {
		still_diag_error_at(STILL_E_SEMANTIC,
					   c->source_filename ? c->source_filename : "<wky>", NULL,
					   0, "writing file failed: %s", error_msg);
        LLVMDisposeMessage(error_msg);
        exit(1);
	}

	// Emit the object file directly through the same TargetMachine. This
	// keeps DWARF sections (clang's .bc pipeline was dropping them) and
	// gives the driver something to link without recompiling LLVM IR.
	const char *obj_path = "output.o";
	if (LLVMTargetMachineEmitToFile(machine, c->module, obj_path,
									LLVMObjectFile, &error_msg)) {
		still_diag_error_at(STILL_E_SEMANTIC,
					   c->source_filename ? c->source_filename : "<wky>", NULL,
					   0, "emitting object failed: %s", error_msg);
        LLVMDisposeMessage(error_msg);
        exit(1);
	}

	if (c->emit_hash) {
		FILE *f = fopen(filename, "rb");
		if (f) {
			fseek(f, 0, SEEK_END);
			long sz = ftell(f);
			fseek(f, 0, SEEK_SET);
			unsigned char *buf = malloc(sz);
			if (buf && fread(buf, 1, sz, f) == (size_t)sz) {
				char hash_hex[65];
				still_sha256_hex(buf, (size_t)sz, hash_hex);
				printf("hash: %s\n", hash_hex);
			}
			free(buf);
			fclose(f);
		}
	}

	LLVMDisposeTargetMachine(machine);
	LLVMDisposeTargetData(c->target_data);
	c->target_machine = NULL;
	c->target_data = NULL;
}
