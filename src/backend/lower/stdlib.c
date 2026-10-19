#include "backend/internal.h"

static LLVMTypeRef wky_std_fn_type(StillCompiler *c, const char *qualified);
static LLVMValueRef declare_puts_std(StillCompiler *c);

// Exact prototypes for the std.* process/io surface. Like declare_libc_fn,
// a wrong prototype is UB, so each symbol is spelled out; anything not
// listed returns NULL.
static LLVMTypeRef wky_std_fn_type(StillCompiler *c, const char *qualified) {
	LLVMContextRef ctx = c->context;
	LLVMTypeRef i32 = LLVMInt32TypeInContext(ctx);
	LLVMTypeRef i64 = LLVMInt64TypeInContext(ctx);
	LLVMTypeRef ptr = LLVMPointerType(LLVMInt8TypeInContext(ctx), 0);
	if (strcmp(qualified, "std.process.exit") == 0)
		return LLVMFunctionType(LLVMVoidTypeInContext(ctx),
								(LLVMTypeRef[]){i32}, 1, 0);
	if (strcmp(qualified, "std.io.puts") == 0)
		return LLVMFunctionType(i32, (LLVMTypeRef[]){ptr}, 1, 0);
	if (strcmp(qualified, "std.io.eputs") == 0)
		// macOS exposes `stderr` as a macro over __stderrp, so there is no
		// linkable C symbol; back eputs with write(2) instead (fd 2), and
		// return the byte count like fputs would.
		return LLVMFunctionType(i64,
								(LLVMTypeRef[]){ptr, i64},
								2, 0);
	if (strcmp(qualified, "std.process.arg_count") == 0)
		return LLVMFunctionType(i32, NULL, 0, 0);
	if (strcmp(qualified, "std.process.arg_at") == 0)
		return LLVMFunctionType(LLVMStructTypeInContext(ctx,
			(LLVMTypeRef[]){ptr, i64}, 2, 0), (LLVMTypeRef[]){i32}, 1, 0);
	return NULL;
}

// std.io.puts is libc puts(3) itself: same newline-appending contract,
// goes through stdio so it interleaves correctly with printf. (eputs
// keeps the raw write(2) path -- stderr is unbuffered by C standard.)
static LLVMValueRef declare_puts_std(StillCompiler *c) {
	LLVMTypeRef i32 = LLVMInt32TypeInContext(c->context);
	LLVMTypeRef ptr = LLVMPointerType(LLVMInt8TypeInContext(c->context), 0);
	if (!LLVMGetNamedFunction(c->module, "puts"))
		LLVMAddFunction(c->module, "puts",
						LLVMFunctionType(i32, (LLVMTypeRef[]){ptr}, 1, 0));
	return LLVMGetNamedFunction(c->module, "puts");
}

// Exact prototypes for common libc functions used via stdc.*. A mismatched// declaration is UB -- e.g. declaring strcpy variadic miscompiles on arm64
// because the backend routes varargs calls through a different ABI path.
LLVMValueRef declare_libc_fn(StillCompiler *c, const char *name) {
	LLVMContextRef ctx = c->context;
	LLVMTypeRef i8ptr = LLVMPointerType(LLVMInt8TypeInContext(ctx), 0);
	LLVMTypeRef i32 = LLVMInt32TypeInContext(ctx);
	LLVMTypeRef i64 = LLVMInt64TypeInContext(ctx);
	// Existing definition/declaration wins.
	if (LLVMGetNamedFunction(c->module, name))
		return NULL;
	struct {
		const char *name;
		LLVMTypeRef ret;
		LLVMTypeRef params[4];
		unsigned n;
	} table[] = {
		{"strcpy", i8ptr, {i8ptr, i8ptr}, 2},
		{"strncpy", i8ptr, {i8ptr, i8ptr, i64}, 3},
		{"strcat", i8ptr, {i8ptr, i8ptr}, 2},
		{"strcmp", i32, {i8ptr, i8ptr}, 2},
		{"strncmp", i32, {i8ptr, i8ptr, i64}, 3},
		{"strlen", i64, {i8ptr}, 1},
		{"strchr", i8ptr, {i8ptr, i32}, 2},
		{"strstr", i8ptr, {i8ptr, i8ptr}, 2},
		{"memset", i8ptr, {i8ptr, i32, i64}, 3},
		{"memcpy", i8ptr, {i8ptr, i8ptr, i64}, 3},
		{"memmove", i8ptr, {i8ptr, i8ptr, i64}, 3},
		{"memcmp", i32, {i8ptr, i8ptr, i64}, 3},
		{"puts", i32, {i8ptr}, 1},
	};
	for (unsigned k = 0; k < sizeof(table) / sizeof(table[0]); k++) {
		if (strcmp(table[k].name, name) != 0)
			continue;
		return LLVMAddFunction(
			c->module, name,
			LLVMFunctionType(table[k].ret, table[k].params, table[k].n, 0));
	}
	return NULL;
}

LLVMValueRef declare_wky_runtime_fn(StillCompiler *c, const char *name) {
	if (strncmp(name, "__wky_", sizeof("__wky_") - 1) != 0)
		return NULL;
	if (LLVMGetNamedFunction(c->module, name))
		return LLVMGetNamedFunction(c->module, name);

	LLVMContextRef ctx = c->context;
	LLVMTypeRef void_t = LLVMVoidTypeInContext(ctx);
	LLVMTypeRef i8ptr = LLVMPointerType(LLVMInt8TypeInContext(ctx), 0);
	LLVMTypeRef i8 = LLVMInt8TypeInContext(ctx);
	LLVMTypeRef i32 = LLVMInt32TypeInContext(ctx);
	LLVMTypeRef i64 = LLVMInt64TypeInContext(ctx);
	LLVMTypeRef f64 = LLVMDoubleTypeInContext(ctx);

	if (strcmp(name, "__wky_flush") == 0 || strcmp(name, "__wky_print_nl") == 0) {
		return LLVMAddFunction(c->module, name, LLVMFunctionType(void_t, NULL, 0, 0));
	}
	if (strcmp(name, "__wky_print_str") == 0) {
		LLVMTypeRef args[] = {i8ptr, i64};
		return LLVMAddFunction(c->module, name, LLVMFunctionType(void_t, args, 2, 0));
	}
	if (strcmp(name, "__wky_print_cstr") == 0) {
		LLVMTypeRef args[] = {i8ptr};
		return LLVMAddFunction(c->module, name, LLVMFunctionType(void_t, args, 1, 0));
	}
	if (strcmp(name, "__wky_print_char") == 0) {
		LLVMTypeRef args[] = {i8};
		return LLVMAddFunction(c->module, name, LLVMFunctionType(void_t, args, 1, 0));
	}
	if (strcmp(name, "__wky_print_bool") == 0) {
		LLVMTypeRef args[] = {i32};
		return LLVMAddFunction(c->module, name, LLVMFunctionType(void_t, args, 1, 0));
	}
	if (strcmp(name, "__wky_print_i64") == 0 || strcmp(name, "__wky_print_u64") == 0) {
		LLVMTypeRef args[] = {i64};
		return LLVMAddFunction(c->module, name, LLVMFunctionType(void_t, args, 1, 0));
	}
	if (strcmp(name, "__wky_print_f64") == 0) {
		LLVMTypeRef args[] = {f64};
		return LLVMAddFunction(c->module, name, LLVMFunctionType(void_t, args, 1, 0));
	}
	if (strcmp(name, "__wky_print_f64_prec") == 0) {
		LLVMTypeRef args[] = {f64, i32};
		return LLVMAddFunction(c->module, name, LLVMFunctionType(void_t, args, 2, 0));
	}
	if (strcmp(name, "__wky_print_hex") == 0) {
		LLVMTypeRef args[] = {i64, i32};
		return LLVMAddFunction(c->module, name, LLVMFunctionType(void_t, args, 2, 0));
	}
	if (strcmp(name, "__wky_print_pad_i64") == 0) {
		LLVMTypeRef args[] = {i64, i32, i8};
		return LLVMAddFunction(c->module, name, LLVMFunctionType(void_t, args, 3, 0));
	}
	return NULL;
}

// Declare a std.* function under its bare leaf name with its exact
// prototype. Returns the existing declaration if one is already present.
LLVMValueRef declare_std_fn(StillCompiler *c, const char *qualified) {
	const char *leaf = strrchr(qualified, '.');
	leaf = leaf ? leaf + 1 : qualified;
	if (LLVMGetNamedFunction(c->module, leaf))
		return LLVMGetNamedFunction(c->module, leaf);
	LLVMTypeRef t = wky_std_fn_type(c, qualified);
	if (!t)
		return NULL;
	LLVMContextRef ctx = c->context;
	LLVMTypeRef i32 = LLVMInt32TypeInContext(ctx);
	LLVMTypeRef i64 = LLVMInt64TypeInContext(ctx);
	LLVMTypeRef ptr = LLVMPointerType(LLVMInt8TypeInContext(ctx), 0);
	// std.process.arg_count/arg_at read __wky_argc/__wky_argv globals
	// captured by @main's prologue. Synthesized here on first use.
	if (strcmp(qualified, "std.process.arg_count") == 0 ||
		strcmp(qualified, "std.process.arg_at") == 0) {
		LLVMTypeRef i8t = LLVMInt8TypeInContext(ctx);
		const char *gname =
			strcmp(qualified, "std.process.arg_at") == 0 ? "__wky_argv"
														 : "__wky_argc";
		LLVMValueRef gv = LLVMGetNamedGlobal(c->module, gname);
		if (!gv) {
			gv = LLVMAddGlobal(
				c->module,
				strcmp(gname, "__wky_argv") == 0
					? LLVMPointerType(LLVMPointerType(i8t, 0), 0)
					: i32,
				gname);
			LLVMSetInitializer(gv, LLVMConstNull(LLVMGlobalGetValueType(gv)));
			LLVMSetLinkage(gv, LLVMPrivateLinkage);
		}
		char fname[64];
		snprintf(fname, sizeof(fname), "__wky_%s",
				 strcmp(qualified, "std.process.arg_at") == 0 ? "arg_at"
															  : "arg_count");
		LLVMValueRef f = LLVMGetNamedFunction(c->module, fname);
		if (f)
			return f;
		if (strcmp(qualified, "std.process.arg_at") == 0) {
			f = LLVMAddFunction(c->module, fname, t);
			LLVMBasicBlockRef bb = wky_append_block(f, "entry");
			LLVMBuilderRef ab = LLVMCreateBuilderInContext(ctx);
			LLVMPositionBuilderAtEnd(ab, bb);
			LLVMValueRef argc_g = LLVMGetNamedGlobal(c->module, "__wky_argc");
			if (!argc_g) {
				argc_g = LLVMAddGlobal(c->module, i32, "__wky_argc");
				LLVMSetInitializer(argc_g, LLVMConstNull(i32));
				LLVMSetLinkage(argc_g, LLVMPrivateLinkage);
			}
			LLVMBuilderRef saved_builder = c->builder;
			LLVMValueRef saved_fn = c->current_func;
			c->builder = ab; c->current_func = f;
			LLVMValueRef count = LLVMBuildLoad2(ab, i32, argc_g, "argc");
			emit_check_or_trap(c, NULL, LLVMBuildICmp(ab, LLVMIntULT, LLVMGetParam(f, 0), count, "arg_ok"), "argument index out of bounds");
			c->builder = saved_builder; c->current_func = saved_fn;
			LLVMTypeRef argv_t =
				LLVMPointerType(LLVMPointerType(i8t, 0), 0);
			LLVMValueRef slot = LLVMBuildGEP2(
				ab, LLVMPointerType(i8t, 0),
				LLVMBuildLoad2(ab, argv_t, gv, "argv"),
				(LLVMValueRef[]){LLVMGetParam(f, 0)}, 1, "slot");
			LLVMValueRef s = LLVMBuildLoad2(ab, LLVMPointerType(i8t, 0),
											slot, "arg");
			LLVMValueRef lenfn = LLVMGetNamedFunction(c->module, "strlen");
			if (!lenfn) lenfn = LLVMAddFunction(c->module, "strlen", LLVMFunctionType(i64, &ptr, 1, 0));
			LLVMValueRef len = LLVMBuildCall2(ab, LLVMGlobalGetValueType(lenfn), lenfn, &s, 1, "arg_len");
			LLVMValueRef view = LLVMBuildInsertValue(ab, LLVMGetUndef(LLVMGetReturnType(t)), s, 0, "arg_data");
			view = LLVMBuildInsertValue(ab, view, len, 1, "arg_view");
			LLVMBuildRet(ab, view);
			LLVMDisposeBuilder(ab);
		} else {
			f = LLVMAddFunction(c->module, fname,
								LLVMFunctionType(i32, NULL, 0, 0));
			LLVMBasicBlockRef bb =
				LLVMAppendBasicBlockInContext(ctx, f, "entry");
			LLVMBuilderRef ab = LLVMCreateBuilderInContext(ctx);
			LLVMPositionBuilderAtEnd(ab, bb);
			LLVMValueRef n = LLVMBuildLoad2(ab, i32, gv, "argc");
			LLVMBuildRet(ab, n);
			LLVMDisposeBuilder(ab);
		}
		return f;
	}

	if (strcmp(qualified, "std.io.puts") == 0)
		return declare_puts_std(c);

	// eputs lowers onto write(2): declare it once and synthesize the full
	// call inside a tiny module-local wrapper so callers see a plain
	// i32(str)-shaped function. (stderr is unbuffered by C standard, so
	// raw write cannot reorder against printf output.)
	if (strcmp(qualified, "std.io.eputs") == 0) {
		int fd = 2;
		char wname[32];
		snprintf(wname, sizeof(wname), "__wky_write_fd%d", fd);
		LLVMValueRef wfn = LLVMGetNamedFunction(c->module, wname);
		if (!wfn) {
			wfn = LLVMAddFunction(
				c->module, wname,
				LLVMFunctionType(LLVMInt64TypeInContext(c->context),
								 (LLVMTypeRef[]){ptr}, 1, 0));
			LLVMAppendBasicBlockInContext(c->context, wfn, "entry");
			LLVMBuilderRef wb =
				LLVMCreateBuilderInContext(c->context);
			LLVMPositionBuilderAtEnd(
				wb, LLVMGetEntryBasicBlock(wfn));
			LLVMValueRef sfn = LLVMGetNamedFunction(c->module, "strlen");
			if (!sfn)
				sfn = LLVMAddFunction(
					c->module, "strlen",
					LLVMFunctionType(LLVMInt64TypeInContext(c->context),
									 (LLVMTypeRef[]){ptr}, 1, 0));
			LLVMValueRef wlen = LLVMBuildCall2(
				wb,
				LLVMFunctionType(LLVMInt64TypeInContext(c->context),
								 (LLVMTypeRef[]){ptr}, 1, 0),
				sfn, (LLVMValueRef[]){LLVMGetParam(wfn, 0)}, 1, "len");
			LLVMBuildCall2(
				wb,
				LLVMFunctionType(LLVMInt64TypeInContext(c->context),
								 (LLVMTypeRef[]){i32, ptr, i64},
								 3, 0),
				LLVMGetNamedFunction(c->module, "write")
					? LLVMGetNamedFunction(c->module, "write")
					: LLVMAddFunction(
						  c->module, "write",
						  LLVMFunctionType(LLVMInt64TypeInContext(ctx),
										   (LLVMTypeRef[]){i32, ptr, i64},
										   3, 0)),
				(LLVMValueRef[]){LLVMConstInt(i32, (unsigned long long)fd,
											  0),
								 LLVMGetParam(wfn, 0), wlen},
				3, "");
			LLVMBuildRet(wb, wlen);
			LLVMDisposeBuilder(wb);
		}
		return LLVMGetNamedFunction(c->module, wname);
	}
	LLVMValueRef fn = LLVMAddFunction(c->module, leaf, t);
	// exit never returns: mark it noreturn so LLVM knows no fallthrough
	// code after the call can be reached.
	if (strcmp(qualified, "std.process.exit") == 0)
		LLVMAddTargetDependentFunctionAttr(fn, "noreturn", "");
	return fn;
}
