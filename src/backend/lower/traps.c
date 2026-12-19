#include "backend/internal.h"

// Resolve the LLVM address of a (possibly nested) lvalue. Used by both
// value_of_lvalue (for loads) and codegen_stmt (for stores).
//
// The invariant: the returned value is always a POINTER to the storage, and
// *out_type (when requested) is the type of the value stored there. Deref
// nodes therefore return the loaded pointer itself (the address of the
// pointee), which makes chains like `(*p)->field` and `**pp` resolve
// uniformly: each deref level contributes exactly one load of a pointer.
// Lazily DEFINE the module-wide trap: `wky_trap(msg, file, line)` writes a
// diagnostic to stderr and aborts. Defined into the module itself (not
// linked from a runtime lib) so generated programs stay self-contained.
// Modules that never trap carry no definition at all.
//
// The body uses only portable libc: snprintf into a stack buffer, then
// write(2) to fd 2 -- avoids FILE*/stderr plumbing that differs per libc.
LLVMValueRef get_or_declare_trap_fn(StillCompiler *c) {
	if (c->trap_fn)
		return c->trap_fn;
	LLVMContextRef ctx = c->context;
	LLVMTypeRef i8ptr = LLVMPointerType(LLVMInt8TypeInContext(ctx), 0);
	LLVMTypeRef i32t = LLVMInt32TypeInContext(ctx);
	LLVMTypeRef i64t = LLVMInt64TypeInContext(ctx);
	LLVMTypeRef fn_t = LLVMFunctionType(LLVMVoidTypeInContext(ctx),
										(LLVMTypeRef[]){i8ptr, i8ptr, i32t},
										3, 0);
	LLVMValueRef fn = LLVMAddFunction(c->module, "wky_trap", fn_t);
	LLVMSetLinkage(fn, LLVMLinkOnceODRLinkage);
	const char *noreturn = "noreturn";
	LLVMAddAttributeAtIndex(
		fn, LLVMAttributeFunctionIndex,
		LLVMCreateEnumAttribute(
			ctx,
			LLVMGetEnumAttributeKindForName(noreturn, strlen(noreturn)),
			0));
	c->trap_fn = fn;

	// Saved builder/function position -- this runs mid-emission elsewhere.
	LLVMBasicBlockRef saved_bb = LLVMGetInsertBlock(c->builder);
	LLVMValueRef saved_func = c->current_func;

	LLVMBasicBlockRef bb = wky_append_block(fn, "entry");
	LLVMPositionBuilderAtEnd(c->builder, bb);

	// declare i32 @snprintf(ptr, i64, ptr, ...)
	LLVMTypeRef snprintf_t =
		LLVMFunctionType(i32t, (LLVMTypeRef[]){i8ptr, i64t, i8ptr}, 3, 1);
	LLVMValueRef snprintf_fn = LLVMGetNamedFunction(c->module, "snprintf");
	if (!snprintf_fn)
		snprintf_fn = LLVMAddFunction(c->module, "snprintf", snprintf_t);
	// declare i32 @write(i32, ptr, i64)
	LLVMTypeRef write_t = LLVMFunctionType(
		i64t, (LLVMTypeRef[]){i32t, i8ptr, i64t}, 3, 0);
	LLVMValueRef write_fn = LLVMGetNamedFunction(c->module, "write");
	if (!write_fn)
		write_fn = LLVMAddFunction(c->module, "write", write_t);
	// declare void @abort()
	LLVMTypeRef abort_t = LLVMFunctionType(LLVMVoidTypeInContext(ctx), NULL, 0, 0);
	LLVMValueRef abort_fn = LLVMGetNamedFunction(c->module, "abort");
	if (!abort_fn)
		abort_fn = LLVMAddFunction(c->module, "abort", abort_t);

	// char buf[512];
	LLVMValueRef buf = LLVMBuildArrayAlloca(
		c->builder, LLVMInt8TypeInContext(ctx),
		LLVMConstInt(i64t, 512, 0), "trap_buf");

	// n = snprintf(buf, 512, "Whisky: trap: %s at %s:%d\n", msg, file, line);
	// Params: msg=0, file=1, line=2.
	LLVMValueRef fmt = LLVMBuildGlobalStringPtr(
		c->builder, "Whisky: trap: %s at %s:%d\n", "trap_fmt");
	LLVMValueRef snargs[6] = {
		buf, LLVMConstInt(i64t, 512, 0), fmt,
		LLVMGetParam(fn, 0), // msg
		LLVMGetParam(fn, 1), // file
		LLVMGetParam(fn, 2)  // line (i32 vararg promotes itself)
	};
	LLVMValueRef n = LLVMBuildCall2(c->builder, snprintf_t, snprintf_fn,
									snargs, 6, "n");

	// write(2, buf, n);
	LLVMValueRef wargs[3] = {LLVMConstInt(i32t, 2, 0), buf,
							 LLVMBuildSExt(c->builder, n, i64t, "n64")};
	LLVMBuildCall2(c->builder, write_t, write_fn, wargs, 3, "");

	LLVMBuildCall2(c->builder, abort_t, abort_fn, NULL, 0, "");
	LLVMBuildUnreachable(c->builder);

	c->current_func = saved_func;
	if (saved_bb)
		LLVMPositionBuilderAtEnd(c->builder, saved_bb);
	return fn;
}

// Keep unlikely error handling out of the hot path. LLVM folds proven checks.
void emit_check_or_trap(StillCompiler *c, ASTNode *n, LLVMValueRef ok, const char *message) {
    if (LLVMIsAConstantInt(ok) && LLVMConstIntGetZExtValue(ok)) {
        still_report_site(c,n,"guard",message,"Lowering proved the safety predicate is constant true.");
        return;
    }
	LLVMBasicBlockRef cont = wky_append_block(c->current_func, "checked");
	LLVMBasicBlockRef trap = wky_append_block(c->current_func, "out_of_bounds");
    LLVMValueRef br = LLVMBuildCondBr(c->builder, ok, cont, trap);
    LLVMMetadataRef site=still_report_site(c,n,"guard",message,NULL);
    still_report_attach(c,br,site);
	set_branch_weights(c, br, 2000, 1);
	LLVMPositionBuilderAtEnd(c->builder, trap);
	LLVMValueRef fn = get_or_declare_trap_fn(c);
	const char *file=c->source_filename;
	int line=n && n->line>0 ? n->line : c->source_line;
	still_diag_location(line,&file,&line);
	LLVMValueRef args[] = {
		LLVMBuildGlobalStringPtr(c->builder, message, "trap_msg"),
		LLVMBuildGlobalStringPtr(c->builder, file ? file : "?", "trap_file"),
		LLVMConstInt(LLVMInt32TypeInContext(c->context), line, 0)};
    LLVMValueRef call=LLVMBuildCall2(c->builder, LLVMGlobalGetValueType(fn), fn, args, 3, "");
    still_report_attach(c,call,site);
	LLVMBuildUnreachable(c->builder);
	LLVMPositionBuilderAtEnd(c->builder, cont);
}
