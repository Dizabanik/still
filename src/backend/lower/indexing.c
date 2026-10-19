#include "backend/internal.h"

// `base[i]` on a struct providing impl `self_index`: evaluate the base's
// ADDRESS (the method mutates through it for self* receivers, and by-value
// receivers copy from the same storage), the index, then call.
LLVMValueRef codegen_index_overload(StillCompiler *c, ASTNode *n) {
	char mangled[256];
	ASTNode *obj = n->data.index.object;
	Type *bt = index_base_struct_type(c, obj);
	if (!bt)
		return NULL;
	snprintf(mangled, sizeof(mangled), "%s__self_index", bt->name);
	LLVMValueRef fn = LLVMGetNamedFunction(c->module, mangled);
	if (!fn) {
		still_error(STILL_E_UNDEF, n, "missing `%s` -- index overload not emitted",
			 mangled);
		exit(1);
	}
	LLVMTypeRef fn_t = LLVMGlobalGetValueType(fn);
	wky_check_call_safety(c,n,fn);
	LLVMTypeRef base_elem_unused = NULL;
	LLVMValueRef base_addr =
		get_address(c, obj, &base_elem_unused);
	// By-value receivers take the struct VALUE: load from the resolved
	// storage. Pointer receivers (`self*`) take the address as-is -- zero
	// copy either way once the optimizer runs.
	LLVMTypeRef recv_t = LLVMTypeOf(LLVMGetParam(fn, 0));
	if (LLVMGetTypeKind(recv_t)==LLVMPointerTypeKind) wky_require_mutable(c,obj);
	LLVMValueRef self_arg =
		LLVMGetTypeKind(recv_t) == LLVMPointerTypeKind
			? base_addr
			: LLVMBuildLoad2(c->builder, recv_t, base_addr, "idx_self");
	LLVMValueRef idx = codegen_expr(c, n->data.index.index);
	// Widen/narrow the index to whatever the method declares (usually
	// i64), matching how ordinary integer args are coerced at call sites.
	// Bare VAR_REF indices carry no parser-side type -- stamp it from the
	// declaration so a signed i32 widens with sext, not zext.
	Type *src_t = n->data.index.index->data_type;
	if (!src_t && n->data.index.index->type == NODE_VAR_REF) {
		Scope *sv = scope_find(
			c, n->data.index.index->data.var_ref.name);
		src_t = (sv && sv->node) ? sv->node->data_type : NULL;
		if (src_t)
			n->data.index.index->data_type = src_t;
	}
	LLVMTypeRef want_t = LLVMTypeOf(LLVMGetParam(fn, 1));
	if (want_t && LLVMGetTypeKind(want_t) == LLVMIntegerTypeKind &&
		LLVMTypeOf(idx) != want_t) {
		Type dst = {0};
		dst.kind = TYPE_I64;
		dst.is_signed = 1; // index slots are signed; sext negatives
		idx = coerce_value(c, idx, src_t, want_t, &dst);
	}
	return LLVMBuildCall2(c->builder, fn_t, fn,
						  (LLVMValueRef[]){self_arg, idx}, 2,
						  "idx_overload");
}
