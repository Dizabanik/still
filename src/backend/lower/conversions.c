#include "backend/internal.h"

// Normalize a condition value to i1. Integer conditions wider than one bit
// become `!= 0`; pointers become null checks.
LLVMValueRef cond_to_bool(StillCompiler *c, LLVMValueRef cond) {
	LLVMTypeRef t = LLVMTypeOf(cond);
	switch (LLVMGetTypeKind(t)) {
	case LLVMIntegerTypeKind:
		if (LLVMGetIntTypeWidth(t) == 1)
			return cond;
		return LLVMBuildICmp(c->builder, LLVMIntNE, cond, LLVMConstInt(t, 0, 0),
							 "to_bool");
	case LLVMPointerTypeKind:
		return LLVMBuildIsNotNull(c->builder, cond, "ptr_to_bool");
	default:
		still_diag_error_at(STILL_E_TYPE, "<wky>", NULL, 0,
					   "condition must be bool, integer or pointer");
		exit(1);
	}
}

// Coerce `v` (produced from AST type `src_ast`, may be NULL) to `dst`.
// Sign-aware: signed->signed widening is SExt, everything else ZExt, so
// negative values survive integer promotion.
LLVMValueRef coerce_value(StillCompiler *c, LLVMValueRef v, Type *src_ast,
						  LLVMTypeRef dst, Type *dst_ast) {
	LLVMTypeRef src = LLVMTypeOf(v);
	wky_check_conversion(c, v, src_ast, dst, dst_ast);
    Type *source_type=wky_concrete_type(c,src_ast), *destination_type=wky_concrete_type(c,dst_ast);
    if ((source_type && source_type->kind == TYPE_CALLBACK) ||
        (destination_type && destination_type->kind == TYPE_CALLBACK)) {
        if (wky_types_same(source_type,destination_type)) return v;
        if (destination_type && destination_type->kind == TYPE_CALLBACK && LLVMIsAConstantInt(v) && LLVMIsNull(v))
            return LLVMConstNull(dst);
        still_diag_error_at(STILL_E_TYPE,c->source_filename,NULL,c->source_line,
                           "callback values require matching signatures or a null constant");
        exit(1);
    }
    if (destination_type && destination_type->borrowed &&
        (!source_type || !source_type->borrowed || !wky_types_same(source_type, destination_type))) {
        still_diag_error_at(STILL_E_TYPE, c->source_filename, NULL, c->source_line,
            "a borrowed pointer must keep the same live pointee type");
        exit(1);
    }
    if (source_type && source_type->kind==TYPE_VOID && LLVMGetTypeKind(dst)!=LLVMVoidTypeKind) {
        still_diag_error_at(STILL_E_TYPE,c->source_filename,NULL,c->source_line,"a void expression cannot initialize a value"); exit(1);
    }
    if ((source_type && source_type->kind==TYPE_HANDLE) || (destination_type && destination_type->kind==TYPE_HANDLE)) {
        if (!wky_types_same(source_type,destination_type)) {
            still_diag_error_at(STILL_E_TYPE,c->source_filename,NULL,c->source_line,"coroutine handles cannot be forged or converted to raw pointers"); exit(1);
        }
    }
    if (source_type && destination_type &&
        ((source_type->kind==TYPE_STRUCT && destination_type->kind==TYPE_STRUCT) ||
         (source_type->kind==TYPE_SLICE && destination_type->kind==TYPE_SLICE) ||
         (source_type->kind==TYPE_ARRAY && destination_type->kind==TYPE_ARRAY)) &&
        !wky_types_same(source_type,destination_type)) {
        still_diag_error_at(STILL_E_TYPE,c->source_filename,NULL,c->source_line,"incompatible aggregate types require an explicit conversion"); exit(1);
    }
    if (source_type && destination_type &&
        (source_type->kind==TYPE_PTR || source_type->kind==TYPE_AMP || destination_type->kind==TYPE_PTR || destination_type->kind==TYPE_AMP) &&
        !wky_types_same(source_type,destination_type) && source_type->kind!=TYPE_SLICE && source_type->kind!=TYPE_ARRAY)
        wky_require_unsafe(c,NULL,"raw pointer conversion");
    if ((wky_is_tagged(source_type) || wky_is_tagged(destination_type)) &&
        !wky_types_same(source_type,destination_type)) {
        still_diag_error_at(STILL_E_TYPE,c->source_filename,NULL,0,
            "cannot implicitly convert between distinct enum types");
        exit(1);
    }
    if (wky_contains_managed(c,source_type,0) || wky_contains_managed(c,destination_type,0)) {
        if ((destination_type && (!source_type || !wky_types_same(source_type,destination_type))) || src != dst) {
			still_diag_error_at(STILL_E_TYPE, c->source_filename, NULL, 0,
				"managed references cannot be cast, forged, or implicitly converted");
			exit(1);
		}
	}
	if (src == dst)
		return v;

	LLVMTypeKind sk = LLVMGetTypeKind(src);
	LLVMTypeKind dk = LLVMGetTypeKind(dst);

	if (sk == LLVMIntegerTypeKind && dk == LLVMIntegerTypeKind) {
		unsigned sw = LLVMGetIntTypeWidth(src);
		unsigned dw = LLVMGetIntTypeWidth(dst);
		if (dw == 1 && sw > 1)
			// Anything -> bool is a != 0 test. A plain trunc would keep
			// only the low bit: (bool)42 must be true, not false.
			return LLVMBuildICmp(c->builder, LLVMIntNE, v,
								 LLVMConstInt(src, 0, 0), "to_bool");
		if (dw < sw)
			return LLVMBuildTrunc(c->builder, v, dst, "trunc");
		if (sw < dw) {
			// Widen by the SOURCE's own signedness. When the destination
			// AST is unknown (extern params arrive as bare LLVM types),
			// the source type is all we have -- and a negative i32 must
			// sext even when heading into an untyped i64 slot.
			int signed_ext = type_is_signed(c, src_ast);
			return signed_ext ? LLVMBuildSExt(c->builder, v, dst, "sext")
							  : LLVMBuildZExt(c->builder, v, dst, "zext");
		}
		return v;
	}
	if (sk == LLVMIntegerTypeKind && is_fp_kind(dk))
		return type_is_signed(c, src_ast)
				   ? LLVMBuildSIToFP(c->builder, v, dst, "sitofp")
				   : LLVMBuildUIToFP(c->builder, v, dst, "uitofp");
	if (is_fp_kind(sk) && dk == LLVMIntegerTypeKind && LLVMGetIntTypeWidth(dst)==1)
		return LLVMBuildFCmp(c->builder, LLVMRealUNE, v, LLVMConstReal(src, 0.0), "float_to_bool");
	if (is_fp_kind(sk) && dk == LLVMIntegerTypeKind)
		return type_is_signed(c, dst_ast)
				   ? LLVMBuildFPToSI(c->builder, v, dst, "fptosi")
				   : LLVMBuildFPToUI(c->builder, v, dst, "fptoui");
	if (is_fp_kind(sk) && is_fp_kind(dk)) {
		if (sk == dk)
			return v;
		// Width decides direction; equal widths of different encodings
		// (f16 <-> bf16) go through f32 as the common meeting ground.
		unsigned sw_ = sk == LLVMHalfTypeKind     ? 16
					   : sk == LLVMBFloatTypeKind ? 16
					   : sk == LLVMFloatTypeKind  ? 32
												  : 64;
		unsigned dw_ = dk == LLVMHalfTypeKind     ? 16
					   : dk == LLVMBFloatTypeKind ? 16
					   : dk == LLVMFloatTypeKind  ? 32
												  : 64;
		if (sw_ < dw_)
			return LLVMBuildFPExt(c->builder, v, dst, "fpext");
		if (sw_ > dw_)
			return LLVMBuildFPTrunc(c->builder, v, dst, "fptrunc");
		LLVMTypeRef f32_t = LLVMFloatTypeInContext(c->context);
		LLVMValueRef up = LLVMBuildFPExt(c->builder, v, f32_t, "fpmeet");
		return LLVMBuildFPTrunc(c->builder, up, dst, "fpnarrow");
	}
	if (sk == LLVMStructTypeKind && dk == LLVMPointerTypeKind &&
		src_ast && src_ast->kind == TYPE_SLICE)
		return LLVMBuildExtractValue(c->builder, v, 0, "slice_decay");
	if (sk == LLVMPointerTypeKind && dk == LLVMPointerTypeKind)
		return LLVMBuildPointerCast(c->builder, v, dst, "ptr_cast");
	if (sk==LLVMPointerTypeKind && dk==LLVMIntegerTypeKind) { wky_require_unsafe(c,NULL,"raw address conversion"); return LLVMBuildPtrToInt(c->builder,v,dst,"address_bits"); }
	if (sk==LLVMIntegerTypeKind && dk==LLVMPointerTypeKind) { wky_require_unsafe(c,NULL,"raw address conversion"); return LLVMBuildIntToPtr(c->builder,v,dst,"raw_address"); }
	if (sk==LLVMArrayTypeKind && dk==LLVMPointerTypeKind && source_type && source_type->kind==TYPE_ARRAY) {
		LLVMValueRef slot=create_entry_block_alloca(c,src,"array_decay_temp");
		LLVMBuildStore(c->builder,v,slot);
		return slot;
	}
	if (sk == LLVMArrayTypeKind && dk == LLVMStructTypeKind &&
		src_ast && src_ast->kind == TYPE_ARRAY &&
		dst_ast && dst_ast->kind == TYPE_SLICE) {
		// Array value -> slice view: spill the array so the data pointer
		// has an address, then pair it with the constant length. The
		// optimizer promotes the spill away in release builds.
		LLVMValueRef slot =
			create_entry_block_alloca(c, src, "to_slice_arr");
		LLVMBuildStore(c->builder, v, slot);
		LLVMTypeRef elem = get_llvm_type(c, src_ast->inner);
		LLVMValueRef data = LLVMBuildGEP2(
			c->builder, elem, slot,
			(LLVMValueRef[]){LLVMConstInt(LLVMInt64TypeInContext(c->context),
										  0, 0)},
			1, "slice_data");
		LLVMValueRef view = LLVMGetUndef(dst);
		view = LLVMBuildInsertValue(c->builder, view, data, 0,
									"slice_ins_data");
		view = LLVMBuildInsertValue(
			c->builder, view,
			LLVMConstInt(LLVMInt64TypeInContext(c->context),
						 (unsigned long long)src_ast->array_len, 0),
			1, "slice_ins_len");
		return view;
	}
	if (sk == LLVMPointerTypeKind && dk == LLVMStructTypeKind &&
		dst_ast && dst_ast->kind == TYPE_SLICE) {
		// T* -> []T: length unknown at compile time; a raw pointer makes a
		// zero-length view rather than a guess. Explicit and safe.
		LLVMValueRef view = LLVMGetUndef(dst);
		view = LLVMBuildInsertValue(c->builder, view, v, 0,
									"slice_ins_data");
		view = LLVMBuildInsertValue(
			c->builder, view,
			LLVMConstInt(LLVMInt64TypeInContext(c->context), 0, 0),
			1, "slice_ins_len");
		return view;
	}
	if (sk==LLVMIntegerTypeKind && dk==LLVMPointerTypeKind && LLVMIsAConstantInt(v) && !LLVMConstIntGetZExtValue(v))
		return LLVMConstNull(dst);
	if (sk == LLVMStructTypeKind && dk == LLVMStructTypeKind) {
		if (src == dst)
			return v;
		LLVMValueRef slot = create_entry_block_alloca(c, src, "struct_coerce_src");
		LLVMBuildStore(c->builder, v, slot);
		LLVMValueRef cast_ptr = LLVMBuildPointerCast(c->builder, slot, LLVMPointerType(dst, 0), "struct_coerce_cast");
		return LLVMBuildLoad2(c->builder, dst, cast_ptr, "struct_coerce_val");
	}
	if (sk == dk)
		return v;
	// Last resort: bitcast between same-sized types; otherwise the value is
	// incompatible with the destination and that's a real codegen bug.
	still_diag_error_at(STILL_E_TYPE,c->source_filename,NULL,c->source_line,
				   "incompatible value types; use an explicit conversion");
	exit(1);
}
