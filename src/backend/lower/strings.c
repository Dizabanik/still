#include "backend/internal.h"

static LLVMValueRef build_str_view_field(StillCompiler *c,
										 LLVMTypeRef view_t,
										 LLVMValueRef view, int field);
static const unsigned char *literal_str_bytes(const ASTNode *node,
											  size_t *out_len);

// Relational operators on `str` become strcmp(...) OP 0 -- content
// semantics, not pointer identity (identical literals dedupe to one global,
// so raw pointer == "works" for them and silently miscompares runtime
// strings).
LLVMValueRef build_strcmp_call(StillCompiler *c, LLVMValueRef l,
									  LLVMValueRef r) {
	LLVMTypeRef i8ptr =
		LLVMPointerType(LLVMInt8TypeInContext(c->context), 0);
	LLVMTypeRef fn_t =
		LLVMFunctionType(LLVMInt32TypeInContext(c->context),
						 (LLVMTypeRef[]){i8ptr, i8ptr}, 2, 0);
	LLVMValueRef fn = LLVMGetNamedFunction(c->module, "strcmp");
	if (!fn)
		fn = LLVMAddFunction(c->module, "strcmp", fn_t);
	LLVMValueRef args[2] = {l, r};
	return LLVMBuildCall2(c->builder, fn_t, fn, args, 2, "str_cmp");
}

// A Whisky `str` is ptr<char>; both sides being char-pointers means the user
// wrote a relational operator on strings.
int str_relational(StillCompiler *c, ASTNode *side) {
	Type *t = NULL;
	if (side && side->data_type) {
		t = side->data_type;
	} else if (side && side->type == NODE_VAR_REF) {
		// Bare VAR_REFs carry no parser-side type; resolve through scope
		// like NODE_INDEX does for array indices.
		Scope *sv = scope_find(c, side->data.var_ref.name);
		t = sv ? sv->node->data_type : NULL;
	}
	if (!t || t->kind != TYPE_SLICE || !t->inner)
		return 0;
	return t->inner->kind == TYPE_U8;
}

static LLVMValueRef build_str_view_field(StillCompiler *c,
										 LLVMTypeRef view_t,
										 LLVMValueRef view, int field) {
	return LLVMBuildExtractValue(c->builder, view, (unsigned)field,
								 field == 0 ? "str_d" : "str_l");
}

#include <stdio.h>
// If `node` is a string literal, return its bytes (excluding the NUL the
// stored global carries). Lets == against a literal lower to compares
// against immediates instead of loading the literal from memory.
static const unsigned char *literal_str_bytes(const ASTNode *node,
											  size_t *out_len) {
	*out_len = 0;
	if (!node || node->type != NODE_STRING_LIT ||
		!node->data.str_lit.s_val)
		return NULL;
	*out_len = node->data.str_lit.len;
	return (const unsigned char *)node->data.str_lit.s_val;
}

// Equality of two {ptr,len} views for == and !=: lengths gate the compare,
// then one memcmp over the full length. Passing l_len (not a min() select)
// as the size lets the optimizer fold a constant length into an inline
// load-compare -- the three-way memcmp path cannot, which is why `w ==
// "quick"` in hot loops must come through here, not build_str_memcmp.
LLVMValueRef build_str_eq(StillCompiler *c, LLVMTypeRef view_t,
								 const ASTNode *ln, LLVMValueRef l,
								 const ASTNode *rn, LLVMValueRef r) {
	LLVMContextRef ctx = c->context;
	LLVMTypeRef i64_t = LLVMInt64TypeInContext(ctx);
	LLVMTypeRef i1_t = LLVMInt1TypeInContext(ctx);
	LLVMValueRef ld = build_str_view_field(c, view_t, l, 0);
	LLVMValueRef ll = build_str_view_field(c, view_t, l, 1);
	LLVMValueRef rd = build_str_view_field(c, view_t, r, 0);
	LLVMValueRef rl = build_str_view_field(c, view_t, r, 1);

	// Literal-vs-literal with both byte strings visible: fold entirely.
	size_t lbytes_len = 0, rbytes_len = 0;
	const unsigned char *lbytes = literal_str_bytes(ln, &lbytes_len);
	const unsigned char *rbytes = literal_str_bytes(rn, &rbytes_len);
	if (lbytes && rbytes) {
		int same = (lbytes_len == rbytes_len) &&
				   memcmp(lbytes, rbytes, lbytes_len) == 0;
		return LLVMConstInt(i1_t, same ? 1 : 0, 0);
	}

	// len_l == len_r && bytes equal over len. When both lengths are
	// compile-time constants that differ, fold straight to false without
	// touching memory.
	if (LLVMIsAConstantInt(ll) && LLVMIsAConstantInt(rl) &&
		LLVMConstIntGetSExtValue(ll) != LLVMConstIntGetSExtValue(rl))
		return LLVMConstInt(i1_t, 0, 0);

	long clen = -1;
	LLVMValueRef clen_v = LLVMIsAConstantInt(ll)	? ll
						  : LLVMIsAConstantInt(rl)	? rl
													: NULL;
	int const_len = clen_v && (clen = LLVMConstIntGetSExtValue(clen_v)) >= 1 &&
					clen <= 16;

	// Known literal bytes + constant length: the length test and the
	// chunk compares all go into the CURRENT block as one and-chain --
	// no extra branches for the optimizer to duplicate or reschedule.
	const unsigned char *kb =
		lbytes ? lbytes : rbytes ? rbytes : NULL;
	if (const_len && kb && LLVMIsAConstantInt(ll) && LLVMIsAConstantInt(rl)) {
		LLVMValueRef var_ptr = lbytes ? rd : ld;
		LLVMValueRef lens_eq = NULL;
		if (!LLVMIsAConstantInt(ll) || !LLVMIsAConstantInt(rl)) {
			// One length is runtime: gate on it matching the literal.
			LLVMValueRef run_len = LLVMIsAConstantInt(ll) ? rl : ll;
			lens_eq = LLVMBuildICmp(c->builder, LLVMIntEQ, run_len,
									LLVMConstInt(i64_t, clen, 0),
									"str_lens");
		}
		LLVMValueRef eq_all = NULL;
		size_t off = 0;
		while (off < (size_t)clen) {
			size_t rem = (size_t)clen - off;
			size_t w = rem >= 8 ? 8 : rem >= 4 ? 4 : rem >= 2 ? 2 : 1;
			unsigned bits = (unsigned)(w * 8);
			uint64_t imm = 0;
			memcpy(&imm, kb + off, w);
			LLVMValueRef lp = LLVMBuildGEP2(
				c->builder, LLVMInt8TypeInContext(ctx), var_ptr,
				(LLVMValueRef[]){LLVMConstInt(i64_t, off, 0)}, 1, "");
			LLVMValueRef lv = LLVMBuildLoad2(
				c->builder,
				LLVMIntTypeInContext(ctx, bits), lp,
				w == 1 ? "str_byte" : "str_chunk");
			LLVMSetAlignment(lv, 1);
			LLVMValueRef z = LLVMBuildICmp(
				c->builder, LLVMIntEQ, lv,
				LLVMConstInt(LLVMIntTypeInContext(ctx, bits), imm, 0),
				w == 1 ? "str_byte_eq" : "str_chunk_eq");
			eq_all = eq_all ? LLVMBuildAnd(c->builder, eq_all, z,
										   "str_and")
							: z;
			off += w;
		}
		if (!lens_eq)
			return eq_all;
		return LLVMBuildAnd(c->builder, lens_eq, eq_all, "str_eq");
	}

	LLVMBasicBlockRef entry_bb = LLVMGetInsertBlock(c->builder);
	LLVMBasicBlockRef len_ok =
		wky_append_block(c->current_func, "str_len_ok");
	LLVMBasicBlockRef str_eq_done =
		wky_append_block(c->current_func, "str_eq_done");
	LLVMValueRef lens_eq =
		LLVMBuildICmp(c->builder, LLVMIntEQ, ll, rl, "str_lens");
	LLVMValueRef nonempty = LLVMBuildICmp(c->builder, LLVMIntNE, ll, LLVMConstNull(i64_t), "str_nonempty");
	LLVMValueRef compare = LLVMBuildAnd(c->builder, lens_eq, nonempty, "str_compare");
	LLVMBuildCondBr(c->builder, compare, len_ok, str_eq_done);

	LLVMPositionBuilderAtEnd(c->builder, len_ok);
	// Remaining cases (both lengths runtime, or constant length > 16):
	// one length-gated memcmp call.
	LLVMTypeRef i8ptr = LLVMPointerType(LLVMInt8TypeInContext(ctx), 0);
	LLVMTypeRef i32_t = LLVMInt32TypeInContext(ctx);
	LLVMTypeRef fn_t =
		LLVMFunctionType(i32_t, (LLVMTypeRef[]){i8ptr, i8ptr, i64_t}, 3, 0);
	LLVMValueRef bcmp = LLVMGetNamedFunction(c->module, "memcmp");
	if (!bcmp)
		bcmp = LLVMAddFunction(c->module, "memcmp", fn_t);
	LLVMValueRef args[3] = {ld, rd, ll};
	LLVMValueRef call =
		LLVMBuildCall2(c->builder, fn_t, bcmp, args, 3, "str_bcmp");
	LLVMValueRef eq_bytes = LLVMBuildICmp(
		c->builder, LLVMIntEQ, call, LLVMConstInt(i32_t, 0, 0),
		"str_bytes_eq");
	LLVMBuildBr(c->builder, str_eq_done);

	LLVMPositionBuilderAtEnd(c->builder, str_eq_done);
	LLVMValueRef incoming[2] = {
		eq_bytes, lens_eq};
	LLVMBasicBlockRef preds[2] = {len_ok, entry_bb};
	LLVMValueRef out = LLVMBuildPhi(c->builder, i1_t, "str_eq");
	LLVMAddIncoming(out, incoming, preds, 2);
	return out;
}

// length, ties broken by total length -- the same ordering strcmp gives
// without scanning for terminators. Constant operands fold at -O2.
LLVMValueRef build_str_memcmp(StillCompiler *c, LLVMTypeRef view_t,
									 LLVMValueRef l, LLVMValueRef r) {
	LLVMContextRef ctx = c->context;
	LLVMTypeRef i8ptr =
		LLVMPointerType(LLVMInt8TypeInContext(ctx), 0);
	LLVMTypeRef i64_t = LLVMInt64TypeInContext(ctx);
	LLVMTypeRef i32_t = LLVMInt32TypeInContext(ctx);
	LLVMTypeRef fn_t =
		LLVMFunctionType(i32_t, (LLVMTypeRef[]){i8ptr, i8ptr, i64_t}, 3, 0);
	LLVMValueRef fn = LLVMGetNamedFunction(c->module, "memcmp");
	if (!fn)
		fn = LLVMAddFunction(c->module, "memcmp", fn_t);
	LLVMValueRef ld =
		build_str_view_field(c, view_t, l, 0);
	LLVMValueRef ll =
		build_str_view_field(c, view_t, l, 1);
	LLVMValueRef rd =
		build_str_view_field(c, view_t, r, 0);
	LLVMValueRef rl =
		build_str_view_field(c, view_t, r, 1);
	LLVMValueRef ll_lt =
		LLVMBuildICmp(c->builder, LLVMIntULT, ll, rl, "ll_lt");
	LLVMValueRef min_len =
		LLVMBuildSelect(c->builder, ll_lt, ll, rl, "minlen");
	LLVMValueRef args[3] = {ld, rd, min_len};
	LLVMBasicBlockRef start = LLVMGetInsertBlock(c->builder);
	LLVMBasicBlockRef bytes = wky_append_block(c->current_func, "str_compare_bytes");
	LLVMBasicBlockRef done = wky_append_block(c->current_func, "str_order");
	LLVMValueRef nonempty = LLVMBuildICmp(c->builder, LLVMIntNE, min_len, LLVMConstNull(i64_t), "str_nonempty");
	LLVMBuildCondBr(c->builder, nonempty, bytes, done);
	LLVMPositionBuilderAtEnd(c->builder, bytes);
	LLVMValueRef byte_cmp = LLVMBuildCall2(c->builder, fn_t, fn, args, 3, "str_bcmp");
	LLVMBuildBr(c->builder, done);
	LLVMPositionBuilderAtEnd(c->builder, done);
	LLVMValueRef cmp = LLVMBuildPhi(c->builder, i32_t, "str_prefix_cmp");
	LLVMAddIncoming(cmp, (LLVMValueRef[]){LLVMConstNull(i32_t), byte_cmp},
		(LLVMBasicBlockRef[]){start, bytes}, 2);
	// memcmp result sign: convert to the strcmp-style three-way value.
	LLVMValueRef neg = LLVMBuildICmp(c->builder, LLVMIntSLT, cmp,
									 LLVMConstInt(i32_t, 0, 0), "lt0");
	LLVMValueRef pos = LLVMBuildICmp(c->builder, LLVMIntSGT, cmp,
									 LLVMConstInt(i32_t, 0, 0), "gt0");
	// Equal prefixes: the shorter string sorts first.
	LLVMValueRef tie_neg =
		LLVMBuildICmp(c->builder, LLVMIntSLT, ll, rl, "tie_neg");
	LLVMValueRef tie_val =
		LLVMBuildSelect(c->builder, tie_neg, LLVMConstInt(i32_t, -1, 1),
						LLVMConstInt(i32_t, 1, 0), "tie_val");
	LLVMValueRef tie_is_eq =
		LLVMBuildICmp(c->builder, LLVMIntEQ, ll, rl, "tie_is_eq");
	LLVMValueRef tie_result =
		LLVMBuildSelect(c->builder, tie_is_eq, LLVMConstInt(i32_t, 0, 0),
						tie_val, "tie_result");
	LLVMValueRef by_content =
		LLVMBuildSelect(c->builder, neg, LLVMConstInt(i32_t, -1, 1),
						LLVMBuildSelect(c->builder, pos,
										LLVMConstInt(i32_t, 1, 0),
										tie_result, "sel_pos"),
						"sel_neg");
	(void)i64_t;
	return by_content;
}
