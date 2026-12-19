#include "backend/internal.h"

// Short-circuit evaluation for && and ||. Emits a branch so the RHS is
// only evaluated when the LHS doesn't decide the result -- the same shape
// clang produces, which lets the optimizer flatten it later.
LLVMValueRef codegen_short_circuit(StillCompiler *c, ASTNode *n) {
	int is_and = (n->data.bin_op.op == TOK_ANDAND);
	LLVMValueRef func = c->current_func;

	LLVMValueRef lhs = cond_to_bool(c, codegen_expr(c, n->data.bin_op.left));

	LLVMBasicBlockRef lhs_end = LLVMGetInsertBlock(c->builder);
	LLVMBasicBlockRef rhs_bb =
		wky_append_block(func, is_and ? "and_rhs" : "or_rhs");
	LLVMBasicBlockRef merge_bb = wky_append_block(func, "bool_merge");
	LLVMBuildCondBr(c->builder, lhs, is_and ? rhs_bb : merge_bb,
					is_and ? merge_bb : rhs_bb);

	LLVMPositionBuilderAtEnd(c->builder, rhs_bb);
	LLVMValueRef rhs = cond_to_bool(c, codegen_expr(c, n->data.bin_op.right));
	LLVMBasicBlockRef rhs_end = LLVMGetInsertBlock(c->builder);
	LLVMBuildBr(c->builder, merge_bb);

	LLVMPositionBuilderAtEnd(c->builder, merge_bb);
	LLVMValueRef phi =
		LLVMBuildPhi(c->builder, LLVMInt1TypeInContext(c->context), "sc_val");
	LLVMAddIncoming(phi, (LLVMValueRef[]){lhs, rhs},
					(LLVMBasicBlockRef[]){lhs_end, rhs_end}, 2);
	return phi;
}

// Re-home a 32-bit-or-untyped literal operand to a wider partner's width and
// sign before emission (`~u64_var` desugars to x ^ (-1) with the ones literal
// carrying no parse-time type; emitting it first would truncate to i32).
// Must run BEFORE the operands are codegen'd.
void rehome_wide_literal(StillCompiler *c, ASTNode *n) {
	ASTNode *sides[2] = {n->data.bin_op.left, n->data.bin_op.right};
	for (int si = 0; si < 2; si++) {
		ASTNode *me = sides[si], *other = sides[si ^ 1];
		if (me->type != NODE_LITERAL || other->type == NODE_LITERAL)
			continue;
		// Stamp bare var refs so `other` always carries its declared type.
		if (!other->data_type && other->type == NODE_VAR_REF) {
			Scope *osv = scope_find(c, other->data.var_ref.name);
			if (osv && osv->node && osv->node->data_type)
				other->data_type = osv->node->data_type;
		}
		if (!other->data_type)
			continue;
		if (me->data_type && me->data_type->kind != TYPE_I32 &&
			me->data_type->kind != TYPE_U32)
			continue;
		LLVMTypeRef ot = get_llvm_type(c, other->data_type);
		if (LLVMGetTypeKind(ot) != LLVMIntegerTypeKind)
			continue;
		unsigned ow = LLVMGetIntTypeWidth(ot);
		if (ow <= 32)
			continue;
		int os_ = type_is_signed(c, other->data_type);
		TypeKind wk;
		if (ow == 64)
			wk = os_ ? TYPE_I64 : TYPE_U64;
		else if (ow == 16)
			wk = os_ ? TYPE_I16 : TYPE_U16;
		else
			wk = TYPE_U8;
		Type *wt = arena_alloc(c->arena, sizeof(Type));
		wt->kind = wk;
		me->data_type = wt;
		// Untyped binop (~x on a bare var ref): adopt the partner's type so
		// `let v = ~x;` infers the right width instead of defaulting i32.
		if (!n->data_type)
			n->data_type = wt;
	}
}

LLVMValueRef build_binop(StillCompiler *c, ASTNode *n, LLVMValueRef l,
						 LLVMValueRef r) {
	int op = n->data.bin_op.op;

	LLVMTypeRef l_ty = LLVMTypeOf(l);
	LLVMTypeRef r_ty = LLVMTypeOf(r);
    int string_relation=(op==TOK_ISEQ || op==TOK_NOTEQ || op==TOK_LANGLE || op==TOK_RANGLE || op==TOK_LEQ || op==TOK_REQ) &&
        str_relational(c,n->data.bin_op.left) && str_relational(c,n->data.bin_op.right);
    if (!string_relation && (LLVMGetTypeKind(l_ty)==LLVMPointerTypeKind || LLVMGetTypeKind(r_ty)==LLVMPointerTypeKind)) {
        Type *left=wky_expr_type(c,n->data.bin_op.left), *right=wky_expr_type(c,n->data.bin_op.right);
        int lp=LLVMGetTypeKind(l_ty)==LLVMPointerTypeKind, rp=LLVMGetTypeKind(r_ty)==LLVMPointerTypeKind;
        int callback = (left && left->kind == TYPE_CALLBACK) || (right && right->kind == TYPE_CALLBACK);
        // C-style null constants also cover !pointer, which the parser lowers
        // to 0 == pointer. Never reinterpret an arbitrary integer as a pointer.
        if (op==TOK_ISEQ || op==TOK_NOTEQ) {
            if (lp && !rp && LLVMIsAConstantInt(r) && LLVMIsNull(r)) {
                r=LLVMConstNull(l_ty); rp=1;
            } else if (!lp && rp && LLVMIsAConstantInt(l) && LLVMIsNull(l)) {
                l=LLVMConstNull(r_ty); lp=1;
            }
        }
        if (callback && (op==TOK_ISEQ || op==TOK_NOTEQ) && lp && rp &&
            !LLVMIsNull(l) && !LLVMIsNull(r) && !wky_types_same(left,right)) {
            still_error(STILL_E_TYPE,n,"callback equality requires matching signatures");
            exit(1);
        }
        if (lp && rp && (op==TOK_ISEQ || op==TOK_NOTEQ))
            return LLVMBuildICmp(c->builder,op==TOK_ISEQ ? LLVMIntEQ : LLVMIntNE,l,r,"pointer_equal");
        if (callback) {
            still_error(STILL_E_TYPE,n,"callback pointers support only equality and null tests");
            exit(1);
        }
        wky_require_unsafe(c,n,"raw pointer arithmetic");
        if (op==TOK_PLUS && !lp && rp) { LLVMValueRef tmp=l; l=r; r=tmp; left=right; lp=1; rp=0; }
        if (lp && !rp && (op==TOK_PLUS || op==TOK_MINUS) && LLVMGetTypeKind(LLVMTypeOf(r))==LLVMIntegerTypeKind) {
            LLVMTypeRef index_type=LLVMInt64TypeInContext(c->context);
            r=coerce_value(c,r,right,index_type,NULL);
            if (op==TOK_MINUS) r=LLVMBuildNeg(c->builder,r,"pointer_back");
            LLVMTypeRef element=get_llvm_type(c,left && left->inner ? left->inner : &(Type){.kind=TYPE_U8});
            n->data_type=left;
            return LLVMBuildGEP2(c->builder,element,l,&r,1,"raw_pointer_offset");
        }
        if (lp && rp && op==TOK_MINUS && wky_types_same(left,right)) {
            n->data_type=arena_alloc(c->arena,sizeof(Type)); n->data_type->kind=TYPE_I64;
            LLVMTypeRef index_type=LLVMInt64TypeInContext(c->context);
            LLVMValueRef bytes=LLVMBuildSub(c->builder,LLVMBuildPtrToInt(c->builder,l,index_type,"left_address"),
                LLVMBuildPtrToInt(c->builder,r,index_type,"right_address"),"pointer_bytes");
            if (LLVMIsAInstruction(bytes)) {
                LLVMMetadataRef marker=LLVMMDNodeInContext2(c->context,NULL,0);
                LLVMSetMetadata(bytes,LLVMGetMDKindIDInContext(c->context,"wky.pointer.diff",16),LLVMMetadataAsValue(c->context,marker));
            }
            return LLVMBuildSDiv(c->builder,bytes,LLVMSizeOf(get_llvm_type(c,left->inner)),"pointer_difference");
        }
        still_error(STILL_E_TYPE,n,"unsupported raw pointer operation"); exit(1);
    }

	// String relations: == != < > <= >= become strcmp(...) OP 0. Content
	// semantics, not pointer identity. (String literals with identical
	// contents dedupe to one global, so raw pointer == "works" for them --
	// and silently miscompares anything built at runtime.)
	switch (op) {
	case TOK_ISEQ:
	case TOK_NOTEQ:
	case TOK_LANGLE:
	case TOK_RANGLE:
	case TOK_LEQ:
	case TOK_REQ:
		if (str_relational(c, n->data.bin_op.left) &&
			str_relational(c, n->data.bin_op.right)) {
			LLVMValueRef cmp;
			if (LLVMGetTypeKind(LLVMTypeOf(l)) == LLVMStructTypeKind) {
				// Fat {ptr,len} views. Equality takes the specialized
				// length-gated path so constant-length compares fold into
				// inline load-compares; orderings keep the three-way
				// content compare.
				Type slice_t = {0};
				slice_t.kind = TYPE_SLICE;
				slice_t.inner = NULL;
				slice_t.inner = arena_alloc(c->arena, sizeof(Type));
				slice_t.inner->kind = TYPE_U8;
				LLVMTypeRef view_t = get_llvm_type(c, &slice_t);
				if (op == TOK_ISEQ)
					return build_str_eq(c, view_t, n->data.bin_op.left, l,
								n->data.bin_op.right, r);
				if (op == TOK_NOTEQ) {
					// != is the negation of the same equality; emit the
					// length-gated compare once and flip it.
					LLVMValueRef eq =
						build_str_eq(c, view_t,
									 n->data.bin_op.left, l,
									 n->data.bin_op.right, r);
					return LLVMBuildNot(c->builder, eq, "str_ne");
				}
				cmp = build_str_memcmp(c, view_t, l, r);
			} else {
				wky_require_unsafe(c,n,"reading a raw C string");
				cmp = build_strcmp_call(c, l, r);
			}
			return LLVMBuildICmp(c->builder,
								 op == TOK_ISEQ	 ? LLVMIntEQ
								 : op == TOK_NOTEQ ? LLVMIntNE
								 : op == TOK_LANGLE ? LLVMIntSLT
								 : op == TOK_RANGLE ? LLVMIntSGT
								 : op == TOK_LEQ	? LLVMIntSLE
													: LLVMIntSGE,
								 cmp,
								 LLVMConstInt(LLVMInt32TypeInContext(
									 c->context),0,1),
								 "str_rel");
		}
		break;
	default:
		break;
	}

	// String concat (IDEAS 3): a + b allocates len_a+len_b+1 bytes, copies
	// both views, and stores the NUL. One malloc, two memcpys -- no
	// per-byte loops. (The + never runs when both operands are literals;
	// the folder would have to constant-fold it first.)
	{
		Type *lt2 = n->data.bin_op.left->data_type;
		Type *rt2 = n->data.bin_op.right->data_type;
		if (!lt2 && n->data.bin_op.left->type == NODE_VAR_REF) {
			Scope *s2 = scope_find(
				c, n->data.bin_op.left->data.var_ref.name);
			lt2 = (s2 && s2->node) ? s2->node->data_type : NULL;
		}
		if (!rt2 && n->data.bin_op.right->type == NODE_VAR_REF) {
			Scope *s2 = scope_find(
				c, n->data.bin_op.right->data.var_ref.name);
			rt2 = (s2 && s2->node) ? s2->node->data_type : NULL;
		}
		if ((op == TOK_PLUS || op == TOK_PLUS_EQ) && lt2 && rt2 &&
			lt2->kind == TYPE_SLICE && rt2->kind == TYPE_SLICE &&
			lt2->inner &&
			(lt2->inner->kind == TYPE_U8 || lt2->inner->kind == TYPE_CHAR) &&
			rt2->inner &&
			(rt2->inner->kind == TYPE_U8 || rt2->inner->kind == TYPE_CHAR)) {
			LLVMContextRef ctx = c->context;
			LLVMTypeRef i64_t = LLVMInt64TypeInContext(ctx);
			LLVMTypeRef i8ptr =
				LLVMPointerType(LLVMInt8TypeInContext(ctx), 0);
			Type u8t2 = {0};
			u8t2.kind = TYPE_U8;
			Type slice_t2 = {0};
			slice_t2.kind = TYPE_SLICE;
			slice_t2.inner = &u8t2;
			LLVMTypeRef view_t = get_llvm_type(c, &slice_t2);

			LLVMValueRef ld =
				LLVMBuildExtractValue(c->builder, l, 0, "a_d");
			LLVMValueRef ll =
				LLVMBuildExtractValue(c->builder, l, 1, "a_l");
			LLVMValueRef rd =
				LLVMBuildExtractValue(c->builder, r, 0, "b_d");
			LLVMValueRef rl =
				LLVMBuildExtractValue(c->builder, r, 1, "b_l");
			LLVMValueRef total = LLVMBuildAdd(c->builder, ll, rl, "str_n");
			// total+1 for the NUL.
			LLVMValueRef alloc_n = LLVMBuildAdd(
				c->builder, total, LLVMConstInt(i64_t, 1, 0), "str_cap");
			LLVMTypeRef malloc_t = LLVMFunctionType(
				i8ptr, (LLVMTypeRef[]){i64_t}, 1, 0);
			LLVMValueRef malloc_f = LLVMGetNamedFunction(c->module,
														 "malloc");
			if (!malloc_f)
				malloc_f = LLVMAddFunction(c->module, "malloc", malloc_t);
			LLVMValueRef buf = LLVMBuildCall2(c->builder, malloc_t,
											  malloc_f, &alloc_n, 1,
											  "str_buf");

			// libc memcpy: same machine code as the intrinsic once the
			// optimizer recognizes the libfunc (lowered inline).
			LLVMTypeRef memcpy_t = LLVMFunctionType(
				i8ptr, (LLVMTypeRef[]){i8ptr, i8ptr, i64_t}, 3, 0);
			LLVMValueRef memcpy_f =
				LLVMGetNamedFunction(c->module, "memcpy");
			if (!memcpy_f || LLVMGetTypeKind(LLVMGlobalGetValueType(
								 memcpy_f)) != LLVMFunctionTypeKind ||
				LLVMCountParamTypes(LLVMGlobalGetValueType(memcpy_f)) != 3)
				memcpy_f = LLVMAddFunction(c->module, "memcpy",
										   memcpy_t);

			LLVMValueRef mc1_args[3] = {buf, ld, ll};
			LLVMBuildCall2(c->builder, memcpy_t, memcpy_f, mc1_args, 3,
						   "");
			// Second copy destination: buf + ll (GEP on the raw pointer).
			LLVMValueRef tail_dst = LLVMBuildGEP2(
				c->builder, LLVMInt8TypeInContext(ctx), buf, &ll, 1,
				"str_tail");
			LLVMValueRef mc2_args[3] = {tail_dst, rd, rl};
			LLVMBuildCall2(c->builder, memcpy_t, memcpy_f, mc2_args, 3,
						   "");
			// NUL terminator at buf[total].
			LLVMValueRef nul_dst = LLVMBuildGEP2(
				c->builder, LLVMInt8TypeInContext(ctx), buf, &total, 1,
				"str_nul_slot");
			LLVMBuildStore(c->builder,
						   LLVMConstInt(LLVMInt8TypeInContext(ctx), 0, 0),
						   nul_dst);

			LLVMValueRef view = LLVMGetUndef(view_t);
			view = LLVMBuildInsertValue(c->builder, view, buf, 0,
										"cat_ins_data");
			view = LLVMBuildInsertValue(c->builder, view, total, 1,
										"cat_ins_len");
			return view;
		}
	}

	int l_is_fp = is_fp_kind(LLVMGetTypeKind(l_ty));
	int r_is_fp = is_fp_kind(LLVMGetTypeKind(r_ty));

	// Promote Int to Float/Double if mixed (respect source signedness).
	if (l_is_fp && !r_is_fp) {
		r = coerce_value(c, r, n->data.bin_op.right->data_type, l_ty,
						 n->data.bin_op.left->data_type);
		r_is_fp = 1;
		r_ty = l_ty;
	} else if (!l_is_fp && r_is_fp) {
		l = coerce_value(c, l, n->data.bin_op.left->data_type, r_ty,
						 n->data.bin_op.right->data_type);
		l_is_fp = 1;
		l_ty = r_ty;
	}

	// Mixed FP precision: promote the narrower side up (f16/bf16/f32 all
	// extend toward the widest operand). f16+bf16 meets at f32 -- bf16's
	// 8-bit mantissa can represent every f16 value exactly.
	if (l_is_fp && r_is_fp &&
		LLVMGetTypeKind(l_ty) != LLVMGetTypeKind(LLVMTypeOf(r))) {
		unsigned l_w = LLVMGetTypeKind(l_ty) == LLVMHalfTypeKind   ? 16
					   : LLVMGetTypeKind(l_ty) == LLVMBFloatTypeKind ? 16
																	 : LLVMGetTypeKind(l_ty) == LLVMFloatTypeKind ? 32
																												  : 64;
		unsigned r_w = LLVMGetTypeKind(LLVMTypeOf(r)) == LLVMHalfTypeKind
						   ? 16
					   : LLVMGetTypeKind(LLVMTypeOf(r)) == LLVMBFloatTypeKind
						   ? 16
					   : LLVMGetTypeKind(LLVMTypeOf(r)) == LLVMFloatTypeKind
						   ? 32
						   : 64;
		LLVMTypeRef meet =
			l_w >= r_w ? (l_w == 16 ? LLVMFloatTypeInContext(c->context)
									: l_w == 32 ? LLVMFloatTypeInContext(c->context)
												: LLVMDoubleTypeInContext(c->context))
					   : (r_w == 16 ? LLVMFloatTypeInContext(c->context)
									: r_w == 32 ? LLVMFloatTypeInContext(c->context)
												: LLVMDoubleTypeInContext(c->context));
		if (LLVMTypeOf(l) != meet)
			l = LLVMBuildFPExt(c->builder, l, meet, "promote_l_fp");
		if (LLVMTypeOf(r) != meet)
			r = LLVMBuildFPExt(c->builder, r, meet, "promote_r_fp");
		l_ty = meet;
	}

	if (l_is_fp) {
		switch (op) {
		case TOK_PLUS:
		case TOK_MINUS:
		case TOK_STAR:
		case TOK_SLASH: {
			LLVMValueRef res;
			switch (op) {
			case TOK_PLUS:
				res = LLVMBuildFAdd(c->builder, l, r, "fadd");
				break;
			case TOK_MINUS:
				res = LLVMBuildFSub(c->builder, l, r, "fsub");
				break;
			case TOK_STAR:
				res = LLVMBuildFMul(c->builder, l, r, "fmul");
				break;
			default:
				res = LLVMBuildFDiv(c->builder, l, r, "fdiv");
				break;
			}
			set_fast_math(c, res);
			return res;
		}
		case TOK_LANGLE:
			return LLVMBuildFCmp(c->builder, LLVMRealOLT, l, r, "flt");
		case TOK_RANGLE:
			return LLVMBuildFCmp(c->builder, LLVMRealOGT, l, r, "fgt");
		case TOK_LEQ:
			return LLVMBuildFCmp(c->builder, LLVMRealOLE, l, r, "fle");
		case TOK_REQ:
			return LLVMBuildFCmp(c->builder, LLVMRealOGE, l, r, "fge");
		case TOK_ISEQ:
			return LLVMBuildFCmp(c->builder, LLVMRealOEQ, l, r, "feq");
		case TOK_NOTEQ:
			return LLVMBuildFCmp(c->builder, LLVMRealUNE, l, r, "fne");
		default:
			return l;
		}
	}

	// Integer path. Use sign info from AST types where available; bare
	// variable references carry no parser-side type, so resolve (and stamp)
	// from their declaration -- otherwise i32 vars would shift/compare as
	// unsigned.
	if (!n->data.bin_op.left->data_type &&
		n->data.bin_op.left->type == NODE_VAR_REF) {
		Scope *sv = scope_find(c, n->data.bin_op.left->data.var_ref.name);
		if (sv && sv->node && sv->node->data_type)
			n->data.bin_op.left->data_type = sv->node->data_type;
	}
	if (!n->data.bin_op.right->data_type &&
		n->data.bin_op.right->type == NODE_VAR_REF) {
		Scope *sv = scope_find(c, n->data.bin_op.right->data.var_ref.name);
		if (sv && sv->node && sv->node->data_type)
			n->data.bin_op.right->data_type = sv->node->data_type;
	}
	int l_signed = n->data.bin_op.left->data_type
					   ? type_is_signed(c, n->data.bin_op.left->data_type)
					   : 0;
	int r_signed = n->data.bin_op.right->data_type
					   ? type_is_signed(c, n->data.bin_op.right->data_type)
					   : 0;

	// A bare integer literal defaults to i32 (signed); when it is paired
	// with an unsigned operand of at least its width, the operation follows
	// the unsigned side -- `u32 h * 16777619` must wrap like C's
	// `uint32_t * int`, not take the signed no-wrap fast path (nsw makes
	// the deliberate wrap poison and the optimizer mangles the result).
	if ((l_signed != r_signed) &&
		LLVMGetTypeKind(l_ty) == LLVMIntegerTypeKind &&
		LLVMGetTypeKind(r_ty) == LLVMIntegerTypeKind) {
		unsigned lw = LLVMGetIntTypeWidth(l_ty);
		unsigned rw = LLVMGetIntTypeWidth(r_ty);
		if (l_signed && !r_signed && rw >= lw)
			l_signed = 0; // literal vs unsigned var: go unsigned
		else if (!l_signed && r_signed && lw >= rw)
			r_signed = 0;
	}

	if (LLVMGetTypeKind(l_ty) == LLVMIntegerTypeKind &&
		LLVMGetTypeKind(r_ty) == LLVMIntegerTypeKind && l_ty != r_ty) {
		unsigned lw = LLVMGetIntTypeWidth(l_ty);
		unsigned rw = LLVMGetIntTypeWidth(r_ty);
		// A 1-bit value is a bool result (comparison/logical): its truth
		// value is 1, so it zero-extends no matter what either side's
		// signedness says -- sext would turn `true` into -1.
		if (rw == 1 || (lw > rw)) {
			r = (rw != 1 &&
				 type_is_signed(c, n->data.bin_op.right->data_type))
					? LLVMBuildSExt(c->builder, r, l_ty, "widen_r")
					: LLVMBuildZExt(c->builder, r, l_ty, "widen_r");
			r_ty = l_ty;
		} else {
			l = (lw != 1 &&
				 type_is_signed(c, n->data.bin_op.left->data_type))
					? LLVMBuildSExt(c->builder, l, r_ty, "widen_l")
					: LLVMBuildZExt(c->builder, l, r_ty, "widen_l");
			l_ty = r_ty;
		}
	}

	switch (op) {
	case TOK_LANGLE:
		return (l_signed || r_signed)
				   ? LLVMBuildICmp(c->builder, LLVMIntSLT, l, r, "lt")
				   : LLVMBuildICmp(c->builder, LLVMIntULT, l, r, "ult");
	case TOK_RANGLE:
		return (l_signed || r_signed)
				   ? LLVMBuildICmp(c->builder, LLVMIntSGT, l, r, "gt")
				   : LLVMBuildICmp(c->builder, LLVMIntUGT, l, r, "ugt");
	case TOK_LEQ:
		return (l_signed || r_signed)
				   ? LLVMBuildICmp(c->builder, LLVMIntSLE, l, r, "le")
				   : LLVMBuildICmp(c->builder, LLVMIntULE, l, r, "ule");
	case TOK_REQ:
		return (l_signed || r_signed)
				   ? LLVMBuildICmp(c->builder, LLVMIntSGE, l, r, "ge")
				   : LLVMBuildICmp(c->builder, LLVMIntUGE, l, r, "uge");
	case TOK_ISEQ:
		return LLVMBuildICmp(c->builder, LLVMIntEQ, l, r, "eq");
	case TOK_NOTEQ:
		return LLVMBuildICmp(c->builder, LLVMIntNE, l, r, "ne");
	case TOK_PLUS:
	case TOK_MINUS:
	case TOK_STAR:
	case TOK_SLASH:
	case TOK_PERCENT: {
		// Saturating forms (qadd/qsub/qmul) come in as function calls,
		// not operators -- but a `q`-prefixed call on narrow types lowers
		// to the sat intrinsics. Plain operators keep C wrap/UB rules.
		LLVMValueRef res = wky_integer_op(c, n, op, l, r, l_signed || r_signed,
            (op == TOK_PLUS || op == TOK_MINUS || op == TOK_STAR) && !(l_signed || r_signed) ? 1 : 0);
		if (res)
			return res;
		return l;
	}
	case TOK_AMP:
		return LLVMBuildAnd(c->builder, l, r, "and");
	case TOK_PIPE:
		return LLVMBuildOr(c->builder, l, r, "or");
	case TOK_CARET:
		return LLVMBuildXor(c->builder, l, r, "xor");
	case TOK_SHL:
		return wky_integer_op(c, n, op, l, r, l_signed, 0);
	case TOK_SHR:
		return wky_integer_op(c, n, op, l, r, l_signed, 0);
	default:
		return l;
	}
}
