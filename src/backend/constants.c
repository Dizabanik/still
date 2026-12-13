#include "backend/internal.h"

static int init_is_signed(StillCompiler *c, ASTNode *n);
static LLVMValueRef const_int_as(StillCompiler *c, LLVMValueRef v,
								 LLVMTypeRef dst, int is_signed);
static LLVMValueRef const_eval_expr(StillCompiler *c, ASTNode *n,
									LLVMTypeRef dst);

// --- Constant global initializers ---------------------------------------
// A global initializer is "constant" when it can be evaluated at compile
// time into an LLVM Constant: literals, arrays/structs of constants, and
// simple arithmetic over those. Anything else (calls, var refs, coroutines)
// forces a runtime init in wky_globals_init.



// Integer literals are i32 until coerced; a binop node's data_type tells us
// how the parser typed it. `is_signed` picks sign-extension vs zero-fill and
// signed vs unsigned division/remainder -- mirroring build_int_binop().
static int init_is_signed(StillCompiler *c, ASTNode *n) {
	return n->data_type ? type_is_signed(c, n->data_type) : 0;
}

int global_init_is_constant(StillCompiler *c, ASTNode *n) {
	if (!n)
		return 1;
	switch (n->type) {
	case NODE_LITERAL:
	case NODE_STRING_LIT:
		return 1;
	case NODE_VAR_REF: {
		// Consts (incl. enum members, which desugar to consts) are
		// compile-time values when their initializer is one. The parser's
		// decl table already validated forward refs.
		Scope *sv = scope_find(c, n->data.var_ref.name);
		return sv && sv->node && sv->node->type == NODE_VAR_DECL &&
			   sv->node->data.var_decl.is_const &&
			   global_init_is_constant(c,
									   sv->node->data.var_decl.init);
	}
	case NODE_BINARY_OP:
		return global_init_is_constant(c, n->data.bin_op.left) &&
			   global_init_is_constant(c, n->data.bin_op.right);
	case NODE_CAST:
		return global_init_is_constant(c,n->data.cast.val);
	case NODE_TERNARY:
		return global_init_is_constant(c,n->data.ternary.cond) &&
			global_init_is_constant(c,n->data.ternary.then_expr) &&
			global_init_is_constant(c,n->data.ternary.else_expr);
	case NODE_STRUCT_LITERAL: {
		wky_literal_context(c,n,n->data_type);
		Type *actual=wky_resolve_type(c,n->data_type);
		StructDef *sd=actual->kind==TYPE_STRUCT ? find_struct_def_pub(c,get_llvm_type(c,actual)) : NULL;
		LiteralPlan plan={0};
		if (actual->kind==TYPE_STRUCT) plan=wky_literal_plan(c,n,get_llvm_type(c,actual));
		unsigned at=0;
		for (StructInitItem *it = n->data.struct_lit.items; it; it = it->next,++at) {
			Type *element=actual->kind==TYPE_ARRAY ? actual->inner :
				(sd && !it->spread_from ? sd->fields[plan.indices[at]].ast_type : actual);
			wky_literal_context(c,it->value,element);
			wky_literal_context(c,it->spread_from,actual);
			if (!global_init_is_constant(c, it->value) || !global_init_is_constant(c,it->spread_from))
				return 0;
		}
		if (!plan.spread) {
			for (int i=0; sd && i<sd->field_count; ++i)
				if (!plan.provided[i] && !global_init_is_constant(c,sd->fields[i].default_expr)) return 0;
		}
		return 1;
	}
	case NODE_CALL:
		// Comptime-callable when the evaluator can run it (pure fn over
		// integer constants). The eval itself is the authority.
		return wky_comptime_eval(c, n, 64, NULL) != NULL;
	case NODE_MEMBER_ACCESS: {
		if (n->data.member_access.object->type == NODE_VAR_REF) {
			char mangled[256];
			snprintf(mangled, sizeof(mangled), "%s__%s",
					 n->data.member_access.object->data.var_ref.name,
					 n->data.member_access.member);
			Scope *asv = scope_find(c, mangled);
			if (asv && asv->node && asv->node->type == NODE_VAR_DECL &&
				asv->node->data.var_decl.is_const)
				return global_init_is_constant(c, asv->node->data.var_decl.init);
		}
		return 0;
	}
	default:
		(void)c;
		return 0;
	}
}

// Rebuild an integer constant at `dst`'s width from its raw value, keeping
// the bit pattern for same/narrower widths and re-signing only when growing.
// Replaces the missing LLVMConstTrunc/SExt/ZExt trio with one uniform path.
static LLVMValueRef const_int_as(StillCompiler *c, LLVMValueRef v,
								 LLVMTypeRef dst, int is_signed) {
	LLVMTypeRef src = LLVMTypeOf(v);
	if (src == dst || LLVMGetTypeKind(src) != LLVMIntegerTypeKind ||
		LLVMGetTypeKind(dst) != LLVMIntegerTypeKind)
		return v;
	unsigned sw = LLVMGetIntTypeWidth(src), dw = LLVMGetIntTypeWidth(dst);
	unsigned long long raw = is_signed
								 ? (unsigned long long)LLVMConstIntGetSExtValue(v)
								 : LLVMConstIntGetZExtValue(v);
	if (dw < sw) {
		// Truncation keeps the low bits regardless of signedness.
		raw &= (dw >= 64) ? ~0ULL : ((1ULL << dw) - 1ULL);
		is_signed = 0;
	} else if (sw < dw && !is_signed) {
		// Zero-extended values must not carry garbage in the high bits.
		raw &= (sw >= 64) ? ~0ULL : ((1ULL << sw) - 1ULL);
	}
	return LLVMConstInt(dst, raw, is_signed);
}

// Fold one arithmetic op over two already-extracted operands held at the
// fold width in 64-bit two's complement. Add/sub/mul produce identical bits
// either way; division follows build_int_binop(): signed only when BOTH
// sides are signed. Division/modulo by zero leaves the op unfolded rather
// than crashing the compiler.
int fold_int_binop(int tok, unsigned long long a, unsigned long long b,
						  int lhs_signed, int rhs_signed,
						  unsigned width,
						  unsigned long long *out) {
	uint64_t mask=width==64 ? UINT64_MAX : (UINT64_C(1)<<width)-1;
	a &= mask; b &= mask;
	int div_signed = lhs_signed || rhs_signed;
	__int128 x=(a & (UINT64_C(1)<<(width-1))) ? (__int128)a-((__int128)1<<width) : a;
	__int128 y=(b & (UINT64_C(1)<<(width-1))) ? (__int128)b-((__int128)1<<width) : b;
	if (div_signed && (tok == TOK_PLUS || tok == TOK_MINUS || tok == TOK_STAR)) {
		__int128 value = tok == TOK_PLUS ? x + y : tok == TOK_MINUS ? x - y : x * y;
		__int128 bound = (__int128)1 << (width - 1);
		if (value < -bound || value >= bound) return 0;
		*out = (unsigned long long)value;
		return 1;
	}
	switch (tok) {
	case TOK_PLUS:
		*out = a + b;
		return 1;
	case TOK_MINUS:
		*out = a - b;
		return 1;
	case TOK_STAR:
		*out = a * b;
		return 1;
	case TOK_SLASH:
		if (b == 0 || (div_signed && a == (1ULL << (width-1)) && b == mask))
			return 0;
		*out = div_signed ? (unsigned long long)(x / y)
						  : a / b;
		return 1;
	case TOK_PERCENT:
		if (b == 0 || (div_signed && a == (1ULL << (width-1)) && b == mask))
			return 0;
		*out = div_signed ? (unsigned long long)(x % y)
						  : a % b;
		return 1;
	case TOK_AMP: *out=a&b; return 1;
	case TOK_PIPE: *out=a|b; return 1;
	case TOK_CARET: *out=a^b; return 1;
	case TOK_SHL: if (b>=width) return 0; *out=a<<b; return 1;
	case TOK_SHR: if (b>=width) return 0; *out=lhs_signed ? (uint64_t)(x>>b) : a>>b; return 1;
	case TOK_ISEQ: *out=a==b; return 1;
	case TOK_NOTEQ: *out=a!=b; return 1;
	case TOK_LANGLE: *out=div_signed ? x<y : a<b; return 1;
	case TOK_RANGLE: *out=div_signed ? x>y : a>b; return 1;
	case TOK_LEQ: *out=div_signed ? x<=y : a<=b; return 1;
	case TOK_REQ: *out=div_signed ? x>=y : a>=b; return 1;
	default:
		return 0;
	}
}

// Evaluate a compile-time initializer expression to an LLVM Constant of the
// requested type. Only called after global_init_is_constant() returned true.
LLVMValueRef const_eval_global_init(StillCompiler *c, ASTNode *n,
									LLVMTypeRef dst, Type *dst_ast) {
	if (n->type == NODE_STRING_LIT) {
		// One terminated storage object; lengths always count decoded bytes.
		LLVMValueRef bytes = LLVMConstStringInContext(c->context,
			n->data.str_lit.s_val, (unsigned)n->data.str_lit.len, 0);
		LLVMValueRef storage = LLVMAddGlobal(c->module, LLVMTypeOf(bytes), ".gstr");
		LLVMSetInitializer(storage, bytes);
		LLVMSetGlobalConstant(storage, 1);
		LLVMSetLinkage(storage, LLVMPrivateLinkage);
		LLVMSetUnnamedAddress(storage, LLVMGlobalUnnamedAddr);
		if (LLVMGetTypeKind(dst) == LLVMPointerTypeKind) return storage;
		if (dst_ast && dst_ast->kind == TYPE_SLICE) {
			LLVMValueRef len = LLVMConstInt(LLVMInt64TypeInContext(c->context), n->data.str_lit.len, 0);
			return LLVMConstNamedStruct(dst, (LLVMValueRef[]){storage, len}, 2);
		}
	}
	LLVMValueRef v = const_eval_expr(c, n, dst);
	if (!v) return NULL;

	// Integer literal -> FP destination (e.g. `f64 x = 5;`): the folder
	// emits i32 for int literals regardless of the destination kind.
	if (n->type == NODE_LITERAL && n->data_type &&
		n->data_type->kind != TYPE_F16 && n->data_type->kind != TYPE_BF16 &&
		n->data_type->kind != TYPE_F32 && n->data_type->kind != TYPE_F64 &&
		is_fp_kind(LLVMGetTypeKind(dst))) {
		double d = init_is_signed(c, n) ? (double)LLVMConstIntGetSExtValue(v)
										: (double)LLVMConstIntGetZExtValue(v);
		return LLVMConstReal(dst, d);
	}
	// FP -> FP width change (any of f16/bf16/f32 <-> f64): no
	// ConstFPTrunc/Ext in this API, so round-trip through the double value
	// and re-emit at `dst`.
	if (is_fp_kind(LLVMGetTypeKind(LLVMTypeOf(v))) &&
		is_fp_kind(LLVMGetTypeKind(dst)) && LLVMTypeOf(v) != dst)
		return LLVMConstReal(
			dst, LLVMConstRealGetDouble(v, &(LLVMBool){0}));

	if (n->line>0) c->source_line=n->line;
	wky_check_conversion(c, v, n->data_type, dst, dst_ast);
	if (LLVMGetTypeKind(dst)==LLVMPointerTypeKind && LLVMGetTypeKind(LLVMTypeOf(v))==LLVMIntegerTypeKind) {
		if (LLVMIsNull(v)) return LLVMConstNull(dst);
		still_error(STILL_E_TYPE,n,"global raw pointer integer initializers must be zero"); exit(1);
	}
	if (is_fp_kind(LLVMGetTypeKind(LLVMTypeOf(v))) && LLVMGetTypeKind(dst) == LLVMIntegerTypeKind) {
		double value = LLVMConstRealGetDouble(v, &(LLVMBool){0});
		unsigned long long integer = LLVMGetIntTypeWidth(dst) == 1 ? value != 0.0 :
			type_is_signed(c, dst_ast) ? (unsigned long long)(long long)value : (unsigned long long)value;
		return LLVMConstInt(dst, integer, 0);
	}
	v = const_int_as(c, v, dst, init_is_signed(c, n));
	return v;
}

static LLVMValueRef const_eval_expr(StillCompiler *c, ASTNode *n,
									LLVMTypeRef dst) {
	switch (n->type) {
	case NODE_LITERAL:
		if (n->data_type && (n->data_type->kind == TYPE_F16 ||
							 n->data_type->kind == TYPE_BF16 ||
							 n->data_type->kind == TYPE_F32 ||
							 n->data_type->kind == TYPE_F64))
			return LLVMConstReal(get_llvm_type(c, n->data_type),
								 (double)n->data.literal.f_val);
		// Match codegen_expr: emit at the literal's own typed width with
		// i64_val authoritative; const_int_as re-homes to `dst` after.
		{
			unsigned lit_w = 32;
			if (n->data_type && (n->data_type->kind == TYPE_I64 ||
								 n->data_type->kind == TYPE_U64))
				lit_w = 64;
			return LLVMConstInt(
				LLVMIntTypeInContext(c->context, lit_w),
				(unsigned long long)n->data.literal.i64_val,
				n->data_type ? type_is_signed(c, n->data_type) : 0);
		}
	case NODE_VAR_REF: {
		Scope *sv = scope_find(c, n->data.var_ref.name);
		if (!sv || !sv->node || sv->node->type != NODE_VAR_DECL ||
			!sv->node->data.var_decl.is_const)
			return NULL;
		return const_eval_expr(c, sv->node->data.var_decl.init, dst);
	}
	case NODE_BINARY_OP: {
		LLVMValueRef integer=wky_comptime_eval(c,n,0,NULL);
		if (integer) return integer;
		// Fold manually: LLVM 21's C API has no ConstBinOp/Mul/Div family.
		// GetSExtValue/GetZExtValue already return the value carried to
		// 64 bits with the right sign, so operands fold directly; the mask
		// below re-homes the result to the wider operand's width.
		LLVMValueRef l = const_eval_expr(c, n->data.bin_op.left, NULL);
		LLVMValueRef r = const_eval_expr(c, n->data.bin_op.right, NULL);
		if (!l || !r)
			return NULL;
		if (is_fp_kind(LLVMGetTypeKind(LLVMTypeOf(l))) || is_fp_kind(LLVMGetTypeKind(LLVMTypeOf(r)))) {
			int op=n->data.bin_op.op;
			// IRBuilder folds constant FP operations with target precision,
			// preserving intermediate rounding and signed zero.
			LLVMTypeRef type=is_fp_kind(LLVMGetTypeKind(LLVMTypeOf(l))) ? LLVMTypeOf(l) : LLVMTypeOf(r);
			if (is_fp_kind(LLVMGetTypeKind(LLVMTypeOf(l))) && is_fp_kind(LLVMGetTypeKind(LLVMTypeOf(r)))) {
				if (LLVMGetTypeKind(LLVMTypeOf(l))==LLVMDoubleTypeKind || LLVMGetTypeKind(LLVMTypeOf(r))==LLVMDoubleTypeKind) type=LLVMDoubleTypeInContext(c->context);
				else if (LLVMTypeOf(l)!=LLVMTypeOf(r)) type=LLVMFloatTypeInContext(c->context);
			}
			l=coerce_value(c,l,n->data.bin_op.left->data_type,type,n->data_type);
			r=coerce_value(c,r,n->data.bin_op.right->data_type,type,n->data_type);
			if (n->data.bin_op.unary_negation) return LLVMBuildFNeg(c->builder,r,"constant_negate");
			switch(op) {
			case TOK_PLUS: return LLVMBuildFAdd(c->builder,l,r,"");
			case TOK_MINUS: return LLVMBuildFSub(c->builder,l,r,"");
			case TOK_STAR: return LLVMBuildFMul(c->builder,l,r,"");
			case TOK_SLASH: return LLVMBuildFDiv(c->builder,l,r,"");
			case TOK_ISEQ: return LLVMBuildFCmp(c->builder,LLVMRealOEQ,l,r,"");
			case TOK_NOTEQ: return LLVMBuildFCmp(c->builder,LLVMRealUNE,l,r,"");
			case TOK_LANGLE: return LLVMBuildFCmp(c->builder,LLVMRealOLT,l,r,"");
			case TOK_RANGLE: return LLVMBuildFCmp(c->builder,LLVMRealOGT,l,r,"");
			case TOK_LEQ: return LLVMBuildFCmp(c->builder,LLVMRealOLE,l,r,"");
			case TOK_REQ: return LLVMBuildFCmp(c->builder,LLVMRealOGE,l,r,"");
			default: return NULL;
			}
		}
		if (LLVMGetTypeKind(LLVMTypeOf(l)) != LLVMIntegerTypeKind || LLVMGetTypeKind(LLVMTypeOf(r)) != LLVMIntegerTypeKind) return NULL;
		int l_s = init_is_signed(c, n->data.bin_op.left);
		int r_s = init_is_signed(c, n->data.bin_op.right);
		unsigned lw=LLVMGetIntTypeWidth(LLVMTypeOf(l)), rw0=LLVMGetIntTypeWidth(LLVMTypeOf(r));
		unsigned long long a =
			l_s ? (unsigned long long)LLVMConstIntGetSExtValue(l)
				: LLVMConstIntGetZExtValue(l);
		unsigned long long b =
			r_s ? (unsigned long long)LLVMConstIntGetSExtValue(r)
				: LLVMConstIntGetZExtValue(r);
		if (l_s && !r_s && rw0>=lw) l_s=0;
		else if (!l_s && r_s && lw>=rw0) r_s=0;
		unsigned w = LLVMGetIntTypeWidth(LLVMTypeOf(l));
		unsigned rw = LLVMGetIntTypeWidth(LLVMTypeOf(r));
		if (rw > w)
			w = rw;
		unsigned long long res;
		if (!fold_int_binop(n->data.bin_op.op, a, b, l_s, r_s, w, &res))
			return NULL;
		res &= (w >= 64) ? ~0ULL : ((1ULL << w) - 1ULL);
		int op=n->data.bin_op.op;
		if (op==TOK_ISEQ || op==TOK_NOTEQ || op==TOK_LANGLE || op==TOK_RANGLE || op==TOK_LEQ || op==TOK_REQ) w=1;
		return LLVMConstInt(LLVMIntTypeInContext(c->context, w), res,
							l_s || r_s);
	}
	case NODE_STRUCT_LITERAL: {
		wky_literal_context(c,n,n->data_type);
		Type *actual=wky_resolve_type(c,n->data_type);
		LLVMTypeRef s_type =
			get_llvm_type(c, n->data_type ? n->data_type : NULL);
		if (!s_type)
			return NULL;
		if (LLVMGetTypeKind(s_type) == LLVMArrayTypeKind) {
			LLVMTypeRef elem_t = LLVMGetElementType(s_type);
			unsigned len = LLVMGetArrayLength(s_type);
			LLVMValueRef *elems =
				arena_alloc(c->arena, sizeof(LLVMValueRef) * (len ? len : 1));
			unsigned i = 0;
			for (StructInitItem *it = n->data.struct_lit.items; it;
				 i++, it = it->next) {
				if (i>=len) { still_error(STILL_E_ARITY,n,"too many elements in array initializer"); exit(1); }
				if (it->field_name || it->spread_from) { still_error(STILL_E_ARGS,n,"array initializers require positional elements"); exit(1); }
				wky_literal_context(c,it->value,actual->inner);
				elems[i] = const_eval_global_init(c, it->value, elem_t, actual->inner);
				if (!elems[i]) return NULL;
			}
			for (; i < len; i++)
				elems[i] = LLVMConstNull(elem_t);
			return LLVMConstArray(elem_t, elems, len);
		}
		if (LLVMGetTypeKind(s_type) != LLVMStructTypeKind)
			return NULL;
		unsigned fc = LLVMCountStructElementTypes(s_type);
		LLVMValueRef *fields =
			arena_alloc(c->arena, sizeof(LLVMValueRef) * (fc ? fc : 1));
		StructDef *sd=find_struct_def_pub(c,s_type);
		LiteralPlan plan=wky_literal_plan(c,n,s_type);
		for (unsigned i=0; i<fc; ++i) {
			fields[i]=sd && !plan.spread && !plan.provided[i] && sd->fields[i].default_expr ? const_eval_global_init(c,sd->fields[i].default_expr,
				LLVMStructGetTypeAtIndex(s_type,i),sd->fields[i].ast_type) : LLVMConstNull(LLVMStructGetTypeAtIndex(s_type,i));
			if (!fields[i]) return NULL;
		}
		for (StructInitItem *it=n->data.struct_lit.items; it; it=it->next) {
			if (!it->spread_from) continue;
			LLVMValueRef base=const_eval_expr(c,it->spread_from,s_type);
			if (!base || LLVMTypeOf(base)!=s_type) return NULL;
			for (unsigned i=0; i<fc; ++i) fields[i]=LLVMBuildExtractValue(c->builder,base,i,"");
		}
		unsigned at=0;
		for (StructInitItem *it=n->data.struct_lit.items; it; it=it->next,++at) {
			if (it->spread_from) continue;
			unsigned i=plan.indices[at];
			wky_literal_context(c,it->value,sd ? sd->fields[i].ast_type : NULL);
			fields[i]=const_eval_global_init(c,it->value,LLVMStructGetTypeAtIndex(s_type,i),sd ? sd->fields[i].ast_type : NULL);
			if (!fields[i]) return NULL;
		}
		return LLVMConstNamedStruct(s_type, fields, fc);
	}
	case NODE_CALL: {
		// Comptime (IDEAS 2.1): a call the tree-walking evaluator can run
		// (pure fn over integer constants) folds right here -- no IR is
		// generated for the callee when every use folds away.
		LLVMValueRef folded = wky_comptime_eval(c, n, 0, NULL);
		if (folded)
			return folded;
		return NULL;
	}
	case NODE_CAST: {
		LLVMValueRef value=const_eval_expr(c,n->data.cast.val,NULL);
		return value ? coerce_value(c,value,wky_expr_type(c,n->data.cast.val),get_llvm_type(c,n->data_type),n->data_type) : NULL;
	}
	case NODE_TERNARY: return wky_comptime_eval(c,n,0,NULL);
	case NODE_MEMBER_ACCESS: {
		if (n->data.member_access.object->type == NODE_VAR_REF) {
			char mangled[256];
			snprintf(mangled, sizeof(mangled), "%s__%s",
					 n->data.member_access.object->data.var_ref.name,
					 n->data.member_access.member);
			Scope *asv = scope_find(c, mangled);
			if (asv && asv->node && asv->node->type == NODE_VAR_DECL &&
				asv->node->data.var_decl.is_const)
				return const_eval_expr(c, asv->node->data.var_decl.init, dst);
		}
		return NULL;
	}
	default:
		return NULL;
	}
}

// --- end constant initializer helpers ------------------------------------

// Compile-time integer fold for case labels: literals, consts (enum members
// are consts), and const arithmetic. Sign comes from the expression itself.
int const_eval_i64(StillCompiler *c, ASTNode *n, long long *out) {
	if (!global_init_is_constant(c, n))
		return 0;
	LLVMValueRef v = const_eval_expr(c, n, NULL);
	if (!v || LLVMGetTypeKind(LLVMTypeOf(v)) != LLVMIntegerTypeKind)
		return 0;
	if (LLVMIsConstant(v) &&
		init_is_signed(c, n))
		*out = LLVMConstIntGetSExtValue(v);
	else
		*out = (long long)LLVMConstIntGetZExtValue(v);
	return 1;
}
