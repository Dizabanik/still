#include "backend/internal.h"

static LLVMValueRef codegen_expr_inner(StillCompiler *c, ASTNode *n);

LLVMValueRef codegen_expr(StillCompiler *c,ASTNode *n) {
	if (n) still_di_set_location(c,n->line);
	LLVMValueRef result=codegen_expr_inner(c,n);
	if (n) still_di_set_location(c,n->line);
	return result;
}

static LLVMValueRef codegen_expr_inner(StillCompiler *c, ASTNode *n) {
	if (!n)
		return LLVMConstInt(LLVMInt32TypeInContext(c->context), 0, 0);

	switch (n->type) {

	case NODE_LITERAL: {
		if (n->data_type && (n->data_type->kind == TYPE_F16 ||
							 n->data_type->kind == TYPE_BF16 ||
							 n->data_type->kind == TYPE_F32 ||
							 n->data_type->kind == TYPE_F64))
			return LLVMConstReal(get_llvm_type(c, n->data_type),
								 (double)n->data.literal.f_val);
		// Integer literals emit at their parser-assigned width (i32/u32/
		// i64/u64); coerce_value widens/truncates where context demands
		// another width. i64_val is authoritative -- it holds values an
		// int cannot (u64 constants, -2147483648, comptime folds).
		unsigned lit_w = 32;
		int lit_s = 1;
		if (n->data_type) {
			lit_s = type_is_signed(c, n->data_type);
			switch (n->data_type->kind) {
			case TYPE_I64: case TYPE_U64: lit_w = 64; break;
			default: break;
			}
		}
		return LLVMConstInt(LLVMIntTypeInContext(c->context, lit_w),
							(unsigned long long)n->data.literal.i64_val,
							lit_s);
	}

	case NODE_BLOCK: {
		codegen_stmt(c, n);
		return LLVMConstInt(LLVMInt32TypeInContext(c->context), 0, 0);
	}

	case NODE_SIZEOF: {
		LLVMTypeRef measured = NULL;
		if (n->data.size_of.type_val)
			measured = get_llvm_type(c, n->data.size_of.type_val);
		else if (n->data.size_of.value) {
            Type *type = wky_expr_type(c,n->data.size_of.value);
			if (type) measured = get_llvm_type(c,type);
        }

		if (measured && LLVMTypeIsSized(measured)) {
            if (n->data.size_of.measure_alignment) {
                unsigned align = LLVMABIAlignmentOfType(c->target_data, measured);
                if (LLVMGetTypeKind(measured) == LLVMStructTypeKind) {
                    StructDef *structure = find_struct_def_pub(c, measured);
                    if (structure) align = wky_struct_alignment(c, structure);
                }
                return LLVMConstInt(LLVMInt32TypeInContext(c->context), align, 0);
            }
            if (n->data.size_of.layout_field) {
                StructDef *structure = find_struct_def_pub(c,measured);
                if (!structure) {
                    still_error(STILL_E_TYPE,n,"offsetof requires a named struct"); exit(1);
                }
                int index = get_field_index(c,measured,n->data.size_of.layout_field);
                if (!wky_member_visible(structure->fields[index].declaration,n->module_name)) {
                    still_error(STILL_E_SCOPE,n,"private field in offsetof"); exit(1);
                }
                uint64_t offset = structure->declaration->data.struct_decl.is_c_union ? 0 :
                    LLVMOffsetOfElement(c->target_data,measured,structure->fields[index].llvm_index);
                return LLVMConstInt(LLVMInt32TypeInContext(c->context),offset,0);
            }
			LLVMValueRef size = LLVMSizeOf(measured);
			return LLVMBuildTruncOrBitCast(c->builder, size,
										   LLVMInt32TypeInContext(c->context),
										   "sizeof_cast");
		}
		still_error(STILL_E_TYPE, n, "sizeof: cannot determine type");
		exit(1);
	}

	case NODE_STRING_LIT: {
		// str = {ptr,len} view (IDEAS 3). The constant global keeps the
		// trailing NUL so decaying to char* at C boundaries stays valid;
		// the view's len excludes it. Both fields are constants, so a
		// literal costs nothing at runtime -- same as C, plus O(1) length.
		LLVMContextRef ctx = c->context;
		Type u8t = {0};
		u8t.kind = TYPE_U8;
		size_t slen = n->data.str_lit.len;
		static int str_lit_counter = 0;
		char gname[32];
		snprintf(gname, sizeof(gname), ".strlit.%d", str_lit_counter++);
		LLVMValueRef cstr_init = LLVMConstStringInContext(c->context,
			n->data.str_lit.s_val, (unsigned)slen, 0);
		LLVMTypeRef arr_t = LLVMTypeOf(cstr_init);
		LLVMValueRef global = LLVMAddGlobal(c->module, arr_t, gname);
		LLVMSetGlobalConstant(global, 1);
		LLVMSetLinkage(global, LLVMPrivateLinkage);
		LLVMSetUnnamedAddress(global, LLVMGlobalUnnamedAddr);
		LLVMSetInitializer(global, cstr_init);
		LLVMValueRef data = LLVMBuildGEP2(
			c->builder, arr_t, global,
			(LLVMValueRef[]){LLVMConstInt(LLVMInt64TypeInContext(ctx), 0, 0),
							 LLVMConstInt(LLVMInt32TypeInContext(ctx), 0, 0)},
			2, "str_data");
		Type slice_t = {0};
		slice_t.kind = TYPE_SLICE;
		slice_t.inner = &u8t;
		LLVMTypeRef view_t = get_llvm_type(c, &slice_t);
		LLVMValueRef view = LLVMGetUndef(view_t);
		view = LLVMBuildInsertValue(c->builder, view, data, 0,
									"str_ins_data");
		view = LLVMBuildInsertValue(
			c->builder, view,
			LLVMConstInt(LLVMInt64TypeInContext(ctx),
						 (unsigned long long)slen, 0),
			1, "str_ins_len");
		return view;
	}

	case NODE_MATCH: {
		Type *res_type = n->data_type;
		if (!res_type && n->data.match_stmt.arms && n->data.match_stmt.arms->data.match_arm.body) {
			res_type = n->data.match_stmt.arms->data.match_arm.body->data_type;
		}
		if (!res_type) {
			res_type = arena_alloc(c->arena, sizeof(Type));
			res_type->kind = TYPE_I64;
		}
		LLVMTypeRef llvm_res_type = get_llvm_type(c, res_type);
		LLVMValueRef res_slot = create_entry_block_alloca(c, llvm_res_type, "match_res_slot");
		codegen_match(c, n, res_slot, llvm_res_type);
		return LLVMBuildLoad2(c->builder, llvm_res_type, res_slot, "match_res");
	}

	case NODE_SLICE_INDEX: return wky_codegen_slice(c, n);

	case NODE_VAR_REF:
	case NODE_MEMBER_ACCESS:
	case NODE_INDEX: {
		// Operator-provided indexing (IDEAS 1.2): a struct with an impl
		// `self_index` method turns `base[i]` into that call. Arrays,
		// slices, and pointers never hit this -- their types aren't
		// TYPE_STRUCT, so the check is one registry probe for everything
		// else.
		if (n->type == NODE_INDEX) {
			Type *bt = index_base_struct_type(
				c, n->data.index.object);
			if (bt && impl_has_method(c, bt->name, "self_index")) {
				return codegen_index_overload(c, n);
			}
		}
		return value_of_lvalue(c, n);
	}

	case NODE_DEREF:
	case NODE_AMP:
		return value_of_lvalue(c, n);

	case NODE_CALL: return wky_codegen_call(c, n);

	case NODE_STRUCT_LITERAL: return wky_codegen_literal(c,n);

	case NODE_TERNARY: {
		// cond ? a : b -- both arms evaluate in their own block; a phi
		// merges the values. Same structure as short-circuit && / ||.
		LLVMValueRef func = c->current_func;
		LLVMValueRef cond =
			cond_to_bool(c, codegen_expr(c, n->data.ternary.cond));
		LLVMBasicBlockRef then_bb =
			wky_append_block(func, "tern_then");
		LLVMBasicBlockRef else_bb =
			wky_append_block(func, "tern_else");
		LLVMBasicBlockRef merge_bb =
			wky_append_block(func, "tern_merge");
		LLVMBuildCondBr(c->builder, cond, then_bb, else_bb);

		LLVMPositionBuilderAtEnd(c->builder, then_bb);
		LLVMValueRef tv = codegen_expr(c, n->data.ternary.then_expr);
		LLVMBasicBlockRef then_end = LLVMGetInsertBlock(c->builder);
		LLVMBuildBr(c->builder, merge_bb);

		LLVMPositionBuilderAtEnd(c->builder, else_bb);
		LLVMValueRef ev = codegen_expr(c, n->data.ternary.else_expr);
		LLVMBasicBlockRef else_end = LLVMGetInsertBlock(c->builder);
		LLVMBuildBr(c->builder, merge_bb);

		LLVMPositionBuilderAtEnd(c->builder, merge_bb);
		// Matching struct-typed arms (str views, slices) are fine: LLVM
		// phis carry first-class aggregates. Mismatched shapes stay an
		// error.
		int arms_ok = LLVMTypeOf(tv) == LLVMTypeOf(ev);
		if (!arms_ok) {
			still_error(STILL_E_TYPE, n, "ternary arms must be scalars of matching type");
			exit(1);
		}
		Type *left = wky_expr_type(c, n->data.ternary.then_expr);
		Type *right = wky_expr_type(c, n->data.ternary.else_expr);
		if ((left && left->kind == TYPE_CALLBACK) || (right && right->kind == TYPE_CALLBACK)) {
			if (!wky_types_same(left,right)) {
				still_error(STILL_E_TYPE,n,"callback branches require matching signatures");
				exit(1);
			}
			n->data_type = left;
		}
		if ((left && left->borrowed) || (right && right->borrowed)) {
			if (!left || !right || !left->borrowed || !right->borrowed || !wky_types_same(left, right)) {
				still_error(STILL_E_TYPE, n, "both branches must borrow the same pointee type");
				exit(1);
			}
		}
		LLVMValueRef phi =
			LLVMBuildPhi(c->builder, LLVMTypeOf(tv), "tern_val");
		LLVMAddIncoming(phi, (LLVMValueRef[]){tv, ev},
						(LLVMBasicBlockRef[]){then_end, else_end}, 2);
		return phi;
	}

	case NODE_BINARY_OP: {
		LLVMValueRef managed=wky_memory_binary(c,n);
		if (managed) return managed;
		// Short-circuit logical ops need custom control flow -- the RHS
		// must not be evaluated unless the LHS demands it.
		if (n->data.bin_op.op == TOK_ANDAND || n->data.bin_op.op == TOK_OROR)
			return codegen_short_circuit(c, n);
		rehome_wide_literal(c, n);
		if (n->data.bin_op.unary_negation) {
			LLVMValueRef operand = codegen_expr(c, n->data.bin_op.right);
			if (is_fp_kind(LLVMGetTypeKind(LLVMTypeOf(operand)))) {
				LLVMValueRef value = LLVMBuildFNeg(c->builder, operand, "negate");
				set_fast_math(c, value);
				return value;
			}
			return build_binop(c, n, codegen_expr(c, n->data.bin_op.left), operand);
		}
		LLVMValueRef left = codegen_expr(c, n->data.bin_op.left);
		LLVMValueRef right = codegen_expr(c, n->data.bin_op.right);
		return build_binop(c, n, left, right);
	}

	case NODE_SET_POUR: {
		LLVMTypeRef ignored;
		LLVMValueRef set_ptr =
			get_address(c, n->data.set_pour.target, &ignored);
		LLVMValueRef val_to_add = codegen_expr(c, n->data.set_pour.value);

		// Set layout: { i32* buf, i64 len, i64 cap } -- must match
		// get_llvm_type's TYPE_SET case.
		LLVMContextRef ctx = c->context;
		LLVMTypeRef i32_ptr_t = LLVMPointerType(LLVMInt32TypeInContext(ctx), 0);
		LLVMTypeRef i64_t = LLVMInt64TypeInContext(ctx);
		LLVMTypeRef set_struct_t = LLVMStructTypeInContext(
			ctx, (LLVMTypeRef[]){i32_ptr_t, i64_t, i64_t}, 3, 0);

		LLVMValueRef buf_gep =
			LLVMBuildStructGEP2(c->builder, set_struct_t, set_ptr, 0, "buf_p");
		LLVMValueRef cnt_gep =
			LLVMBuildStructGEP2(c->builder, set_struct_t, set_ptr, 1, "cnt_p");
		LLVMValueRef cap_gep =
			LLVMBuildStructGEP2(c->builder, set_struct_t, set_ptr, 2, "cap_p");

		LLVMValueRef cur_cnt =
			LLVMBuildLoad2(c->builder, i64_t, cnt_gep, "cur_cnt");
		LLVMValueRef cur_cap =
			LLVMBuildLoad2(c->builder, i64_t, cap_gep, "cur_cap");

		LLVMValueRef is_full =
			LLVMBuildICmp(c->builder, LLVMIntUGE, cur_cnt, cur_cap, "is_full");

		LLVMBasicBlockRef grow_bb =
			wky_append_block(c->current_func, "set_grow");
		LLVMBasicBlockRef append_bb =
			wky_append_block(c->current_func, "set_append");

		LLVMValueRef br =
			LLVMBuildCondBr(c->builder, is_full, grow_bb, append_bb);
		set_branch_weights(c, br, 1, 99); // growth is rare

		// --- GROW BLOCK (Realloc) ---
		LLVMPositionBuilderAtEnd(c->builder, grow_bb);
		LLVMValueRef new_cap = LLVMBuildMul(
			c->builder, cur_cap, LLVMConstInt(i64_t, 2, 0), "new_cap");
		LLVMValueRef new_bytes = LLVMBuildMul(
			c->builder, new_cap, LLVMConstInt(i64_t, 4, 0), "new_bytes");
		LLVMValueRef old_buf =
			LLVMBuildLoad2(c->builder, i32_ptr_t, buf_gep, "old_buf");
		LLVMValueRef new_mem = LLVMBuildCall2(
			c->builder, c->realloc_type, c->realloc_fn,
			(LLVMValueRef[]){LLVMBuildPointerCast(
								 c->builder, old_buf,
								 LLVMPointerType(LLVMInt8TypeInContext(ctx), 0),
								 "void_ptr"),
							 new_bytes},
			2, "new_mem");
		LLVMBuildStore(c->builder,
					   LLVMBuildPointerCast(c->builder, new_mem, i32_ptr_t,
											"new_buf_cast"),
					   buf_gep);
		LLVMBuildStore(c->builder, new_cap, cap_gep);
		LLVMBuildBr(c->builder, append_bb);

		// --- APPEND BLOCK ---
		LLVMPositionBuilderAtEnd(c->builder, append_bb);
		LLVMValueRef final_buf =
			LLVMBuildLoad2(c->builder, i32_ptr_t, buf_gep, "final_buf");
		LLVMValueRef slot =
			LLVMBuildGEP2(c->builder, LLVMInt32TypeInContext(ctx), final_buf,
						  &cur_cnt, 1, "slot");
		LLVMBuildStore(c->builder, val_to_add, slot);
		LLVMValueRef next_cnt = LLVMBuildNUWAdd(
			c->builder, cur_cnt, LLVMConstInt(i64_t, 1, 0), "next_cnt");
		LLVMBuildStore(c->builder, next_cnt, cnt_gep);

		return val_to_add;
	}

	case NODE_SET_LITERAL: {
		LLVMTypeRef set_t = get_llvm_type(c, n->data_type);
		LLVMContextRef ctx = c->context;
		LLVMValueRef set_alloca =
			create_entry_block_alloca(c, set_t, "set_tmp");

		int count = 0;
		for (ASTNode *cur = n->data.set_lit.items; cur; cur = cur->next)
			count++;

		LLVMValueRef size = LLVMConstInt(LLVMInt64TypeInContext(ctx),
										 count > 0 ? count * 4 : 4, 0);
		LLVMValueRef buf_void = LLVMBuildCall2(
			c->builder, c->malloc_type, c->malloc_fn, &size, 1, "malloc");
		LLVMValueRef buf = LLVMBuildPointerCast(
			c->builder, buf_void,
			LLVMPointerType(LLVMInt32TypeInContext(ctx), 0), "buf_cast");

		int idx = 0;
		for (ASTNode *cur = n->data.set_lit.items; cur;
			 cur = cur->next, idx++) {
			LLVMValueRef val = codegen_expr(c, cur);
			val = coerce_value(c, val, cur->data_type,
							   LLVMInt32TypeInContext(ctx), NULL);
			LLVMValueRef gep =
				LLVMBuildGEP2(c->builder, LLVMInt32TypeInContext(ctx), buf,
							  (LLVMValueRef[]){LLVMConstInt(
								  LLVMInt64TypeInContext(ctx), idx, 0)},
							  1, "ptr");
			LLVMValueRef store = LLVMBuildStore(c->builder, val, gep);
			attach_tbaa(c, store, LLVMInt32TypeInContext(ctx));
		}

		LLVMBuildStore(
			c->builder, buf,
			LLVMBuildStructGEP2(c->builder, set_t, set_alloca, 0, ""));
		LLVMBuildStore(
			c->builder, LLVMConstInt(LLVMInt64TypeInContext(ctx), count, 0),
			LLVMBuildStructGEP2(c->builder, set_t, set_alloca, 1, ""));
		LLVMBuildStore(
			c->builder,
			LLVMConstInt(LLVMInt64TypeInContext(ctx), count > 0 ? count : 1, 0),
			LLVMBuildStructGEP2(c->builder, set_t, set_alloca, 2, ""));
		LLVMValueRef set_load =
			LLVMBuildLoad2(c->builder, set_t, set_alloca, "set_load");
		attach_tbaa(c, set_load, set_t);
		return set_load;
	}


	case NODE_SEND: case NODE_RECV:
		return wky_channel_operation(c,n);

	case NODE_SIP: return wky_coro_sip(c,n);

	case NODE_CAST: {
		Type *source=wky_expr_type(c,n->data.cast.val), *destination=wky_resolve_type(c,n->data_type);
		if ((source && (source->kind==TYPE_PTR || source->kind==TYPE_AMP)) ||
		    (destination && (destination->kind==TYPE_PTR || destination->kind==TYPE_AMP)))
			wky_require_unsafe(c,n,"raw pointer cast");
		LLVMValueRef val = codegen_expr(c, n->data.cast.val);
		// Bare variable refs carry no parser-side type; resolve from their
		// declaration so sign-aware casts (sitofp vs uitofp) pick right.
		if (!n->data.cast.val->data_type &&
			n->data.cast.val->type == NODE_VAR_REF) {
			Scope *sv =
				scope_find(c, n->data.cast.val->data.var_ref.name);
			if (sv && sv->node && sv->node->data_type)
				n->data.cast.val->data_type = sv->node->data_type;
		}
		LLVMTypeRef dest_type = get_llvm_type(c, n->data_type);
		return coerce_value(c, val, n->data.cast.val->data_type, dest_type,
							n->data_type);
	}

	case NODE_BREW:
		return codegen_brew(c, n);

	case NODE_ASM: {
		wky_require_unsafe(c,n,"inline assembly");
		// Inline asm as a side-effecting barrier expression. No operand
		// plumbing in v1: the template runs verbatim (AT&T dialect).
		LLVMTypeRef asm_t = LLVMFunctionType(
			LLVMVoidTypeInContext(c->context), NULL, 0, 0);
		const char *cons =
			n->data.asm_block.constraints ? n->data.asm_block.constraints : "";
		LLVMValueRef asm_val = LLVMGetInlineAsm(
			asm_t, n->data.asm_block.asm_template,
			strlen(n->data.asm_block.asm_template), cons, strlen(cons),
			/*hasSideEffects*/ 1, /*isAlignStack*/ 0,
			LLVMInlineAsmDialectATT, /*CanThrow*/ 0);
		LLVMBuildCall2(c->builder, asm_t, asm_val, NULL, 0, "");
		return LLVMConstNull(LLVMInt32TypeInContext(c->context));
	}

	default:
		break;
	}

	still_diag_error_at(STILL_E_SEMANTIC, c->source_filename ? c->source_filename
													   : "<wky>",
				   NULL, n && n->line > 0 ? n->line : 0,
				   "unknown AST node type %d in codegen_expr", // internal
				   n->type);
	exit(1);
}
