#include "backend/internal.h"

void wky_codegen_while(StillCompiler *c, ASTNode *n) {
		LLVMBasicBlockRef cond_bb =
			wky_append_block(c->current_func, "while_cond");
		LLVMBasicBlockRef body_bb =
			wky_append_block(c->current_func, "while_body");
		LLVMBasicBlockRef exit_bb =
			wky_append_block(c->current_func, "while_exit");
		LoopMemory memory = {.entry_scope = c->scope_stack, .parent = c->loop_memory};
		int preserve = wky_loop_preserves_storage(c, n->data.while_stmt.cond, n->data.while_stmt.body, NULL);
		memory.preheader_branch = LLVMBuildBr(c->builder, cond_bb);
		c->loop_memory = preserve ? &memory : NULL;
		LLVMPositionBuilderAtEnd(c->builder, cond_bb);
		LLVMValueRef cond_val =
			cond_to_bool(c, codegen_expr(c, n->data.while_stmt.cond));
		LLVMValueRef br =
			LLVMBuildCondBr(c->builder, cond_val, body_bb, exit_bb);
		set_branch_weights(c, br, 64, 1); // loops iterate more often than not
		LLVMPositionBuilderAtEnd(c->builder, body_bb);

		struct LoopTargets targets = {exit_bb, cond_bb, c->defer_stack, c->loop_stack};
		c->loop_stack = &targets;
		wky_scoped_statement(c, n->data.while_stmt.body);
		c->loop_stack = targets.next;

		if (!LLVMGetBasicBlockTerminator(LLVMGetInsertBlock(c->builder)))
			LLVMBuildBr(c->builder, cond_bb);
		LLVMPositionBuilderAtEnd(c->builder, exit_bb);
		c->loop_memory = memory.parent;
		return;
	}

void wky_codegen_for(StillCompiler *c, ASTNode *n) {
		Scope *for_scope = c->scope_stack;
		DeferFrame *for_defers = c->defer_stack;
		// for init; cond; step { body }
		// Lowered as its own block structure so `continue` lands on the
		// step (not the condition) and per-iteration allocas stay scoped.
		for (ASTNode *init=n->data.for_stmt.init; init; init=init->next) codegen_stmt(c,init);

		LLVMBasicBlockRef cond_bb =
			wky_append_block(c->current_func, "for_cond");
		LLVMBasicBlockRef body_bb =
			wky_append_block(c->current_func, "for_body");
		LLVMBasicBlockRef step_bb =
			wky_append_block(c->current_func, "for_step");
		LLVMBasicBlockRef exit_bb =
			wky_append_block(c->current_func, "for_exit");

		LoopMemory memory = {.entry_scope = c->scope_stack, .parent = c->loop_memory};
		int preserve = wky_loop_preserves_storage(c, n->data.for_stmt.cond,
			n->data.for_stmt.body, n->data.for_stmt.step);
		memory.preheader_branch = LLVMBuildBr(c->builder, cond_bb);
		c->loop_memory = preserve ? &memory : NULL;
		LLVMPositionBuilderAtEnd(c->builder, cond_bb);
		if (n->data.for_stmt.cond) {
			LLVMValueRef cond_val =
				cond_to_bool(c, codegen_expr(c, n->data.for_stmt.cond));
			LLVMValueRef br =
				LLVMBuildCondBr(c->builder, cond_val, body_bb, exit_bb);
			set_branch_weights(c, br, 64, 1);
		} else {
			LLVMBuildBr(c->builder, body_bb); // `for (;;)` = infinite
		}

		LLVMPositionBuilderAtEnd(c->builder, body_bb);
		struct LoopTargets targets = {exit_bb, step_bb, c->defer_stack, c->loop_stack};
		c->loop_stack = &targets;

		struct LoopRange lr = {0};
		int has_lr = 0;
		if (n->data.for_stmt.cond && n->data.for_stmt.cond->type == NODE_BINARY_OP) {
			ASTNode *left = n->data.for_stmt.cond->data.bin_op.left;
			ASTNode *right = n->data.for_stmt.cond->data.bin_op.right;
			int op = n->data.for_stmt.cond->data.bin_op.op;
			if (left && left->type == NODE_VAR_REF && right && right->type == NODE_LITERAL) {
				if (op == TOK_LANGLE || op == TOK_LEQ) {
					lr.var_name = left->data.var_ref.name;
					lr.upper_bound = right->data.literal.i64_val;
					lr.is_inclusive = (op == TOK_LEQ);
					lr.parent = c->loop_ranges;
					c->loop_ranges = &lr;
					has_lr = 1;
				}
			}
		}

		wky_scoped_statement(c, n->data.for_stmt.body);

		if (has_lr)
			c->loop_ranges = lr.parent;

		c->loop_stack = targets.next;

		if (!LLVMGetBasicBlockTerminator(LLVMGetInsertBlock(c->builder)))
			LLVMBuildBr(c->builder, step_bb);
		LLVMPositionBuilderAtEnd(c->builder, step_bb);
		if (n->data.for_stmt.step)
			codegen_stmt(c, n->data.for_stmt.step);
		LLVMBuildBr(c->builder, cond_bb);
		LLVMPositionBuilderAtEnd(c->builder, exit_bb);
		c->loop_memory = memory.parent;
		for (DeferFrame *d = c->defer_stack; d && d != for_defers; d = d->next)
			run_defer_frame(c, d);
		c->defer_stack = for_defers;
		c->scope_stack = for_scope;
		return;
	}

void wky_codegen_batch(StillCompiler *c, ASTNode *n) {
		ASTNode *coll = n->data.batch.collection;
		LLVMContextRef ctx = c->context;
		LLVMTypeRef i64_t = LLVMInt64TypeInContext(ctx);

		LLVMValueRef data_ptr = NULL, len = NULL;
		LLVMTypeRef elem_t = NULL;
		Type *elem_ast = NULL;

		if (coll->type == NODE_VAR_REF) {
			Scope *s_coll = scope_find(c, coll->data.var_ref.name);
			if (!s_coll) {
				const char *cands[33];
				int nc = 0;
				for (Scope *cur = c->scope_stack; cur && nc < 32; cur = cur->next)
					cands[nc++] = cur->name;
				cands[nc] = NULL;
				const char *alt = still_diag_closest(coll->data.var_ref.name, cands);
				if (alt)
					still_diag_help("a variable with a similar name exists: `%s`",
							   get_var_path(c, alt));
				still_error_named(STILL_E_UNDEF, n, coll->data.var_ref.name,
					  "cannot find variable `%s` in this scope",
					  get_var_path(c, coll->data.var_ref.name));
				exit(1);
			}

			Type *coll_ast =
				(s_coll->node) ? s_coll->node->data_type : NULL;
			int is_array = (coll_ast && coll_ast->kind == TYPE_ARRAY);
			int is_slice = (coll_ast && coll_ast->kind == TYPE_SLICE);
			if (is_slice) {
				LLVMTypeRef slice_t = get_llvm_type(c, coll_ast);
				elem_t = get_llvm_type(c, coll_ast->inner);
				elem_ast = coll_ast->inner;
				LLVMTypeRef ptr_t = LLVMPointerType(elem_t, 0);
				LLVMValueRef len_ptr2 = LLVMBuildStructGEP2(
					c->builder, slice_t, s_coll->val, 1, "len_ptr");
				len = LLVMBuildLoad2(c->builder, i64_t, len_ptr2, "len");
				attach_tbaa(c, len, i64_t);
				LLVMValueRef data_pp = LLVMBuildStructGEP2(
					c->builder, slice_t, s_coll->val, 0, "buf_ptr");
				data_ptr =
					LLVMBuildLoad2(c->builder, ptr_t, data_pp, "buf");
				attach_tbaa(c, data_ptr, ptr_t);
			} else if (is_array) {
				LLVMTypeRef arr_t = s_coll->type;
				unsigned alen = LLVMGetArrayLength(arr_t);
				elem_t = LLVMGetElementType(arr_t);
				elem_ast = coll_ast ? coll_ast->inner : NULL;
				data_ptr = s_coll->val;
				len = LLVMConstInt(i64_t, alen, 0);
			} else {
				LLVMTypeRef i32_ptr_t =
					LLVMPointerType(LLVMInt32TypeInContext(ctx), 0);
				LLVMValueRef set_ptr = s_coll->val;
				LLVMValueRef len_ptr = LLVMBuildStructGEP2(c->builder, s_coll->type,
														   set_ptr, 1, "len_ptr");
				len = LLVMBuildLoad2(c->builder, i64_t, len_ptr, "len");
				attach_tbaa(c, len, i64_t);
				LLVMValueRef data_ptr_ptr = LLVMBuildStructGEP2(
					c->builder, s_coll->type, set_ptr, 0, "buf_ptr");
				data_ptr =
					LLVMBuildLoad2(c->builder, i32_ptr_t, data_ptr_ptr, "buf");
				attach_tbaa(c, data_ptr, i32_ptr_t);
				elem_t = LLVMInt32TypeInContext(ctx);
			}
		} else {
			LLVMValueRef coll_val = codegen_expr(c, coll);
			LLVMTypeRef cty = LLVMTypeOf(coll_val);
			if (LLVMGetTypeKind(cty) == LLVMStructTypeKind) {
				data_ptr = LLVMBuildExtractValue(c->builder, coll_val, 0, "batch_coll_buf");
				len = LLVMBuildExtractValue(c->builder, coll_val, 1, "batch_coll_len");
				if (coll->data_type && coll->data_type->inner) {
					elem_ast = coll->data_type->inner;
					elem_t = get_llvm_type(c, elem_ast);
				} else {
					elem_t = LLVMGetElementType(LLVMTypeOf(data_ptr));
				}
			} else {
				still_error(STILL_E_ARGS, n, "batch requires a slice, array, or collection");
				exit(1);
			}
		}

		if (!elem_ast) {
			elem_ast = arena_alloc(c->arena, sizeof(Type));
			elem_ast->kind = TYPE_I32;
		}
		if (!elem_t)
			elem_t = LLVMInt32TypeInContext(ctx);

		LLVMBasicBlockRef prev_bb = LLVMGetInsertBlock(c->builder);
		LLVMBasicBlockRef loop_bb =
			wky_append_block(c->current_func, "batch_loop");
		LLVMBasicBlockRef body_bb =
			wky_append_block(c->current_func, "batch_body");
		LLVMBasicBlockRef exit_bb =
			wky_append_block(c->current_func, "batch_exit");

		LLVMValueRef zero = LLVMConstInt(i64_t, 0, 0);
		LLVMBuildBr(c->builder, loop_bb);
		LLVMPositionBuilderAtEnd(c->builder, loop_bb);
		LLVMValueRef idx = LLVMBuildPhi(c->builder, i64_t, "idx");
		LLVMValueRef cmp =
			LLVMBuildICmp(c->builder, LLVMIntULT, idx, len, "loop_cond");
		LLVMBuildCondBr(c->builder, cmp, body_bb, exit_bb);
		LLVMPositionBuilderAtEnd(c->builder, body_bb);

		LLVMValueRef item_ptr =
			LLVMBuildGEP2(c->builder, elem_t, data_ptr, &idx, 1, "item_ptr");
		LLVMValueRef item_val =
			LLVMBuildLoad2(c->builder, elem_t, item_ptr, "item");
		attach_tbaa(c, item_val, elem_t);
		LLVMValueRef n_ptr =
			create_entry_block_alloca(c, elem_t, n->data.batch.iterator_var);
		LLVMBuildStore(c->builder, item_val, n_ptr);

		ASTNode *iter_decl = arena_alloc(c->arena, sizeof(ASTNode));
		iter_decl->type = NODE_VAR_DECL;
		iter_decl->data.var_decl.name = n->data.batch.iterator_var;
		iter_decl->data_type = elem_ast;

		Scope *old_scope = c->scope_stack;
		scope_push(c, n->data.batch.iterator_var, n_ptr, elem_t, iter_decl);

		struct LoopTargets targets = {exit_bb, loop_bb, c->defer_stack, c->loop_stack};
		c->loop_stack = &targets;
		codegen_stmt(c, n->data.batch.body);
		c->loop_stack = targets.next;

		c->scope_stack = old_scope;

		LLVMBasicBlockRef body_end_bb = LLVMGetInsertBlock(c->builder);
		LLVMValueRef next_idx = LLVMBuildNUWAdd(
			c->builder, idx, LLVMConstInt(i64_t, 1, 0), "next_idx");
		LLVMBuildBr(c->builder, loop_bb);
		LLVMAddIncoming(idx, (LLVMValueRef[]){zero, next_idx},
						(LLVMBasicBlockRef[]){prev_bb, body_end_bb}, 2);
		LLVMPositionBuilderAtEnd(c->builder, exit_bb);
		return;
	}
