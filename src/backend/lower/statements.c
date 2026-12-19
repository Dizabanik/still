#include "backend/internal.h"

void wky_scoped_statement(StillCompiler *c, ASTNode *n);

void wky_scoped_statement(StillCompiler *c, ASTNode *n) {
	if (!n || n->type==NODE_BLOCK) { codegen_stmt(c,n); return; }
	ASTNode block={.type=NODE_BLOCK,.line=n->line};
	block.data.block.stmts=n;
	codegen_stmt(c,&block);
}

void run_defer_frame(StillCompiler *c, DeferFrame *d) {
	if (d->memory_slot) {
		if (d->memory_type) wky_memory_cleanup_value(c,d->memory_slot,d->memory_type);
		else if (d->pinned_resource) wky_memory_unpin_resource(c,d->pinned_resource);
		else wky_memory_cleanup(c, d->memory_slot, d->memory_unpin);
		return;
	}
	Scope *saved_scope = c->scope_stack;
	for (int i = 0; i < d->capture_count; i++) {
		scope_push(c, d->captures[i].name, d->captures[i].slot, d->captures[i].type, d->captures[i].node);
	}
	codegen_stmt(c, d->stmt);
	c->scope_stack = saved_scope;
}

void codegen_stmt(StillCompiler *c, ASTNode *n) {
	if (!n)
		return;
	if (LLVMGetBasicBlockTerminator(LLVMGetInsertBlock(c->builder))) {
		// The current block already transferred control (return/break/
		// continue/press). Anything else in this statement list is dead --
		// warn once per statement so `return x; foo();` gets flagged.
		if (n->type != NODE_CASE && n->line > 0 && !c->warned_unreachable) {
			c->warned_unreachable = 1;
			still_diag_note("this statement never runs; control left the block "
					   "above it");
			still_warn(STILL_W_UNREACHABLE, n, "unreachable statement");
		}
		return;
	}

	// Attribute instructions emitted for this statement to its source line
	// (no-op unless -g). Line info is what makes profiles and stack traces
	// point at Whisky code instead of raw addresses.
	still_di_set_location(c, n->line);

	switch (n->type) {
	case NODE_STABLE:
		wky_memory_stable(c, n);
		return;

	case NODE_CALL:
	case NODE_SEND:
	case NODE_RECV: {
		LLVMValueRef value=codegen_expr(c,n);
		Type *type=wky_expr_type(c,n);
		if (wky_contains_managed(c,type,1) || (type && type->kind==TYPE_HANDLE)) {
			LLVMValueRef slot = create_entry_block_alloca(c, LLVMTypeOf(value), "discarded_owner");
			LLVMBuildStore(c->builder, value, slot);
			wky_memory_cleanup_value(c,slot,type);
		}
		return;
	}
	case NODE_SIP: // `sip(h);` as a statement: run it for the resume side effect
	case NODE_SET_POUR:
		codegen_expr(c, n);
		return;

	case NODE_BLOCK: {
		Scope *saved_scope = c->scope_stack;
		ASTNode *saved_list = c->cur_stmt_list;
		c->cur_stmt_list = n->data.block.stmts;
		DeferFrame *saved_defers = c->defer_stack;
		for (ASTNode *s = n->data.block.stmts; s; s = s->next)
			codegen_stmt(c, s);
		if (!LLVMGetBasicBlockTerminator(LLVMGetInsertBlock(c->builder))) {
			for (DeferFrame *d = c->defer_stack; d && d != saved_defers; d = d->next)
				run_defer_frame(c, d);
		}
		c->defer_stack = saved_defers;
		c->cur_stmt_list = saved_list;
		c->scope_stack = saved_scope;
		return;
	}

    case NODE_VAR_DECL: {
        wky_check_value_type(c,n,n->data_type);
		if (n->data.var_decl.is_orbit) wky_check_orbit(c,n);
		LLVMTypeRef var_type = get_llvm_type(c, n->data_type);
		LLVMValueRef val_ptr =
			create_entry_block_alloca(c, var_type, n->data.var_decl.name);

		LLVMValueRef init_val = NULL;
		if (n->data.var_decl.init) {
			// Propagate the declared type to a struct literal initializer
			// so it picks up the right field layout.
			if (n->data.var_decl.init->type == NODE_STRUCT_LITERAL &&
				!n->data.var_decl.init->data_type)
				n->data.var_decl.init->data_type = n->data_type;

            init_val=wky_array_view(c,n->data.var_decl.init,n->data_type);
            int handled_slice_view=init_val!=NULL;
			if (!handled_slice_view) {
			init_val = codegen_expr(c, n->data.var_decl.init);
			// Bare var refs carry no parser-side type; stamp from their
			// declaration so shape-aware coercions (array -> slice) fire.
			if (!n->data.var_decl.init->data_type &&
				n->data.var_decl.init->type == NODE_VAR_REF) {
				Scope *sv = scope_find(
					c, n->data.var_decl.init->data.var_ref.name);
				if (sv && sv->node && sv->node->data_type)
					n->data.var_decl.init->data_type =
						sv->node->data_type;
			}
			init_val =
				coerce_value(c, init_val, n->data.var_decl.init->data_type,
							 var_type, n->data_type);
			}
		} else {
			init_val = LLVMConstNull(var_type);
		}
		LLVMValueRef store = LLVMBuildStore(c->builder, init_val, val_ptr);
		attach_tbaa(c, store, var_type);
        if (!n->data.var_decl.init) wky_activate_struct(c,val_ptr,n->data_type);
		// A declaration becomes visible after its initializer. Shadowing
		// reads the outer binding; a self-initializer cannot load this alloca.
		scope_push(c, n->data.var_decl.name, val_ptr, var_type, n);
        if (c->di_builder) still_di_local(c,n,val_ptr,0);
		if (wky_contains_managed(c,n->data_type,1) || n->data_type->kind==TYPE_HANDLE) wky_memory_defer_value(c,val_ptr,n->data_type);
        if (n->data.var_decl.needs_stack_identity) wky_memory_stack_identity(c);
		return;
	}

	case NODE_ASSIGN: { wky_codegen_assign(c, n); return; }

	case NODE_IF: { wky_codegen_if(c, n); return; }

	case NODE_WHILE: { wky_codegen_while(c, n); return; }

	case NODE_FOR: { wky_codegen_for(c, n); return; }

	case NODE_SWITCH: { wky_codegen_switch(c, n); return; }

	case NODE_BREAK:
	case NODE_CONTINUE: {
		if (!c->loop_stack) {
			still_diag_help("`while` and `batch ... in` introduce loops");
			still_error(STILL_E_SCOPE, n, "%s outside of a loop",
				 n->type == NODE_BREAK ? "break" : "continue");
			exit(1);
		}
		for (DeferFrame *d = c->defer_stack; d && d != c->loop_stack->defers_at_entry; d = d->next)
			run_defer_frame(c, d);
		LLVMBuildBr(c->builder, n->type == NODE_BREAK
									? c->loop_stack->break_bb
									: c->loop_stack->continue_bb);
		return;
	}

	case NODE_BATCH: { wky_codegen_batch(c, n); return; }

	case NODE_RETURN: {
		if (n->data.ret_stmt.expr && !c->in_coroutine)
			wky_literal_context(c,n->data.ret_stmt.expr,c->current_ret_node_type);
		if (n->data.ret_stmt.expr &&
			n->data.ret_stmt.expr->type == NODE_STRUCT_LITERAL &&
			!n->data.ret_stmt.expr->data_type) {
			n->data.ret_stmt.expr->data_type = c->current_ret_node_type;
		}
		LLVMValueRef ret_val = NULL;
		if (n->data.ret_stmt.expr != NULL) {
			ret_val = codegen_expr(c, n->data.ret_stmt.expr);
		}

		// Deferred statements run before control leaves the function, in
		// reverse registration order (LIFO).
		for (DeferFrame *d = c->defer_stack; d; d = d->next)
			run_defer_frame(c, d);

		if (n->data.ret_stmt.expr == NULL) {
			// bare `return;` -- runs defers, then leaves. Valid in void
			// functions; in drips it finishes without a final value.
			if (c->in_coroutine) {
				LLVMBuildBr(c->builder, c->coro_finish_block);
			} else if (LLVMGetTypeKind(c->current_ret_type) ==
					   LLVMVoidTypeKind) {
				LLVMBuildRetVoid(c->builder);
			} else {
				still_diag_note(
					"the enclosing function's declared return type is "
					"not void");
				still_error(STILL_E_TYPE, n, "`return;` in a non-void function");
				return;
			}
			return;
		}
		if (c->in_coroutine) {
			if (c->current_promise_ptr) {
				ret_val =
					coerce_value(c, ret_val, n->data.ret_stmt.expr->data_type,
								 LLVMInt32TypeInContext(c->context), NULL);
				LLVMValueRef store =
					LLVMBuildStore(c->builder, ret_val, c->current_promise_ptr);
				LLVMSetVolatile(store, 1);
			}
			LLVMBuildBr(c->builder, c->coro_finish_block);
		} else {
			if (c->uses_print && c->current_func && strcmp(LLVMGetValueName(c->current_func), "main") == 0) {
				LLVMValueRef flush_fn = declare_wky_runtime_fn(c, "__wky_flush");
				if (flush_fn)
					LLVMBuildCall2(c->builder, LLVMGlobalGetValueType(flush_fn), flush_fn, NULL, 0, "");
			}
			if (LLVMGetTypeKind(c->current_ret_type) == LLVMVoidTypeKind)
				LLVMBuildRetVoid(c->builder);
			else {
				ret_val =
					coerce_value(c, ret_val, n->data.ret_stmt.expr->data_type,
								 c->current_ret_type, c->current_ret_node_type);
				LLVMBuildRet(c->builder, ret_val);
			}
		}
		return;
	}

	case NODE_SELECT: { wky_codegen_select(c, n); return; }

	case NODE_FILTER: { wky_codegen_filter(c, n); return; }

	case NODE_PRESS: { wky_codegen_press(c, n); return; }

	case NODE_DEFER:
		// Real defer: register, don't execute. Emitted in reverse order
		// before every return (and before press transfers control).
		{
			DeferFrame *d = arena_alloc(c->arena, sizeof(DeferFrame));
			d->stmt = n->data.defer.stmt;
			d->capture_count = 0;
			for (ASTNode *cap = n->data.defer.captures; cap && d->capture_count < 16; cap = cap->next) {
				Scope *s = scope_find(c, cap->data.var_decl.name);
				if (s) {
					if (wky_contains_managed(c, s->node ? s->node->data_type : NULL, 1)) {
						still_error(STILL_E_OWNERSHIP, n, "defer captures cannot copy an owner; borrow it without a capture list");
						exit(1);
					}
					LLVMValueRef shadow = create_entry_block_alloca(c, s->type, "defer_cap");
					LLVMValueRef cur_val = LLVMBuildLoad2(c->builder, s->type, s->val, "cap_val");
					LLVMBuildStore(c->builder, cur_val, shadow);
					d->captures[d->capture_count].name = s->name;
					d->captures[d->capture_count].slot = shadow;
					d->captures[d->capture_count].type = s->type;
					d->captures[d->capture_count].node = s->node;
					d->capture_count++;
				}
			}
			d->next = c->defer_stack;
			c->defer_stack = d;
		}
		return;

	case NODE_DROP: {
		if (!c->in_coroutine) { still_error(STILL_E_TYPE,n,"drop requires a coroutine"); exit(1); }
		LLVMValueRef val = codegen_expr(c, n->data.drop.val);
		val=coerce_value(c,val,wky_expr_type(c,n->data.drop.val),LLVMInt32TypeInContext(c->context),NULL);
		if (c->current_promise_ptr) {
			LLVMValueRef store =
				LLVMBuildStore(c->builder, val, c->current_promise_ptr);
			LLVMSetVolatile(store, 1);
		}
		LLVMValueRef save_token =
			LLVMBuildCall2(c->builder, c->coro_save_type, c->coro_save,
						   &c->current_coro_hdl, 1, "save");
		LLVMValueRef suspend = LLVMBuildCall2(
			c->builder, c->coro_suspend_type, c->coro_suspend,
			(LLVMValueRef[]){
				save_token,
				LLVMConstInt(LLVMInt1TypeInContext(c->context), 0, 0)},
			2, "yield");
		LLVMBasicBlockRef resume_bb =
			wky_append_block(c->current_func, "resume");
		LLVMValueRef sw =
			LLVMBuildSwitch(c->builder, suspend, c->coro_suspend_block, 2);
		LLVMAddCase(sw, LLVMConstInt(LLVMInt8TypeInContext(c->context), 0, 0),
					resume_bb);
		LLVMAddCase(sw, LLVMConstInt(LLVMInt8TypeInContext(c->context), 1, 0),
					wky_coro_cancel_block(c));
		LLVMPositionBuilderAtEnd(c->builder, resume_bb);
		return;
	}

	case NODE_UNCHECKED_BLOCK:
		wky_require_unsafe(c,n,"disabling bounds checks");
		// No bounds checks inside, even at --debug. The depth counter
		// makes nesting work for free; every check site asks
		// `c->unchecked_depth || !c->debug_build`.
		c->unchecked_depth++;
		if (n->data.block.stmts)
			codegen_stmt(c, n->data.block.stmts);
		c->unchecked_depth--;
		return;
	case NODE_UNSAFE_BLOCK:
		c->unsafe_depth++;
		if (n->data.block.stmts) codegen_stmt(c,n->data.block.stmts);
		c->unsafe_depth--;
		return;

	case NODE_MATCH:
		codegen_match(c, n, NULL, NULL);
		return;

	case NODE_ASM: {
		wky_require_unsafe(c,n,"inline assembly");
		const char *cons =
			n->data.asm_block.constraints ? n->data.asm_block.constraints : "";
		LLVMTypeRef asm_t = LLVMFunctionType(
			LLVMVoidTypeInContext(c->context), NULL, 0, 0);
		LLVMValueRef asm_val = LLVMGetInlineAsm(
			asm_t, n->data.asm_block.asm_template,
			strlen(n->data.asm_block.asm_template), cons, strlen(cons),
			/*hasSideEffects*/ 1, /*isAlignStack*/ 0,
			LLVMInlineAsmDialectATT, /*CanThrow*/ 0);
		LLVMBuildCall2(c->builder, asm_t, asm_val, NULL, 0, "");
		return;
	}
	default:
		break;
	}

	still_diag_error_at(STILL_E_SEMANTIC,
				   c->source_filename ? c->source_filename : "<wky>", NULL,
				   n && n->line > 0 ? n->line : 0,
				   "unknown AST node type %d in codegen_stmt", // internal
				   n->type);
	exit(1);
}
