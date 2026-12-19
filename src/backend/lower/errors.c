#include "backend/internal.h"

void wky_codegen_filter(StillCompiler *c, ASTNode *n) {
		// filter { ... } dregs (err) { ... }: try body with an explicit
		// error slot. `press` stores into the slot and jumps to catch_bb.
		// No unwinding -- press is a plain branch, so nounwind survives.
		// The slot carries the declared payload type (`dregs (ParseErr e)`);
		// a typeless dregs keeps the legacy i32 slot.
		LLVMContextRef ctx = c->context;
		Type *payload = n->data.filter.err_type;
        if (payload && wky_concrete_type(c,payload)->kind==TYPE_VOID) {
            still_error(STILL_E_TYPE,n,"a dregs handler requires an error payload; void is not a handler type"); exit(1);
        }
        wky_check_value_type(c,n,payload);
		LLVMTypeRef slot_t =
			payload ? get_llvm_type(c, payload)
					: LLVMInt32TypeInContext(ctx);
		FilterFrame frame;
		frame.err_slot = create_entry_block_alloca(c, slot_t, "filter.err");
		frame.err_type = payload;
		frame.catch_bb = wky_append_block(c->current_func, "dregs");

		FilterFrame *saved_filters = c->filter_stack;
		frame.next = saved_filters;
		frame.defers_at_entry = c->defer_stack;
		c->filter_stack = &frame;

		// Defers registered inside the try block belong to this filter:
		// press runs them, and they come off the stack when the filter ends.
		DeferFrame *saved_defers = c->defer_stack;

		codegen_stmt(c, n->data.filter.try_block);

		// Normal exit through the try body: run defers registered inside,
		// then pop them so the enclosing scope won't repeat them.
		for (DeferFrame *d = c->defer_stack; d && d != saved_defers; d = d->next)
			run_defer_frame(c, d);
		c->defer_stack = saved_defers;

		c->filter_stack = saved_filters;
		LLVMBasicBlockRef merge_bb =
			wky_append_block(c->current_func, "filter_merge");
		if (!LLVMGetBasicBlockTerminator(LLVMGetInsertBlock(c->builder)))
			LLVMBuildBr(c->builder, merge_bb);
		LLVMPositionBuilderAtEnd(c->builder, frame.catch_bb);
        Scope *catch_scope=c->scope_stack;
		// Bind err_var to the SLOT (scope entries hold addresses; loads
		// happen at use sites).
		{
			ASTNode *bind = n->data.filter.err_binding;
			if (!bind) {
				bind = arena_alloc(c->arena, sizeof(ASTNode));
				bind->type = NODE_VAR_DECL;
				bind->data.var_decl.name = n->data.filter.err_var;
				bind->data_type = payload;
			}
			if (!bind->data_type) {
				bind->data_type =
					arena_alloc(c->arena, sizeof(Type));
				bind->data_type->kind = TYPE_I32;
			}
			scope_push(c, n->data.filter.err_var, frame.err_slot, slot_t,
					   bind);
		}
        if (wky_contains_managed(c,payload,1)) wky_memory_defer_value(c,frame.err_slot,payload);
        if (c->scope_stack->node && c->scope_stack->node->data.var_decl.needs_stack_identity)
            wky_memory_stack_identity(c);
		codegen_stmt(c, n->data.filter.catch_block);
		if (!LLVMGetBasicBlockTerminator(LLVMGetInsertBlock(c->builder))) {
			for (DeferFrame *d = c->defer_stack; d && d != saved_defers; d = d->next)
				run_defer_frame(c, d);
			LLVMBuildBr(c->builder, merge_bb);
		}
        c->defer_stack=saved_defers;
        c->scope_stack=catch_scope;
		LLVMPositionBuilderAtEnd(c->builder, merge_bb);
		return;
	}

void wky_codegen_press(StillCompiler *c, ASTNode *n) {
		if (!c->filter_stack) {
			Type *ret=wky_concrete_type(c,c->current_ret_node_type);
			if (!ret || ret->kind!=TYPE_RESULT) {
				still_error(STILL_E_SCOPE,n,"press requires a filter/dregs handler or result<T, E> return type"); exit(1);
			}
			wky_literal_context(c,n->data.press.target,ret->error);
			LLVMValueRef value=codegen_expr(c,n->data.press.target);
			value=coerce_value(c,value,wky_expr_type(c,n->data.press.target),get_llvm_type(c,ret->error),ret->error);
			wky_propagate_failure(c,n,value,ret->error);
			return;
		}
		FilterFrame *target = c->filter_stack;
		LLVMContextRef ctx = c->context;
		Type *dst_ast = target->err_type;
		LLVMTypeRef slot_t =
			dst_ast ? get_llvm_type(c, dst_ast)
					: LLVMInt32TypeInContext(ctx);
		// A struct literal pressed straight at a typed handler inherits the
		// payload type (same propagation the var-decl path does) so its
		// field layout resolves.
		if (n->data.press.target->type == NODE_STRUCT_LITERAL &&
			!n->data.press.target->data_type)
			n->data.press.target->data_type = dst_ast;
		LLVMValueRef val = codegen_expr(c, n->data.press.target);
		val = coerce_value(c, val, n->data.press.target->data_type, slot_t,
						   dst_ast);
		LLVMBuildStore(c->builder, val, target->err_slot);
		// Defers registered between the active filter and this press run
		// before control transfers to the handler.
		for (DeferFrame *d = c->defer_stack; d != target->defers_at_entry;
			 d = d->next)
			run_defer_frame(c, d);
		LLVMBuildBr(c->builder, target->catch_bb);
		return;
	}
