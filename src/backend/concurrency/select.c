#include "backend/internal.h"

void wky_codegen_select(StillCompiler *c, ASTNode *n) {
		// select { case v = <- ch: ... default: ... }: poll each channel
		// in declaration order and run the FIRST ready one. Nothing ready
		// with a default runs the default; nothing ready without one
		// yields (cooperative block) and re-polls.
		LLVMContextRef ctx = c->context;
		LLVMTypeRef i64_t = LLVMInt64TypeInContext(ctx);

		int ncases = 0;
		for (struct SelectCase *cs2 = n->data.select_stmt.cases; cs2;
			 cs2 = cs2->next)
			ncases++;
		if (ncases > 8) {
			still_error(STILL_E_ARGS, n, "select supports at most 8 channels");
			exit(1);
		}

		struct SelectCase *cases[8] = {0};
		LLVMValueRef chan_addrs[8] = {0};
		LLVMValueRef chan_containers[8] = {0};
		Type *chan_types[8] = {0};
		LLVMTypeRef chan_ts[8] = {0};
		int ci = 0;
		for (struct SelectCase *cs2 = n->data.select_stmt.cases; cs2;
			 cs2 = cs2->next, ci++) {
			cases[ci] = cs2;
			Type *ct2 = wky_expr_type(c,cs2->chan);
			if (!ct2 || ct2->kind != TYPE_CHAN) {
				still_error(STILL_E_TYPE, n, "select case requires a chan<T>");
				exit(1);
			}
			chan_ts[ci] = get_llvm_type(c, ct2);
			chan_types[ci]=ct2;
			chan_addrs[ci]=wky_memory_lvalue(c,cs2->chan,NULL,&chan_containers[ci]);
			if (!chan_addrs[ci]) chan_addrs[ci] = get_address(c, cs2->chan, NULL);
		}

		LLVMBasicBlockRef retry_bb =
			wky_append_block(c->current_func, "sel_retry");
		LLVMBasicBlockRef none_bb =
			wky_append_block(c->current_func, "sel_none");
		LLVMBasicBlockRef done_bb =
			wky_append_block(c->current_func, "sel_done");
		LLVMBasicBlockRef case_bbs[8];
		for (int k = 0; k < ncases; k++)
			case_bbs[k] =
				wky_append_block(c->current_func, "sel_case");

		LLVMBuildBr(c->builder, retry_bb);

		// Poll chain: each channel is checked in declaration order; the
		// first with cnt > 0 wins, a fully-empty chain falls to none_bb.
		LLVMPositionBuilderAtEnd(c->builder, retry_bb);
		for (int k = 0; k < ncases; k++) {
			LLVMValueRef checked=wky_channel_validate(c,n,chan_types[k],chan_addrs[k],chan_containers[k]);
			LLVMValueRef cnt_p = LLVMBuildStructGEP2(
				c->builder, chan_ts[k], checked, 3, "");
			LLVMValueRef cnt =
				LLVMBuildLoad2(c->builder, i64_t, cnt_p, "sel_cnt");
			LLVMValueRef ready = LLVMBuildICmp(
				c->builder, LLVMIntUGT, cnt,
				LLVMConstInt(i64_t, 0, 0), "sel_ready");
			LLVMBasicBlockRef next_poll =
				(k + 1 < ncases) ? wky_append_block(
									   c->current_func, "sel_poll")
								 : none_bb;
			LLVMValueRef br = LLVMBuildCondBr(c->builder, ready,
											  case_bbs[k], next_poll);
			set_branch_weights(c, br, 1, 99);
			if (k + 1 < ncases)
				LLVMPositionBuilderAtEnd(c->builder, next_poll);
		}
		if (ncases == 0)
			LLVMBuildBr(c->builder, none_bb);

		for (int k = 0; k < ncases; k++) {
			LLVMPositionBuilderAtEnd(c->builder, case_bbs[k]);
			// Receive from channel k (guaranteed non-empty here).
			struct SelectCase *cs = cases[k];
			Type *elem_ast =
				cs->chan->data_type ? cs->chan->data_type->inner : NULL;
			ASTNode recv_node = {0};
			recv_node.type = NODE_RECV;
			recv_node.data_type = elem_ast;
			recv_node.line = n->line;
			recv_node.data.recv.chan = cs->chan;
			LLVMValueRef val = wky_channel_operation_at(c,&recv_node,chan_addrs[k],chan_containers[k]);

			Scope *saved_scope = c->scope_stack;
			DeferFrame *saved_defers=c->defer_stack;
			if (cs->var_decl) {
				LLVMValueRef vptr = create_entry_block_alloca(
					c, LLVMTypeOf(val), cs->var_decl->data.var_decl.name);
				LLVMBuildStore(c->builder, val, vptr);
				cs->var_decl->data_type=elem_ast;
				if (wky_contains_managed(c,elem_ast,1)) wky_memory_defer_value(c,vptr,elem_ast);
				scope_push(c, cs->var_decl->data.var_decl.name, vptr,
						   LLVMTypeOf(val), cs->var_decl);
				if (cs->var_decl->data.var_decl.needs_stack_identity) wky_memory_stack_identity(c);
			}
			codegen_stmt(c, cs->body);
			if (!LLVMGetBasicBlockTerminator(LLVMGetInsertBlock(c->builder)))
				for (DeferFrame *d=c->defer_stack; d && d!=saved_defers; d=d->next) run_defer_frame(c,d);
			c->defer_stack=saved_defers;
			c->scope_stack = saved_scope;
			if (!LLVMGetBasicBlockTerminator(
					LLVMGetInsertBlock(c->builder)))
				LLVMBuildBr(c->builder, done_bb);
		}

		LLVMPositionBuilderAtEnd(c->builder, none_bb);
		if (n->data.select_stmt.has_default) {
			codegen_stmt(c, n->data.select_stmt.default_body);
			if (!LLVMGetBasicBlockTerminator(
					LLVMGetInsertBlock(c->builder)))
				LLVMBuildBr(c->builder, done_bb);
		} else if (c->in_coroutine && c->current_coro_hdl) {
			LLVMValueRef save_token =
				LLVMBuildCall2(c->builder, c->coro_save_type,
							   c->coro_save, &c->current_coro_hdl, 1,
							   "save");
			LLVMValueRef susp = LLVMBuildCall2(
				c->builder, c->coro_suspend_type, c->coro_suspend,
				(LLVMValueRef[]){save_token,
								 LLVMConstInt(
									 LLVMInt1TypeInContext(ctx), 0, 0)},
				2, "yield");
			LLVMBasicBlockRef resume_bb2 =
				wky_append_block(c->current_func, "sel_resume");
			LLVMValueRef sw = LLVMBuildSwitch(c->builder, susp,
											  c->coro_suspend_block, 2);
			LLVMAddCase(sw,
						LLVMConstInt(LLVMInt8TypeInContext(ctx), 0, 0),
						resume_bb2);
			LLVMAddCase(sw,
						LLVMConstInt(LLVMInt8TypeInContext(ctx), 1, 0),
						wky_coro_cancel_block(c));
			LLVMPositionBuilderAtEnd(c->builder, resume_bb2);
			LLVMBuildBr(c->builder, retry_bb);
		} else {
			still_diag_note("add a `default:` arm or run inside a drip so select "
					   "can yield");
			still_error(STILL_E_SEMANTIC, n,
				 "select with no ready case blocks forever (no default, "
				 "not in a coroutine)");
			exit(1);
		}

		LLVMPositionBuilderAtEnd(c->builder, done_bb);
		return;
	}
