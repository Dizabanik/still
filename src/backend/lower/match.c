#include "backend/internal.h"

void codegen_match(StillCompiler *c, ASTNode *n, LLVMValueRef res_slot, LLVMTypeRef res_type) {
    DeferFrame *match_defers=c->defer_stack;
	ASTNode *target = n->data.match_stmt.target;
	LLVMValueRef target_val = codegen_expr(c, target);
	LLVMTypeRef enum_t = LLVMTypeOf(target_val);
	Type *target_type = wky_expr_type(c,target);
	if (!wky_is_tagged(target_type) || LLVMGetTypeKind(enum_t) != LLVMStructTypeKind) {
		still_error(STILL_E_TYPE, n, "match requires a tagged enum value");
		exit(1);
	}

	LLVMValueRef match_slot = create_entry_block_alloca(c, enum_t, "match_target");
	LLVMBuildStore(c->builder, target_val, match_slot);
	if (wky_contains_managed(c,target_type,1)) wky_memory_defer_value(c,match_slot,target_type);

	LLVMValueRef tag_ptr = LLVMBuildStructGEP2(c->builder, enum_t, match_slot, 0, "match_tag_ptr");
	LLVMValueRef tag = LLVMBuildLoad2(c->builder, LLVMInt64TypeInContext(c->context), tag_ptr, "match_tag");

	// Determine enum name
	const char *enum_name = NULL;
	if (target->data_type && target->data_type->kind == TYPE_ENUM && target->data_type->name) {
		enum_name = target->data_type->name;
	} else {
		for (ASTNode *a = n->data.match_stmt.arms; a; a = a->next) {
			if (!a->data.match_arm.is_else) {
				if (a->data.match_arm.enum_name) {
					enum_name = a->data.match_arm.enum_name;
					break;
				}
				for (ASTNode *s = c->program_root; s; s = s->next) {
					if (s->type == NODE_ENUM_DECL && s->data.enum_decl.name) {
						for (EnumVariant *ev = s->data.enum_decl.variants; ev; ev = ev->next) {
							if (strcmp(ev->name, a->data.match_arm.variant_name) == 0) {
								enum_name = s->data.enum_decl.name;
								break;
							}
						}
						if (enum_name) break;
					}
				}
				if (enum_name) break;
			}
		}
	}

	ASTNode *enum_decl=wky_tagged_decl(c,target_type);
	enum_name=enum_decl ? enum_decl->data.enum_decl.name : enum_name;
	if (!enum_decl || LLVMGetTypeKind(enum_t) != LLVMStructTypeKind) {
		still_error(STILL_E_TYPE, n, "match requires a tagged enum value");
		exit(1);
	}
	int has_else = 0;
	for (ASTNode *a = n->data.match_stmt.arms; a; a = a->next) {
		if (a->data.match_arm.is_else) {
			if (has_else) { still_error(STILL_E_ARGS, a, "duplicate else arm"); exit(1); }
			has_else = 1;
			continue;
		}
		EnumVariant *variant = find_enum_variant(enum_decl, a->data.match_arm.variant_name);
		if (!variant || (a->data.match_arm.enum_name && strcmp(a->data.match_arm.enum_name, enum_name))) {
			still_error(STILL_E_TYPE, a, "variant `%s` is not in enum `%s`", a->data.match_arm.variant_name, enum_name);
			exit(1);
		}
		int bindings = 0;
		for (ASTNode *b = a->data.match_arm.bindings; b; b = b->next) ++bindings;
		if (bindings != variant->payload_count) {
			still_error(STILL_E_ARITY, a, "pattern `%s` expects %d bindings, got %d", variant->name, variant->payload_count, bindings);
			exit(1);
		}
		for (ASTNode *prev = n->data.match_stmt.arms; prev != a; prev = prev->next)
			if (!prev->data.match_arm.is_else && !strcmp(prev->data.match_arm.variant_name, variant->name)) {
				still_error(STILL_E_ARGS, a, "duplicate match arm `%s`", variant->name); exit(1);
			}
	}
	if (!has_else) {
		for (EnumVariant *variant = enum_decl->data.enum_decl.variants; variant; variant = variant->next) {
			int covered = 0;
			for (ASTNode *a = n->data.match_stmt.arms; a; a = a->next)
				if (!strcmp(a->data.match_arm.variant_name, variant->name)) covered = 1;
			if (!covered) {
				still_error(STILL_E_TYPE, n, "non-exhaustive match: missing `%s.%s`", enum_name, variant->name);
				exit(1);
			}
		}
	}

	int arm_count = 0;
	ASTNode *else_arm = NULL;
	for (ASTNode *a = n->data.match_stmt.arms; a; a = a->next) {
		if (a->data.match_arm.is_else)
			else_arm = a;
		else
			arm_count++;
	}

	LLVMBasicBlockRef exit_bb = wky_append_block(c->current_func, "match_exit");
	LLVMBasicBlockRef default_bb = NULL;
	LLVMBasicBlockRef else_bb = else_arm ? wky_append_block(c->current_func, "match_else") : NULL;

	LLVMBasicBlockRef trap_bb = NULL;
	if (!else_bb) {
		trap_bb = wky_append_block(c->current_func, "match_trap");
		default_bb = trap_bb;
	} else {
		default_bb = else_bb;
	}

	LLVMValueRef switch_inst = LLVMBuildSwitch(c->builder, tag, default_bb, arm_count);

	for (ASTNode *a = n->data.match_stmt.arms; a; a = a->next) {
		if (a->data.match_arm.is_else)
			continue;

		LLVMBasicBlockRef arm_bb = wky_append_block(c->current_func, "match_arm");
		EnumVariant *ev = enum_decl ? find_enum_variant(enum_decl, a->data.match_arm.variant_name) : NULL;
		if (!ev && a->data.match_arm.variant_name) {
			for (ASTNode *s = c->program_root; s; s = s->next) {
				if (s->type == NODE_ENUM_DECL) {
					for (EnumVariant *v = s->data.enum_decl.variants; v; v = v->next) {
						if (strcmp(v->name, a->data.match_arm.variant_name) == 0) {
							ev = v;
							if (!enum_decl) enum_decl = s;
							break;
						}
					}
					if (ev) break;
				}
			}
		}

		long long arm_tag = ev ? ev->tag : 0;
		LLVMAddCase(switch_inst, LLVMConstInt(LLVMInt64TypeInContext(c->context), arm_tag, 0), arm_bb);

		LLVMPositionBuilderAtEnd(c->builder, arm_bb);
		Scope *saved_scope = c->scope_stack;
		DeferFrame *saved_defers=c->defer_stack;

		if (ev && ev->payload_count > 0 && a->data.match_arm.bindings) {
			LLVMTypeRef param_ts[16];
			for (int pi = 0; pi < ev->payload_count; pi++) {
				param_ts[pi] = get_llvm_type(c, ev->payload_types[pi]);
			}
			LLVMTypeRef payload_struct_t = LLVMStructTypeInContext(c->context, param_ts, ev->payload_count, 0);

			LLVMValueRef raw_payload = LLVMBuildStructGEP2(c->builder, enum_t, match_slot, 1, "payload_raw");
			LLVMValueRef typed_payload = LLVMBuildPointerCast(c->builder, raw_payload,
				LLVMPointerType(payload_struct_t, 0), "typed_payload");

			ASTNode *b = a->data.match_arm.bindings;
			for (int pi = 0; pi < ev->payload_count && b; pi++, b = b->next) {
				LLVMValueRef fld_ptr = LLVMBuildStructGEP2(c->builder, payload_struct_t, typed_payload, pi, b->data.var_decl.name);
				LLVMValueRef val = LLVMBuildLoad2(c->builder, param_ts[pi], fld_ptr, b->data.var_decl.name);
				LLVMValueRef b_slot = create_entry_block_alloca(c, param_ts[pi], b->data.var_decl.name);
				LLVMBuildStore(c->builder, val, b_slot);
				b->data_type=wky_concrete_type(c,ev->payload_types[pi]);
				if (wky_contains_managed(c,b->data_type,1)) {
					LLVMBuildStore(c->builder,LLVMConstNull(param_ts[pi]),fld_ptr);
					wky_memory_defer_value(c,b_slot,b->data_type);
				}
				scope_push(c, b->data.var_decl.name, b_slot, param_ts[pi], b);
				if (b->data.var_decl.needs_stack_identity) wky_memory_stack_identity(c);
			}
		}

        if (res_slot != NULL) {
            wky_literal_context(c,a->data.match_arm.body,n->data_type);
            LLVMValueRef arm_val=codegen_expr(c,a->data.match_arm.body);
            if (!LLVMGetBasicBlockTerminator(LLVMGetInsertBlock(c->builder))) {
                arm_val=coerce_value(c,arm_val,wky_expr_type(c,a->data.match_arm.body),res_type,n->data_type);
                LLVMBuildStore(c->builder,arm_val,res_slot);
            }
		} else {
			codegen_stmt(c, a->data.match_arm.body);
		}

		if (!LLVMGetBasicBlockTerminator(LLVMGetInsertBlock(c->builder)))
			for (DeferFrame *d=c->defer_stack; d && d!=saved_defers; d=d->next) run_defer_frame(c,d);
		c->defer_stack=saved_defers;
		c->scope_stack = saved_scope;
		if (!LLVMGetBasicBlockTerminator(LLVMGetInsertBlock(c->builder))) {
			LLVMBuildBr(c->builder, exit_bb);
		}
	}

	if (else_arm) {
		LLVMPositionBuilderAtEnd(c->builder, else_bb);
        if (res_slot != NULL) {
            wky_literal_context(c,else_arm->data.match_arm.body,n->data_type);
            LLVMValueRef arm_val=codegen_expr(c,else_arm->data.match_arm.body);
            if (!LLVMGetBasicBlockTerminator(LLVMGetInsertBlock(c->builder))) {
                arm_val=coerce_value(c,arm_val,wky_expr_type(c,else_arm->data.match_arm.body),res_type,n->data_type);
                LLVMBuildStore(c->builder,arm_val,res_slot);
            }
		} else {
			codegen_stmt(c, else_arm->data.match_arm.body);
		}
		if (!LLVMGetBasicBlockTerminator(LLVMGetInsertBlock(c->builder))) {
			LLVMBuildBr(c->builder, exit_bb);
		}
	} else if (trap_bb) {
		LLVMPositionBuilderAtEnd(c->builder, trap_bb);
		LLVMValueRef trap_fn = LLVMGetNamedFunction(c->module, "llvm.trap");
		LLVMTypeRef trap_t = LLVMFunctionType(LLVMVoidTypeInContext(c->context), NULL, 0, 0);
		if (!trap_fn) {
			trap_fn = LLVMAddFunction(c->module, "llvm.trap", trap_t);
		}
		LLVMBuildCall2(c->builder, trap_t, trap_fn, NULL, 0, "");
		LLVMBuildUnreachable(c->builder);
	}

    LLVMPositionBuilderAtEnd(c->builder,exit_bb);
    for (DeferFrame *d=c->defer_stack; d && d!=match_defers; d=d->next) run_defer_frame(c,d);
    c->defer_stack=match_defers;
}
