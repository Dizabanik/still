#include "backend/internal.h"

void wky_codegen_assign(StillCompiler *c, ASTNode *n) {
		ASTNode *target = n->data.assign.target;
		wky_require_mutable(c,target);
		if (target->type == NODE_INDEX && codegen_index_store(c, n)) return;
		LLVMTypeRef target_type = NULL;
        LLVMValueRef container=NULL;
        LLVMValueRef target_ptr=wky_memory_lvalue(c,target,&target_type,&container);
        if (!target_ptr) target_ptr=get_address(c,target,&target_type);
		for (StableFrame *f = c->stable_stack; f; f = f->next) {
			if (f->slot == target_ptr) {
				still_error(STILL_E_TYPE, n, "cannot reassign a stable binding");
				exit(1);
			}
		}
        Type *target_ast=wky_expr_type(c,target);
        int owning_field=wky_is_owner(target_ast);
        if (!wky_is_owner(target_ast)) wky_check_value_type(c,n,target_ast);
        if (owning_field && container && target_ast->kind==TYPE_ARENA) {
            still_error(STILL_E_TYPE,n,"arenas cannot be embedded in owning slots");
            exit(1);
        }
        if (owning_field && n->data.assign.value->type==NODE_CALL &&
            !n->data.assign.value->data_type)
            n->data.assign.value->data_type=target_ast;
		if (!target_ptr || !target_type) {
			still_error(STILL_E_SEMANTIC, n,
				 "cannot resolve assignment target"); // internal
			exit(1);
		}
        wky_literal_context(c,n->data.assign.value,target_ast);

		if (target_type &&
			LLVMGetTypeKind(target_type) == LLVMPointerTypeKind &&
			n->data.assign.value->type == NODE_STRUCT_LITERAL) {
			// Assigning a struct literal through a pointer: spill the
			// literal into a temp of the pointee type so field GEPs line up.
			ASTNode *decl_node = NULL;
			if (target->type == NODE_VAR_REF) {
				Scope *s = scope_find(c, target->data.var_ref.name);
				if (s)
					decl_node = s->node;
			}
			if (decl_node && decl_node->data_type &&
				decl_node->data_type->inner)
				n->data.assign.value->data_type = decl_node->data_type->inner;
		} else if (n->data.assign.value->type == NODE_STRUCT_LITERAL &&
				   !n->data.assign.value->data_type) {
			if (target->type == NODE_VAR_REF) {
				Scope *s = scope_find(c, target->data.var_ref.name);
				if (s && s->node && s->node->data_type)
					n->data.assign.value->data_type = s->node->data_type;
			}
		}

        LLVMValueRef val=wky_array_view(c,n->data.assign.value,target_ast);
        int handled_slice_view=val!=NULL;
        if (!handled_slice_view) {
            ASTNode *value=n->data.assign.value;
            if (value && value->type==NODE_BINARY_OP && value->data.bin_op.left==target) {
                LLVMValueRef old=LLVMBuildLoad2(c->builder,target_type,target_ptr,"compound_value");
                unsigned alignment = wky_address_alignment(c,target);
                if (alignment) LLVMSetAlignment(old,alignment);
                LLVMValueRef right=codegen_expr(c,value->data.bin_op.right);
                val=build_binop(c,value,old,right);
            } else val=codegen_expr(c,value);
        }
		if (!handled_slice_view) {
		if (!n->data.assign.value->data_type &&
			n->data.assign.value->type == NODE_VAR_REF) {
			Scope *sv = scope_find(
				c, n->data.assign.value->data.var_ref.name);
			if (sv && sv->node && sv->node->data_type)
				n->data.assign.value->data_type = sv->node->data_type;
		}
		val = coerce_value(c, val, n->data.assign.value->data_type, target_type,
						   target->data_type);
		}
        if (owning_field) {
            wky_memory_store_owner(c,target_ptr,val,container,target_ast);
            return;
        }
        if (wky_contains_managed(c,target_ast,1)) {
            if (!container) wky_memory_stack_invalidate(c,target,target_ptr,target_ast);
            wky_memory_store_value(c,target_ptr,val,target_ast,container);
            return;
        }
        if (wky_expr_may_invalidate(c,n->data.assign.value))
            target_ptr=wky_memory_write_address(c,target_ptr,target_type,container);
        else if (container)
            still_report_site(c,n,"lifetime_and_extent","__wky_mem_write_address",
                             "built-in right-hand side expressions cannot invalidate managed storage");
        if (!container) wky_memory_stack_invalidate(c,target,target_ptr,target_ast);
        LLVMValueRef store = LLVMBuildStore(c->builder, val, target_ptr);
		attach_tbaa(c, store, target_type);
		return;
	}
