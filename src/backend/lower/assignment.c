#include "backend/internal.h"

void wky_codegen_assign(StillCompiler *c, ASTNode *n) {
		ASTNode *target = n->data.assign.target;
		wky_require_mutable(c,target);
		// Operator-provided indexed store (IDEAS 1.2): `base[i] = v` on a
		// struct with impl `self_index_set` becomes that call. Checked
		// before the ordinary lvalue path so library types never need
		// real storage for their elements.
		if (target->type == NODE_INDEX) {
			Type *bt = index_base_struct_type(
				c, target->data.index.object);
			if (bt && impl_has_method(c, bt->name, "self_index_set")) {
				char mangled[256];
				snprintf(mangled, sizeof(mangled), "%s__self_index_set",
						 bt->name);
				LLVMValueRef setter =
					LLVMGetNamedFunction(c->module, mangled);
				if (!setter) {
					still_error(STILL_E_UNDEF, n,
						 "`%s__self_index_set` is registered but was "
						 "not emitted",
						 bt->name);
					exit(1);
				}
				{
					// A setter taking `self` BY VALUE mutates a temporary
					// copy -- the store would vanish. Only pointer
					// receivers (`self*`) can implement indexed
					// assignment, so the base address passes directly.
					LLVMTypeRef recv_t =
						LLVMTypeOf(LLVMGetParam(setter, 0));
					if (!recv_t ||
						LLVMGetTypeKind(recv_t) !=
							LLVMPointerTypeKind) {
						still_error(STILL_E_ARGS, n,
							 "indexed assignment needs a pointer "
						 "receiver: declare `%s__self_index_set(self*, ...)`",
						 bt->name);
						exit(1);
					}
						LLVMTypeRef base_elem_unused = NULL;
						LLVMValueRef base_addr = get_address(
							c, target->data.index.object,
							&base_elem_unused);
						LLVMValueRef idx = codegen_expr(
							c, target->data.index.index);
						// Stamp bare VAR_REF indices with their
						// declared type so signedness survives widening.
						if (!target->data.index.index->data_type &&
							target->data.index.index->type ==
								NODE_VAR_REF) {
							Scope *sv = scope_find(
								c, target->data.index.index->data.var_ref
									   .name);
							if (sv && sv->node && sv->node->data_type)
								target->data.index.index->data_type =
									sv->node->data_type;
						}
						LLVMTypeRef idx_want =
							LLVMTypeOf(LLVMGetParam(setter, 1));
						if (idx_want &&
							LLVMGetTypeKind(idx_want) ==
								LLVMIntegerTypeKind &&
							LLVMTypeOf(idx) != idx_want) {
							Type dsti = {0};
							dsti.kind = TYPE_I64;
							dsti.is_signed = 1;
							idx = coerce_value(
								c, idx,
								target->data.index.index->data_type,
								idx_want, &dsti);
						}
                        wky_check_call_safety(c,n,setter);
                        LLVMValueRef val;
                        ASTNode *rhs=n->data.assign.value;
                        if (rhs->type==NODE_BINARY_OP && rhs->data.bin_op.left==target) {
                            char getter_name[256]; snprintf(getter_name,sizeof(getter_name),"%s__self_index",bt->name);
                            LLVMValueRef getter=LLVMGetNamedFunction(c->module,getter_name);
                            if (!getter) { still_error(STILL_E_TYPE,n,"compound indexed assignment requires self_index"); exit(1); }
                            wky_check_call_safety(c,n,getter);
                            LLVMTypeRef recv=LLVMTypeOf(LLVMGetParam(getter,0));
                            LLVMValueRef self=LLVMGetTypeKind(recv)==LLVMPointerTypeKind ? base_addr :
                                LLVMBuildLoad2(c->builder,recv,base_addr,"indexed_self");
                            Type index_type={.kind=TYPE_I64,.is_signed=1};
                            LLVMValueRef gi=coerce_value(c,idx,&index_type,LLVMTypeOf(LLVMGetParam(getter,1)),&index_type);
                            LLVMValueRef old=LLVMBuildCall2(c->builder,LLVMGlobalGetValueType(getter),getter,
                                (LLVMValueRef[]){self,gi},2,"indexed_old_value");
                            val=build_binop(c,rhs,old,codegen_expr(c,rhs->data.bin_op.right));
                        } else val=codegen_expr(c,rhs);
                        val=coerce_value(c,val,wky_expr_type(c,rhs),LLVMTypeOf(LLVMGetParam(setter,2)),NULL);
						// LLVM forbids naming instructions that
						// produce no value -- void calls must pass "".
						LLVMBuildCall2(
							c->builder,
							LLVMGlobalGetValueType(setter), setter,
							(LLVMValueRef[]){base_addr, idx, val}, 3,
							"");
						return;
				}
			}
		}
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
            wky_memory_store_value(c,target_ptr,val,target_ast,container);
            return;
        }
        if (wky_expr_may_invalidate(c,n->data.assign.value))
            target_ptr=wky_memory_write_address(c,target_ptr,target_type,container);
        else if (container)
            still_report_site(c,n,"lifetime_and_extent","__wky_mem_write_address",
                             "built-in right-hand side expressions cannot invalidate managed storage");
        LLVMValueRef store = LLVMBuildStore(c->builder, val, target_ptr);
		attach_tbaa(c, store, target_type);
		return;
	}
