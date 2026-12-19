#include "backend/internal.h"

static Type *deref_value_type(StillCompiler *c, ASTNode *n);
static void emit_bounds_check(StillCompiler *c, ASTNode *idx_node,
							  LLVMValueRef idx_i64,
							  long long array_len, const char *file,
							  int line);
static LLVMValueRef slice_index_addr(StillCompiler *c, ASTNode *n,
									 LLVMValueRef pair_val,
									 LLVMTypeRef elem_t,
									 LLVMTypeRef *out_type);

// Best-effort AST type for the VALUE obtained by dereferencing `n`.
// Priority:
//   1. The deref node's own data_type (set by the parser for typed exprs).
//   2. The declared type of the referenced variable (peel one pointer).
//   3. Nested derefs: the value being dereferenced is itself a deref
//		result, so recurse and peel one more pointer level.
static Type *deref_value_type(StillCompiler *c, ASTNode *n) {
	(void)c;
	if (n->data_type)
		return n->data_type;
	ASTNode *expr = n->data.deref.expr;
	Type *t = NULL;
	if (expr->type == NODE_VAR_REF) {
		Scope *s = scope_find(c, expr->data.var_ref.name);
		t = (s && s->node) ? s->node->data_type : NULL;
	} else if (expr->type == NODE_DEREF) {
		// Value of `expr` is the result of the inner deref.
		t = deref_value_type(c, expr);
	} else if (expr->data_type) {
		t = expr->data_type;
	}
	// `t` is the type of the pointer value being dereferenced; the result
	// is its pointee.
	if (t && (t->kind == TYPE_PTR || t->kind == TYPE_AMP))
		return t->inner;
	return NULL;
}

// Array bounds checks reject both negative and oversized indices. LLVM
// removes checks when it can prove the access safe.
static void emit_bounds_check(StillCompiler *c, ASTNode *idx_node,
							  LLVMValueRef idx_i64,
							  long long array_len, const char *file,
							  int line) {
	// Policy (IDEAS 4.3):
	// - bounds_check_mode == -1: never emit checks
	// - bounds_check_mode == 1: always emit checks (no elision)
	// - default/safe: omit proven constant checks; LLVM handles loop proofs.
	int check_enabled = (c->bounds_check_mode != -1);
	if (!check_enabled || c->unchecked_depth > 0)
		return;

	// Optimization & Redundancy Elimination (IDEAS 4.3):
	if (c->bounds_check_mode != 1) {
		// 1. Constant index folding:
		if (LLVMIsAConstantInt(idx_i64)) {
			unsigned long long cval = LLVMConstIntGetZExtValue(idx_i64);
            if (cval < (unsigned long long)array_len) {
                // Statically proven safe!
                still_report_site(c,idx_node,"guard","index out of bounds",
                    "Lowering proved the constant index is within the fixed array bound.");
                return;
			}
		}

		// LLVM proves induction ranges after mem2reg. Name-only range facts
		// are invalid when the body mutates or aliases the iterator.

	}

	LLVMContextRef ctx = c->context;
	LLVMValueRef len_const =
		LLVMConstInt(LLVMInt64TypeInContext(ctx), (unsigned long long)array_len, 0);
	LLVMValueRef ok = LLVMBuildICmp(c->builder, LLVMIntULT, idx_i64,
									len_const, "bounds_ok");
	LLVMBasicBlockRef cont_bb =
		wky_append_block(c->current_func, "idx_in_bounds");
	LLVMBasicBlockRef trap_bb =
		wky_append_block(c->current_func, "idx_oob");
    LLVMValueRef branch=LLVMBuildCondBr(c->builder,ok,cont_bb,trap_bb);
    LLVMMetadataRef site=still_report_site(c,idx_node,"guard","index out of bounds",NULL);
    still_report_attach(c,branch,site);

	LLVMPositionBuilderAtEnd(c->builder, trap_bb);
	LLVMValueRef msg = LLVMBuildGlobalStringPtr(
		c->builder, "index out of bounds", "trap_msg");
    still_diag_location(line,&file,&line);
    LLVMValueRef file_v =
		LLVMBuildGlobalStringPtr(c->builder, file ? file : "?", "trap_file");
	LLVMValueRef args[3] = {
		msg, file_v,
		LLVMConstInt(LLVMInt32TypeInContext(ctx), line, 1)};
    LLVMValueRef call=LLVMBuildCall2(c->builder,
                   LLVMGlobalGetValueType(get_or_declare_trap_fn(c)),
                   get_or_declare_trap_fn(c), args, 3, "");
    still_report_attach(c,call,site);
	LLVMBuildUnreachable(c->builder);

	LLVMPositionBuilderAtEnd(c->builder, cont_bb);
}

// Index into a COMPUTED slice value (`argv[0][i]`, `s.data[i]`): the pair
// is already evaluated; extract data + len, bounds-check by default,
// and return the element address. Shared by get_address's NODE_INDEX.
static LLVMValueRef slice_index_addr(StillCompiler *c, ASTNode *n,
									 LLVMValueRef pair_val,
									 LLVMTypeRef elem_t,
									 LLVMTypeRef *out_type) {
	LLVMContextRef ctx = c->context;
	LLVMTypeRef i64_t = LLVMInt64TypeInContext(ctx);
	LLVMValueRef datap =
		LLVMBuildExtractValue(c->builder, pair_val, 0, "slice_data");
	LLVMValueRef slen =
		LLVMBuildExtractValue(c->builder, pair_val, 1, "slice_len");

	LLVMValueRef idx = codegen_expr(c, n->data.index.index);
	if (!n->data.index.index->data_type &&
		n->data.index.index->type == NODE_VAR_REF) {
		Scope *sv2 = scope_find(
			c, n->data.index.index->data.var_ref.name);
		if (sv2 && sv2->node && sv2->node->data_type)
			n->data.index.index->data_type = sv2->node->data_type;
	}
	Type idx64t = {0};
	idx64t.kind = TYPE_I64;
	idx = coerce_value(c, idx, n->data.index.index->data_type, i64_t,
					   &idx64t);

	int need_check = (c->bounds_check_mode != -1);
	if (need_check && c->unchecked_depth == 0) {
		LLVMValueRef ok = LLVMBuildICmp(c->builder, LLVMIntULT, idx, slen,
										"bounds_ok");
		LLVMBasicBlockRef cont_bb =
			wky_append_block(c->current_func, "idx_in_bounds");
		LLVMBasicBlockRef trap_bb =
			wky_append_block(c->current_func, "idx_oob");
		LLVMBuildCondBr(c->builder, ok, cont_bb, trap_bb);

		LLVMPositionBuilderAtEnd(c->builder, trap_bb);
		LLVMValueRef msg = LLVMBuildGlobalStringPtr(
			c->builder, "slice index out of bounds", "trap_msg");
		LLVMValueRef file_v = LLVMBuildGlobalStringPtr(
			c->builder, c->source_filename ? c->source_filename : "?",
			"trap_file");
		LLVMValueRef args[3] = {
			msg, file_v,
			LLVMConstInt(LLVMInt32TypeInContext(ctx),
						 n->line > 0 ? n->line : 0, 1)};
		LLVMBuildCall2(
			c->builder,
			LLVMGlobalGetValueType(get_or_declare_trap_fn(c)),
			get_or_declare_trap_fn(c), args, 3, "");
		LLVMBuildUnreachable(c->builder);

		LLVMPositionBuilderAtEnd(c->builder, cont_bb);
	}

	LLVMValueRef addr = LLVMBuildGEP2(c->builder, elem_t, datap, &idx, 1,
									  "elem_addr");
	if (out_type)
		*out_type = elem_t;
	return addr;
}

unsigned wky_address_alignment(StillCompiler *c, ASTNode *node) {
    if (!node) return 0;
    ASTNode *base = NULL;
    if (node->type == NODE_MEMBER_ACCESS) {
        base = node->data.member_access.object;
        Type *type = wky_expr_type(c,base);
        if (type && (type->kind == TYPE_PTR || type->kind == TYPE_AMP)) type = type->inner;
        if (type && type->kind == TYPE_STRUCT && LLVMIsPackedStruct(get_llvm_type(c,type))) return 1;
    } else if (node->type == NODE_INDEX) base = node->data.index.object;
    return base ? wky_address_alignment(c,base) : 0;
}

LLVMValueRef get_address(StillCompiler *c, ASTNode *n, LLVMTypeRef *out_type) {
    if (n->type==NODE_MEMBER_ACCESS) {
        Type *type=wky_expr_type(c,n->data.member_access.object);
        if (type && type->kind==TYPE_CHAN) {
            const char *name=n->data.member_access.member;
            const char *fields[]={"buf","cap","head","count","mask","closed"};
            int index=-1;
            for (int i=1; i<6; ++i) if (!strcmp(name,fields[i])) index=i;
            if (!strcmp(name,"buf")) {
                still_error(STILL_E_TYPE,n,"channel storage is private; use send and receive"); exit(1);
            }
            if (index<0) { still_error(STILL_E_TYPE,n,"unknown channel field `%s`",name); exit(1); }
            LLVMValueRef address=get_address(c,n->data.member_access.object,NULL);
            LLVMTypeRef llvm=get_llvm_type(c,type);
            if (out_type) *out_type=LLVMStructGetTypeAtIndex(llvm,(unsigned)index);
            return LLVMBuildStructGEP2(c->builder,llvm,address,(unsigned)index,"channel_field");
        }
    }
    LLVMValueRef managed=wky_memory_lvalue(c,n,out_type,NULL);
    if (managed) return managed;
    ASTNode *base=n->type==NODE_INDEX ? n->data.index.object : n->type==NODE_DEREF ? n->data.deref.expr :
        n->type==NODE_MEMBER_ACCESS ? n->data.member_access.object : NULL;
    Type *base_type=wky_expr_type(c,base);
    if (base_type && base_type->kind == TYPE_CALLBACK) {
        still_error(STILL_E_TYPE,n,"a callback cannot be dereferenced, indexed or used as a record");
        exit(1);
    }
    if (base_type && (base_type->kind==TYPE_PTR || base_type->kind==TYPE_AMP)) {
        int borrowed=base_type->borrowed;
        if (borrowed && n->type==NODE_INDEX) {
            long long index=0;
            borrowed=const_eval_i64(c,n->data.index.index,&index) && index==0;
        }
        if (!borrowed) wky_require_unsafe(c,n,"raw pointer access");
	}
	switch (n->type) {
	case NODE_VAR_REF: {
		Scope *s = scope_find(c, n->data.var_ref.name);
		if (!s) {
			char *v_path = get_var_path(c, n->data.var_ref.name);
			// Did-you-mean over everything visible in the current chain.
			const char *cands[33];
			int nc = 0;
			for (Scope *cur = c->scope_stack; cur && nc < 32; cur = cur->next)
				cands[nc++] = cur->name;
			cands[nc] = NULL;
			const char *alt = still_diag_closest(n->data.var_ref.name, cands);
			if (alt)
				still_diag_help("a variable with a similar name exists: `%s`",
						   get_var_path(c, alt));
			still_error_named(STILL_E_UNDEF, n, n->data.var_ref.name,
				  "cannot find variable `%s` in this scope", v_path);
			exit(1);
		}
		if (out_type)
			*out_type = s->type;
		return s->val;
	}

	case NODE_MEMBER_ACCESS: {
		// Slice builtins: `xs.len` (i64) and `xs.data` (T*). These live in
		// field slots 1 and 0 of the {data,len} pair -- no StructDef needed.
		// On a fixed array, `.data` decays to &arr[0] and `.len` is the
		// constant N.
		{
			// Slice builtins on ANY slice-typed object: `.len` is field 1,
			// `.data` is field 0. A bare var ref resolves through its scope
			// entry (address of the pair); a computed slice value
			// (`argv[0].len`, string literals) spills to an entry alloca so
			// the lvalue contract holds -- O(2) promotes it away.
			Type *vt = NULL;
			LLVMValueRef pair_addr = NULL;
			if (n->data.member_access.object->type == NODE_VAR_REF) {
				Scope *sv = scope_find(
					c, n->data.member_access.object->data.var_ref.name);
				vt = (sv && sv->node) ? sv->node->data_type : NULL;

				if (vt && vt->kind == TYPE_SLICE)
					pair_addr = sv->val;
				else
					vt = NULL;
			} else if (n->data.member_access.object->type ==
					   NODE_INDEX) {
				// Computed slices (`argv[0].len`): peel the index's element
				// type from its base -- a ptr-to-slice indexes to a slice.
				ASTNode *io = n->data.member_access.object;
				Type *base_t = io->data.index.object->data_type;
				if (!base_t &&
					io->data.index.object->type == NODE_VAR_REF) {
					Scope *sb = scope_find(
						c,
						io->data.index.object->data.var_ref.name);
					base_t = (sb && sb->node) ? sb->node->data_type
											  : NULL;
				}
				if (base_t && (base_t->kind == TYPE_PTR ||
							   base_t->kind == TYPE_SLICE) &&
					base_t->inner && base_t->inner->kind == TYPE_SLICE) {
					vt = base_t->inner;
					LLVMValueRef pair_val =
						value_of_lvalue(c, io);
					pair_addr = create_entry_block_alloca(
						c, LLVMTypeOf(pair_val), "slice_pair_tmp");
					LLVMBuildStore(c->builder, pair_val, pair_addr);
				}
			} else if (n->data.member_access.object->data_type &&
					   n->data.member_access.object->data_type->kind ==
						   TYPE_SLICE &&
					   (strcmp(n->data.member_access.member, "len") == 0 ||
						strcmp(n->data.member_access.member, "data") ==
							0)) {
				vt = n->data.member_access.object->data_type;
				LLVMValueRef pair_val =
					codegen_expr(c, n->data.member_access.object);
				pair_addr = create_entry_block_alloca(
					c, LLVMTypeOf(pair_val), "slice_pair_tmp");
				LLVMBuildStore(c->builder, pair_val, pair_addr);
			}
			if (vt && pair_addr) {
				int slot = strcmp(n->data.member_access.member, "len") == 0
							   ? 1
							   : 0;
				LLVMTypeRef slice_t = get_llvm_type(c, vt);
				LLVMValueRef fld = LLVMBuildStructGEP2(
					c->builder, slice_t, pair_addr, slot, "slice_fld");
				if (out_type) {
					if (slot == 0) {
						LLVMTypeRef elem =
							get_llvm_type(c, vt->inner);
						*out_type = LLVMPointerType(elem, 0);
					} else {
						*out_type =
							LLVMInt64TypeInContext(c->context);
					}
				}
				return fld;
			}
		}
		{
			Scope *sva2 = NULL;
			Type *vta = n->data.member_access.object->data_type;
			if (!vta && n->data.member_access.object->type == NODE_VAR_REF) {
				sva2 = scope_find(
					c, n->data.member_access.object->data.var_ref.name);
				vta = (sva2 && sva2->node) ? sva2->node->data_type : NULL;
			}
			if (vta && vta->kind == TYPE_ARRAY &&
				(strcmp(n->data.member_access.member, "len") == 0 ||
				 strcmp(n->data.member_access.member, "data") == 0)) {
				if (strcmp(n->data.member_access.member, "data") == 0) {
					wky_require_mutable(c,n->data.member_access.object);
					// An array has no pointer field: build one in an entry
					// alloca holding &arr[0] so the lvalue contract holds
					// (callers load through the returned address). -O2
					// promotes the alloca into a register.
					LLVMTypeRef ignored;
					LLVMValueRef arr_addr =
						get_address(c,
									n->data.member_access.object,
									&ignored);
					LLVMTypeRef elem = get_llvm_type(c, vta->inner);
                    if (wky_address_alignment(c,n->data.member_access.object) &&
                        LLVMABIAlignmentOfType(c->target_data,elem) > 1) {
                        still_error(STILL_E_TYPE,n,"a packed array cannot supply an aligned pointer"); exit(1);
                    }
					LLVMTypeRef ptr_t = LLVMPointerType(elem, 0);
					LLVMValueRef data = LLVMBuildGEP2(
						c->builder, elem, arr_addr,
						(LLVMValueRef[]){LLVMConstInt(
							LLVMInt64TypeInContext(c->context), 0,
							0)},
						1, "arr_data");
					LLVMValueRef slot = create_entry_block_alloca(
						c, ptr_t, "arr_data_slot");
					LLVMBuildStore(c->builder, data, slot);
					if (out_type)
						*out_type = ptr_t;
					return slot;
				}
				if (strcmp(n->data.member_access.member, "len") == 0) {
					// Constant length: materialize an alloca holding N so
					// the lvalue contract (return storage) holds.
					LLVMValueRef len_alloca = create_entry_block_alloca(
						c, LLVMInt64TypeInContext(c->context),
						"arr_len_tmp");
					LLVMBuildStore(
						c->builder,
						LLVMConstInt(
							LLVMInt64TypeInContext(c->context),
							(unsigned long long)vta->array_len, 0),
						len_alloca);
					if (out_type)
						*out_type =
							LLVMInt64TypeInContext(c->context);
					return len_alloca;
				}
			}
		}

		LLVMTypeRef container_type = NULL;
		LLVMValueRef ptr =
			get_address(c, n->data.member_access.object, &container_type);
		if (!ptr && n->data.member_access.object->data_type) {
            if (wky_contains_managed(c,n->data.member_access.object->data_type,1)) {
                still_error(STILL_E_OWNERSHIP,n,"bind an owned temporary before accessing its fields");
                exit(1);
            }
			// Rvalue base (`Vec.new(1,2).x`): evaluate the object to a
			// value, spill to a temp alloca, and address through it. The
			// optimizer promotes the temp away -- zero cost over direct
			// field extraction.
			LLVMTypeRef obj_t =
				get_llvm_type(c, n->data.member_access.object->data_type);
			LLVMValueRef tmp = create_entry_block_alloca(
				c, obj_t, "rval_base");
			LLVMValueRef val =
				codegen_expr(c, n->data.member_access.object);
			LLVMBuildStore(c->builder, val, tmp);
			ptr = tmp;
			container_type = obj_t;
		}
		if (!ptr && n->data.member_access.object->type == NODE_VAR_REF) {
			char mangled[256];
			snprintf(mangled, sizeof(mangled), "%s__%s",
					 n->data.member_access.object->data.var_ref.name,
					 n->data.member_access.member);
			Scope *asv = scope_find(c, mangled);
			if (asv) {
				if (out_type)
					*out_type = asv->type;
				return asv->val;
			}
		}
		if (!ptr || !container_type) {
			still_error(STILL_E_SEMANTIC, n,
				 "failed to resolve member access base"); // internal
			exit(1);
		}

		// `ptr` is a pointer to the container storage. If the container is
		// itself addressed through a pointer (e.g. `p->x` where the deref
		// already yielded the pointee address), the container type is the
		// struct and we GEP straight through `ptr`. The pointee type comes
		// from the AST -- LLVM 21 pointers are opaque, so there is no
		// element type to read off the pointer itself.
		LLVMTypeRef struct_t = container_type;
		Type *container_ast =
			n->data.member_access.object->data_type;
		if (!container_ast &&
			n->data.member_access.object->type == NODE_VAR_REF) {
			Scope *cs =
				scope_find(c, n->data.member_access.object->data.var_ref.name);
			container_ast = (cs && cs->node) ? cs->node->data_type : NULL;
		}
		if (LLVMGetTypeKind(struct_t) == LLVMPointerTypeKind) {
			ptr = LLVMBuildLoad2(c->builder, container_type, ptr, "auto_deref");
			if (container_ast &&
				(container_ast->kind == TYPE_PTR ||
				 container_ast->kind == TYPE_AMP) &&
				container_ast->inner)
				struct_t = get_llvm_type(c, container_ast->inner);
			else
				struct_t = LLVMGetElementType(struct_t);
		}

		// Direct field first. Miss falls back to embedding promotion
		// (IDEAS 3): `e.name` on `struct Employee { Person; u32 badge; }`
		// resolves as e.Person.name -- one extra constant-offset GEP per
		// hop, which the optimizer folds into a single displacement.
		// The loop handles multi-level embeds (`o.Mid.Inner`-style).
		int hops = 0;
		while (!has_direct_field(c, struct_t,
								 n->data.member_access.member)) {
			int mid_idx = -1, inner_idx = -1;
			(void)inner_idx;
			if (!try_promoted_field(c, struct_t,
									n->data.member_access.member,
									&mid_idx, &inner_idx))
				break;
			StructDef *mid_sd = find_struct_def_pub(c, struct_t);
			unsigned mid_llvm = mid_sd ? mid_sd->fields[mid_idx].llvm_index : (unsigned)mid_idx;
			LLVMValueRef mid_addr = LLVMBuildStructGEP2(
				c->builder, struct_t, ptr, mid_llvm, "emb_base");
			ptr = mid_addr;
			struct_t = LLVMStructGetTypeAtIndex(
				struct_t, mid_llvm);
			hops++;
			if (hops > 16)
				break; // embedding cycles cannot exist in finite types
		}
		StructDef *maybe_union = find_struct_def_pub(c, struct_t);
		if (maybe_union && maybe_union->declaration->data.struct_decl.is_c_union) {
			wky_require_unsafe(c, n, "accessing a C union member");
			if (out_type)
				*out_type = get_field_type(c, struct_t, n->data.member_access.member);
			return ptr;
		}
		int idx = get_field_index(c, struct_t, n->data.member_access.member);
		unsigned llvm_idx = maybe_union ? maybe_union->fields[idx].llvm_index : (unsigned)idx;
		LLVMValueRef field_addr =
			LLVMBuildStructGEP2(c->builder, struct_t, ptr, llvm_idx, "fld_addr");
		if (out_type)
			*out_type =
				get_field_type(c, struct_t, n->data.member_access.member);
		return field_addr;
	}

	case NODE_INDEX: {
		// a[i] where `a` is an array (alloca) or pointer. GEP with the
		// element type; no load of the base is needed for arrays.
        Type *array_ast=wky_expr_type(c,n->data.index.object);
        if (array_ast && array_ast->kind==TYPE_ARRAY) {
            LLVMTypeRef array_type=NULL;
            LLVMValueRef array=get_address(c,n->data.index.object,&array_type);
            if (!array) {
                if (wky_contains_managed(c,array_ast,1)) {
                    still_error(STILL_E_OWNERSHIP,n,"bind an owned temporary before indexing it");
                    exit(1);
                }
                LLVMValueRef value=codegen_expr(c,n->data.index.object);
                array_type=LLVMTypeOf(value);
                array=create_entry_block_alloca(c,array_type,"array_temporary");
                LLVMBuildStore(c->builder,value,array);
            }
            LLVMTypeRef i64=LLVMInt64TypeInContext(c->context);
            LLVMValueRef index=codegen_expr(c,n->data.index.index);
            index=coerce_value(c,index,wky_expr_type(c,n->data.index.index),i64,NULL);
            if (c->bounds_check_mode!=-1)
                emit_bounds_check(c,n->data.index.index,index,array_ast->array_len,c->source_filename,n->line);
            LLVMValueRef indices[]={LLVMConstInt(i64,0,0),index};
            n->data_type=array_ast->inner;
            if (out_type) *out_type=get_llvm_type(c,array_ast->inner);
            return LLVMBuildGEP2(c->builder,array_type,array,indices,2,"array_element");
        }
		LLVMTypeRef elem_type = NULL;
		if (n->data_type)
			elem_type = get_llvm_type(c, n->data_type);

		ASTNode *obj = n->data.index.object;
		// Indexing a SLICE-typed expression (`argv[0][0]`): the data
		// pointer is extracted from the pair and GEP-ed directly -- GEP
		// through the pair value itself would be invalid IR.
		if (obj->type != NODE_VAR_REF) {
			Type *ot = obj->data_type;
			if (!ot && obj->type == NODE_MEMBER_ACCESS)
				ot = obj->data_type;
			if (ot && ot->kind == TYPE_SLICE) {
				LLVMValueRef pair_val = value_of_lvalue(c, obj);
				return slice_index_addr(c, n, pair_val,
										get_llvm_type(c, ot->inner),
										out_type);
			}
		}
		LLVMValueRef base;
		LLVMTypeRef elem = elem_type;

		// Slice indexing xs[i]: load {data,len}, bounds-check against len
		// by default, then GEP data[i]. Proven checks are folded away --
		// the load of data and one GEP, same as a pointer index.
		Scope *s_slice =
			(obj->type == NODE_VAR_REF)
				? scope_find(c, obj->data.var_ref.name)
				: NULL;
		Type *obj_ast =
			(s_slice && s_slice->node) ? s_slice->node->data_type : NULL;
		if (obj_ast && obj_ast->kind == TYPE_SLICE) {
			LLVMContextRef ctx = c->context;
			LLVMTypeRef i64_t = LLVMInt64TypeInContext(ctx);
			LLVMTypeRef slice_t = get_llvm_type(c, obj_ast);
			LLVMTypeRef elem = get_llvm_type(c, obj_ast->inner);
			LLVMTypeRef ptr_t = LLVMPointerType(elem, 0);

			LLVMValueRef data_p = LLVMBuildStructGEP2(
				c->builder, slice_t, s_slice->val, 0, "slice_data_ptr");
			LLVMValueRef datap =
				LLVMBuildLoad2(c->builder, ptr_t, data_p, "slice_data");
			attach_tbaa(c, datap, ptr_t);

			LLVMValueRef idx = codegen_expr(c, n->data.index.index);
			if (!n->data.index.index->data_type &&
				n->data.index.index->type == NODE_VAR_REF) {
				Scope *sv2 = scope_find(
					c, n->data.index.index->data.var_ref.name);
				if (sv2 && sv2->node && sv2->node->data_type)
					n->data.index.index->data_type = sv2->node->data_type;
			}
			Type idx64t = {0};
			idx64t.kind = TYPE_I64;
			idx = coerce_value(c, idx, n->data.index.index->data_type,
							   i64_t, &idx64t);

			int need_check = (c->bounds_check_mode != -1);
			if (need_check && c->unchecked_depth == 0) {
				// Dynamic-length twin of emit_bounds_check: trap when
				// idx >= slice.len. Release never reaches this branch,
				// and `unchecked {}` suppresses it everywhere.
				LLVMValueRef len_p = LLVMBuildStructGEP2(
					c->builder, slice_t, s_slice->val, 1,
					"slice_len_ptr");
				LLVMValueRef slen =
					LLVMBuildLoad2(c->builder, i64_t, len_p, "slice_len");
				attach_tbaa(c, slen, i64_t);
				LLVMValueRef ok = LLVMBuildICmp(
					c->builder, LLVMIntULT, idx, slen, "bounds_ok");
				LLVMBasicBlockRef cont_bb = wky_append_block(
					c->current_func, "idx_in_bounds");
				LLVMBasicBlockRef trap_bb = wky_append_block(
					c->current_func, "idx_oob");
				LLVMBuildCondBr(c->builder, ok, cont_bb, trap_bb);

				LLVMPositionBuilderAtEnd(c->builder, trap_bb);
				LLVMValueRef msg = LLVMBuildGlobalStringPtr(
					c->builder, "slice index out of bounds", "trap_msg");
				LLVMValueRef file_v = LLVMBuildGlobalStringPtr(
					c->builder, c->source_filename ? c->source_filename : "?",
					"trap_file");
				LLVMValueRef args[3] = {
					msg, file_v,
					LLVMConstInt(LLVMInt32TypeInContext(ctx),
								 n->line > 0 ? n->line : 0, 1)};
				LLVMBuildCall2(
					c->builder,
					LLVMGlobalGetValueType(get_or_declare_trap_fn(c)),
					get_or_declare_trap_fn(c), args, 3, "");
				LLVMBuildUnreachable(c->builder);

				LLVMPositionBuilderAtEnd(c->builder, cont_bb);
			}

			LLVMValueRef addr = LLVMBuildGEP2(c->builder, elem, datap,
											  &idx, 1, "elem_addr");
			if (out_type)
				*out_type = elem;
			return addr;
		}

		if (obj->type == NODE_VAR_REF) {
			// Direct storage access: arrays are allocas, pointers are
			// allocas holding T*. Either way GEP works without loading the
			// base first -- LLVM lowers both forms.
			Scope *s = scope_find(c, obj->data.var_ref.name);
			if (!s) {
				char *v_path = get_var_path(c, obj->data.var_ref.name);
				const char *cands[33];
				int nc = 0;
				for (Scope *cur = c->scope_stack; cur && nc < 32;
					 cur = cur->next)
					cands[nc++] = cur->name;
				cands[nc] = NULL;
				const char *alt =
					still_diag_closest(obj->data.var_ref.name, cands);
				if (alt)
					still_diag_help(
						"a variable with a similar name exists: `%s`",
						get_var_path(c, alt));
				still_error_named(STILL_E_UNDEF, n, obj->data.var_ref.name,
					  "cannot find variable `%s` in this scope", v_path);
				exit(1);
			}
			base = s->val;
			if (!elem) {
				// Element type must come from the AST declaration:
				// LLVM 21 pointers are opaque, so LLVMGetElementType on
				// a pointer value is invalid and yields garbage.
				LLVMTypeRef st = s->type;
				Type *st_ast = (s->node && s->node->data_type)
								   ? s->node->data_type
								   : NULL;
				if (LLVMGetTypeKind(st) == LLVMArrayTypeKind)
					elem = LLVMGetElementType(st);
				else if (st_ast &&
						 (st_ast->kind == TYPE_PTR || st_ast->kind == TYPE_AMP))
					elem = st_ast->inner ? get_llvm_type(c, st_ast->inner)
										 : LLVMInt8TypeInContext(c->context);
				else if (st_ast && st_ast->kind == TYPE_ARRAY)
					elem = st_ast->inner ? get_llvm_type(c, st_ast->inner)
										 : LLVMInt32TypeInContext(c->context);
			}
			// A pointer variable's storage holds the T*; the indexed
			// object lives behind that pointer, so load it first. Array
			// allocas index directly (base stays the alloca).
			if (LLVMGetTypeKind(s->type) != LLVMArrayTypeKind) {
				LLVMTypeRef ptr_t = LLVMPointerType(elem, 0);
				base =
					LLVMBuildLoad2(c->builder, ptr_t, base, "idx_base");
			}
		} else if (obj->type == NODE_MEMBER_ACCESS) {
			// `ps.x[i]`: resolve the FIELD'S ADDRESS (a GEP into the
			// struct) and index from there. Loading the whole array value
			// first would leave a non-pointer GEP base.
			LLVMTypeRef fld_ty = NULL;
			LLVMValueRef fld_addr =
				get_address(c, obj, &fld_ty);
			if (fld_addr && LLVMGetTypeKind(fld_ty) == LLVMArrayTypeKind) {
				elem = LLVMGetElementType(fld_ty);
				base = fld_addr; // arrays index directly, like allocas
			} else {
				base = value_of_lvalue(c, obj);
			}
		} else {
			// Complex base: resolve its address, then load if it's a
			// pointer-to-pointer situation.
			LLVMTypeRef obj_val_ty = NULL;
			base = value_of_lvalue(c, obj);
			(void)obj_val_ty;
		}

		if (!elem)
			elem = LLVMInt32TypeInContext(c->context);

		LLVMValueRef idx = codegen_expr(c, n->data.index.index);
		// Bare VAR_REF indices carry no parser-side type; stamp it from
		// the declaration so sext/zext matches its signedness (a zext'd
		// `i32 i` blocks induction-variable analysis and kills
		// vectorization of the surrounding loop). The i64 destination is
		// marked signed so a signed index widens with sext.
		if (!n->data.index.index->data_type &&
			n->data.index.index->type == NODE_VAR_REF) {
			Scope *sv =
				scope_find(c, n->data.index.index->data.var_ref.name);
			if (sv && sv->node && sv->node->data_type)
				n->data.index.index->data_type = sv->node->data_type;
		}
		Type idx64 = {0};
		idx64.kind = TYPE_I64;
		idx = coerce_value(c, idx, n->data.index.index->data_type,
						   LLVMInt64TypeInContext(c->context), &idx64);

		// Debug builds trap on out-of-bounds fixed-array indexing. The
		// bound comes from the AST declaration ([N]T), not LLVM -- opaque
		// pointers carry no length.
		int need_check = (c->bounds_check_mode != -1);
		if (need_check && obj->type == NODE_VAR_REF) {
			Scope *s_chk = scope_find(c, obj->data.var_ref.name);
			if (s_chk && s_chk->node && s_chk->node->data_type &&
				s_chk->node->data_type->kind == TYPE_ARRAY) {
				emit_bounds_check(c, n->data.index.index, idx,
								  s_chk->node->data_type->array_len,
								  c->source_filename, n->line);
			}
		}

		LLVMValueRef addr =
			LLVMBuildGEP2(c->builder, elem, base, &idx, 1, "elem_addr");
		if (out_type)
			*out_type = elem;
		return addr;
	}

	case NODE_DEREF: {
		// Load the pointer value out of the inner lvalue's storage. The
		// inner storage holds a T*; loading it yields the address of the T.
		LLVMTypeRef inner_storage_type = NULL;
		LLVMValueRef inner_addr =
			get_address(c, n->data.deref.expr, &inner_storage_type);

		// The pointee type must come from AST info. LLVM 21 pointers are
		// opaque, so there is no LLVM-level pointee type to peel -- the
		// old shape-recovery path read garbage off opaque pointers.
		Type *val_ast = deref_value_type(c, n);
		LLVMTypeRef pointee = val_ast ? get_llvm_type(c, val_ast) : NULL;
		if (!pointee)
			pointee = LLVMInt8TypeInContext(c->context);
		if (!pointee)
			pointee = LLVMInt32TypeInContext(c->context);

        LLVMTypeRef ptr_t = LLVMPointerType(pointee, 0);
        LLVMValueRef loaded;
        if (inner_addr) {
            loaded=LLVMBuildLoad2(c->builder,ptr_t,inner_addr,"deref_ptr");
            attach_tbaa(c,loaded,ptr_t);
        } else {
            loaded=codegen_expr(c,n->data.deref.expr);
            if (!loaded || LLVMGetTypeKind(LLVMTypeOf(loaded))!=LLVMPointerTypeKind) {
                still_error(STILL_E_TYPE,n,"dereference requires a pointer value"); exit(1);
            }
        }

		if (out_type)
			*out_type = pointee;
		return loaded;
	}

	default:
		return NULL;
	}
}

// Rvalue evaluation for lvalue-shaped nodes. Loads exactly once from the
// resolved address; `&x` (NODE_AMP) is the address itself, no load.
LLVMValueRef value_of_lvalue(StillCompiler *c, ASTNode *n) {
    if (n->type==NODE_VAR_REF) {
        Scope *s=scope_find(c,n->data.var_ref.name);
        if (s && s->node && s->node->type==NODE_VAR_DECL && s->node->data.var_decl.is_orbit)
            return wky_orbit_value(c,s);
    }
    if (wky_contains_managed(c,wky_expr_type(c, n),1) || (wky_expr_type(c,n) && wky_expr_type(c,n)->kind==TYPE_HANDLE)) {
		still_error(STILL_E_TYPE, n, "an owner cannot be copied; use move, ref_of, or clone");
		exit(1);
	}
	if (n->type == NODE_AMP) {
        LLVMValueRef callback = wky_c_callback_address(c,n);
        if (callback) return callback;
		wky_require_mutable(c,n->data.deref.expr);
		ASTNode *base = n->data.deref.expr;
		while (base && (base->type == NODE_INDEX || base->type == NODE_DEREF || base->type == NODE_MEMBER_ACCESS)) {
			base = base->type == NODE_INDEX ? base->data.index.object :
				base->type == NODE_DEREF ? base->data.deref.expr : base->data.member_access.object;
			if (wky_is_managed(wky_expr_type(c, base))) break;
		}
		if (wky_contains_managed(c, wky_expr_type(c, base), 0)) {
			still_error(STILL_E_TYPE, n, "managed storage cannot decay to a raw pointer; use ref_of or ref_slice");
			exit(1);
		}
		LLVMTypeRef addr_type = NULL;
		LLVMValueRef addr = get_address(c, n->data.deref.expr, &addr_type);
        if (wky_address_alignment(c,n->data.deref.expr) && addr_type && LLVMABIAlignmentOfType(c->target_data,addr_type) > 1) {
            still_error(STILL_E_TYPE,n,"a packed field cannot supply an aligned pointer"); exit(1);
        }
		if (!addr) {
			still_error(STILL_E_ARGS, n, "cannot take address of a non-lvalue");
			exit(1);
		}
		return addr;
	}

	LLVMTypeRef val_type = NULL;
	LLVMValueRef addr = get_address(c, n, &val_type);
	if (!addr || !val_type) {
		still_error(STILL_E_SEMANTIC, n, "failed to resolve lvalue"); // internal
		exit(1);
	}

    if (wky_contains_managed(c,wky_expr_type(c,n),1)) {
        still_error(STILL_E_TYPE,n,"an owned value cannot be copied; use move, ref_of, or clone");
        exit(1);
    }
    LLVMValueRef val = LLVMBuildLoad2(c->builder, val_type, addr, "load");
    unsigned alignment = wky_address_alignment(c,n);
    if (alignment) LLVMSetAlignment(val,alignment);
	attach_tbaa(c, val, val_type);
	return val;
}
