#include "backend/internal.h"

/* Byte views retain their length and evaluate their source once. Only calls
 * produced by the parser may use this synthetic operation. */
LLVMValueRef codegen_print_view(StillCompiler *c, ASTNode *n) {
	ASTNode *arg = n->data.call.args;
	Type *type = wky_resolve_type(c, wky_expr_type(c, arg));
	LLVMTypeRef i64 = LLVMInt64TypeInContext(c->context);
	LLVMValueRef data, length;
	if (type && type->kind == TYPE_ARRAY) {
		LLVMValueRef storage = NULL;
		LLVMTypeRef array_type = get_llvm_type(c, type);
		if (arg->type == NODE_VAR_REF) {
			Scope *scope = scope_find(c, arg->data.var_ref.name);
			if (scope && scope->node && !(scope->node->type == NODE_VAR_DECL &&
			    scope->node->data.var_decl.is_orbit))
				storage = get_address(c, arg, NULL);
		}
		if (!storage) {
			LLVMValueRef value = codegen_expr(c, arg);
			storage = create_entry_block_alloca(c, array_type, "print_array");
			LLVMBuildStore(c->builder, value, storage);
		}
		LLVMValueRef indices[] = {LLVMConstInt(i64, 0, 0), LLVMConstInt(i64, 0, 0)};
		data = LLVMBuildGEP2(c->builder, array_type, storage, indices, 2, "print_data");
		length = LLVMConstInt(i64, type->array_len, 0);
	} else {
		LLVMValueRef view = codegen_expr(c, arg);
		data = LLVMBuildExtractValue(c->builder, view, 0, "print_data");
		length = LLVMBuildExtractValue(c->builder, view, 1, "print_length");
	}
	LLVMValueRef fn = declare_wky_runtime_fn(c, "__wky_print_str");
	LLVMValueRef args[] = {data, length};
	return LLVMBuildCall2(c->builder, LLVMGlobalGetValueType(fn), fn, args, 2, "");
}

// Resolve the callee of a call expression to a module-level function name.
// Handles plain calls (`foo()`), stdc passthrough (`stdc.printf`),
// type-qualified calls (`User__add`) and method sugar already mangled by
// the parser.
static LLVMValueRef resolve_callee(StillCompiler *c, ASTNode *callee, const char **out) {
	*out = "";
	if (callee->type == NODE_VAR_REF) {
		*out=callee->data.var_ref.name;
	} else if (callee->type == NODE_MEMBER_ACCESS) {
		ASTNode *obj = callee->data.member_access.object;
		const char *member = callee->data.member_access.member;
		// std.* / std.*.* functions live in the module under their bare
		// leaf name (`exit`, `puts`); resolve straight past the namespace.
		// Walk down through nested member access to find the root; any
		// path rooted at `std` names a std function.
		if (obj->type == NODE_MEMBER_ACCESS || obj->type == NODE_VAR_REF) {
			ASTNode *root = obj;
			while (root->type == NODE_MEMBER_ACCESS)
				root = root->data.member_access.object;
			if (root->type == NODE_VAR_REF &&
				strcmp(root->data.var_ref.name, "std") == 0) {
				// Not declared yet: hand back the bare leaf name so the
				// call site maps it to its exact prototype.
				*out=member;
				return LLVMGetNamedFunction(c->module,member);
			}
		}
		if (obj->type == NODE_VAR_REF &&
			strcmp(obj->data.var_ref.name, "stdc") == 0) {
			*out=member;
		} else {
			const char *prefix=obj->type==NODE_VAR_REF ? obj->data.var_ref.name : resolve_type_name(c,obj);
			if (!prefix) return NULL;
			size_t length=strlen(prefix)+strlen(member)+3;
			char *qualified=arena_alloc(c->arena,length);
			snprintf(qualified,length,"%s__%s",prefix,member);
			*out=qualified;
		}
	} else {
		return NULL;
	}
	return LLVMGetNamedFunction(c->module, *out);
}

LLVMValueRef wky_codegen_call(StillCompiler *c, ASTNode *n) {
        if (n->data.call.interface_method) return wky_dynamic_interface_call(c,n);
        if (n->data.call.interface_methods) return wky_codegen_interface_value(c,n);
        Type *callee_type = n->data.call.callee->data_type;
        if (callee_type && callee_type->kind == TYPE_CALLBACK) return wky_c_callback_call(c,n,callee_type);
		const char *func_name;
		LLVMValueRef fn = resolve_callee(c,n->data.call.callee,&func_name);
		if (n->data.call.compiler_generated && !strcmp(func_name, "__wky_print_view"))
			return codegen_print_view(c, n);
		if (n->data.call.compiler_generated && !strcmp(func_name, "__wky_print_cstr") &&
		    n->data.call.args->type != NODE_STRING_LIT)
			wky_require_unsafe(c, n, "printing a raw C string");
		LLVMValueRef fallible=wky_result_builtin(c,n,func_name);
		if (fallible) return fallible;
		LLVMValueRef numeric = wky_numeric_builtin(c, n, func_name);
        if (numeric) return numeric;
		LLVMValueRef managed = wky_memory_builtin(c, n, func_name);
		if (managed) return managed;
		if (!strncmp(func_name, "__wky_mem_", sizeof("__wky_mem_") - 1)) {
			still_error(STILL_E_SCOPE, n, "managed runtime entry points are reserved for the compiler");
			exit(1);
		}

		if (!fn) fn=wky_generic_function(c,n,func_name);

		// Overload resolution (IDEAS 1.x): when the bare name belongs to an
		// overload set, pick the declaration whose param types match the
		// argument types exactly and retarget the call to its mangled symbol.
		if (!fn && is_overloaded_name(c, func_name)) {
			const char *mangled =
				resolve_overload(c, n, func_name, n->data.call.args);
			if (mangled)
				fn = LLVMGetNamedFunction(c->module, mangled);
		}

		// Built-in reductions (sum/max/min/dot) and saturating narrow-int
		// ops (qadd/qsub/qmul) intercept before ordinary function
		// resolution. Reductions need array/slice args of a numeric element
		// type; sat ops take two narrow ints. Anything else falls through
		// to normal resolution and the usual "undefined function" path.
		if (!fn && (strcmp(func_name, "qadd") == 0 ||
					strcmp(func_name, "qsub") == 0 ||
					strcmp(func_name, "qmul") == 0)) {
			int arity = 0;
			for (ASTNode *a = n->data.call.args; a; a = a->next)
				arity++;
			if (arity == 2) {
				ASTNode *la = n->data.call.args;
				ASTNode *ra = la->next;
				LLVMValueRef lv = codegen_expr(c, la);
				LLVMValueRef rv = codegen_expr(c, ra);
				Type *lt = la->data_type, *rt = ra->data_type;
				if (!lt && la->type == NODE_VAR_REF) {
					Scope *sv = scope_find(c, la->data.var_ref.name);
					if (sv && sv->node && sv->node->data_type)
						lt = sv->node->data_type;
				}
				if (!rt && ra->type == NODE_VAR_REF) {
					Scope *sv = scope_find(c, ra->data.var_ref.name);
					if (sv && sv->node && sv->node->data_type)
						rt = sv->node->data_type;
				}
				// Both operands must be the SAME narrow type.
				Type *et = (lt && rt && lt->kind == rt->kind) ? lt : NULL;
				LLVMValueRef sat =
					et ? wky_build_sat_op(c, func_name, et, lv, rv) : NULL;
				if (sat)
					return sat;
			}
			// fall through: user-defined qadd or mismatched types.
		}
		LLVMValueRef channel=wky_channel_builtin(c,n,func_name);
		if (channel) return channel;

		if (!fn && (strcmp(func_name, "sum") == 0 ||
					strcmp(func_name, "max") == 0 ||
					strcmp(func_name, "min") == 0 ||
					strcmp(func_name, "dot") == 0)) {
			int arity = 0;
			for (ASTNode *a = n->data.call.args; a; a = a->next)
				arity++;
			int want = (strcmp(func_name, "dot") == 0) ? 2 : 1;
			if (arity == want) {
				Type *coll = NULL;
				LLVMValueRef views[2] = {NULL, NULL};
				int ok = 1, ai = 0;
				for (ASTNode *a = n->data.call.args; a; a = a->next, ai++) {
					Type *at = a->data_type;
					if (!at && a->type == NODE_VAR_REF) {
						Scope *sv =
							scope_find(c, a->data.var_ref.name);
						if (sv && sv->node && sv->node->data_type)
							at = sv->node->data_type;
					}
					if (!at || (at->kind != TYPE_ARRAY &&
								at->kind != TYPE_SLICE)) {
						ok = 0;
						break;
					}
					if (!coll)
						coll = at->inner ? at->inner : at;
					else if (at->inner &&
							 at->inner->kind != coll->kind)
						ok = 0; // dot over mismatched element types
					if (ok) {
						// Build the {ptr,len} view. Arrays: GEP elem 0 of
						// the ORIGINAL storage -- never spill a 1MB array
						// per call. Slices: pass the pair value through.
						LLVMTypeRef elem =
							get_llvm_type(c, at->inner);
						Type slice_t = {0};
						slice_t.kind = TYPE_SLICE;
						slice_t.inner = at->inner;
						LLVMTypeRef slice_ll =
							get_llvm_type(c, &slice_t);
						if (at->kind == TYPE_ARRAY) {
							Scope *sv0 = NULL;
							if (a->type == NODE_VAR_REF)
								sv0 = scope_find(
									c, a->data.var_ref.name);
							LLVMTypeRef addr_t = NULL;
							LLVMValueRef addr =
								sv0 ? sv0->val
									: get_address(c, a, &addr_t);
							LLVMValueRef data = LLVMBuildGEP2(
								c->builder, elem, addr,
								(LLVMValueRef[]){LLVMConstInt(
									LLVMInt64TypeInContext(
										c->context), 0, 0)},
								1, "view_data");
							LLVMValueRef view = LLVMGetUndef(slice_ll);
							view = LLVMBuildInsertValue(
								c->builder, view, data, 0,
								"view_ins_data");
							view = LLVMBuildInsertValue(
								c->builder, view,
								LLVMConstInt(
									LLVMInt64TypeInContext(c->context),
									(unsigned long long)at->array_len,
									0),
								1, "view_ins_len");
							views[ai] = view;
						} else {
							// Slice arg: already a {ptr,i64} value.
							views[ai] = value_of_lvalue(c, a);
						}
					}
				}
				if (ok && coll && coll->kind >= TYPE_I8 &&
					coll->kind <= TYPE_F64) {
					// Emit the specialized reduction, then extract data
					// pointer + length from each view and call it.
					//
					// The emitter switches the builder into its own new
					// function; remember where the CALLER was building so
					// the call lands in the caller's block, not in the
					// intrinsic's exit.
					LLVMBasicBlockRef caller_bb =
						LLVMGetInsertBlock(c->builder);
					LLVMValueRef bfn = wky_emit_reduction_fn(
						c, func_name, coll, want);
					LLVMPositionBuilderAtEnd(c->builder, caller_bb);
					LLVMTypeRef bfn_t = LLVMGlobalGetValueType(bfn);
					// extractvalue on a {ptr,i64} first-class value
					// yields the fields directly -- no memory ops.
					LLVMValueRef call_args[4] = {NULL, NULL, NULL, NULL};
					for (int vi = 0; vi < want; vi++) {
						call_args[vi * 2] = LLVMBuildExtractValue(
							c->builder, views[vi], 0, "d");
						call_args[vi * 2 + 1] = LLVMBuildExtractValue(
							c->builder, views[vi], 1, "len");
					}
					return LLVMBuildCall2(c->builder, bfn_t, bfn,
										  call_args, want * 2, "red");
				}
			}
			// Wrong shape/type for a builtin: fall through to normal
			// resolution so user-defined sum(x) etc still work.
		}
		if (!fn) {
			if ((fn = declare_wky_runtime_fn(c, func_name)) != NULL) {
				// Internal Whisky runtime I/O helper
			} else if (strcmp(func_name, "printf") == 0) {
				LLVMTypeRef args[] = {
					LLVMPointerType(LLVMInt8TypeInContext(c->context), 0)};
				fn = LLVMAddFunction(
					c->module, "printf",
					LLVMFunctionType(LLVMInt32TypeInContext(c->context), args,
									 1, 1));
			} else if (strcmp(func_name, "malloc") == 0) {
				fn = c->malloc_fn;
			} else if (strcmp(func_name, "free") == 0) {
				fn = c->free_fn;
			} else if (n->data.call.callee->type == NODE_MEMBER_ACCESS &&
					   n->data.call.callee->data.member_access.object
						   ->type == NODE_MEMBER_ACCESS) {
				// Two-level namespace call (`std.io.puts`) with the leaf
				// name in func_name: rebuild the dotted path from the AST
				// when it is rooted at std and try the exact table.
				ASTNode *mid =
					n->data.call.callee->data.member_access.object;
				if (mid && mid->data.member_access.object &&
					mid->data.member_access.object->type == NODE_VAR_REF &&
					strcmp(mid->data.member_access.object->data.var_ref.name,
						   "std") == 0 && mid->data.member_access.member) {
					char qual[256];
					snprintf(qual, sizeof(qual), "std.%s.%s",
							 mid->data.member_access.member,
							 n->data.call.callee->data.member_access.member);
					fn = declare_std_fn(c, qual);
					if (!fn) {
						still_error(STILL_E_UNDEF, n,
							 "unknown std function `%s`", qual);
						exit(1);
					}
				}
			} else if (strcmp(func_name, "exit") == 0) {
				fn = declare_std_fn(c, "std.process.exit");
			} else if (strcmp(func_name, "puts") == 0 ||
					   strcmp(func_name, "eputs") == 0) {
				// `puts` bare resolves through libc; `std.io.puts` is the
				// same libc symbol reached via the std namespace.
				fn = declare_libc_fn(c, func_name);
				if (!fn)
					fn = declare_std_fn(
						c, func_name[0] == 'e' ? "std.io.eputs"
											   : "std.io.puts");
			} else if ((fn = declare_libc_fn(c, func_name)) != NULL) {
				// Bare calls of known libc functions (`strlen(s)` etc.)
				// work like stdc.strlen -- exact prototype, zero overhead.
			} else if (n->data.call.callee->type == NODE_MEMBER_ACCESS &&
					   n->data.call.callee->data.member_access.object->type ==
						   NODE_VAR_REF &&
					   strcmp(n->data.call.callee->data.member_access.object
								  ->data.var_ref.name,
							  "stdc") == 0) {
				// stdc.<anything>: declare it and call through. The C
				// library is the runtime surface; every libc symbol should
				// just work without per-symbol stubs. Known signatures get
				// exact prototypes (a wrong one is UB -- e.g. a variadic
				// decl of strcpy miscompiles on arm64); everything else is
				// assumed `i32 f(ptr, ...)` which covers printf-style use.
				fn = declare_libc_fn(c, func_name);
				if (!fn) {
					// std.io.* / std.process.* reach here with the bare
					// leaf name in func_name; give them their exact
					// prototypes before falling back to variadic.
					fn = declare_std_fn(
						c, strcmp(func_name, "exit") == 0
							   ? "std.process.exit"
							   : func_name[0] == 'e' ? "std.io.eputs"
													 : "std.io.puts");
				}
				if (!fn) {
					LLVMTypeRef fn_t = LLVMFunctionType(
						LLVMInt32TypeInContext(c->context),
						(LLVMTypeRef[]){LLVMPointerType(
							LLVMInt8TypeInContext(c->context), 0)},
						1, 1);
					fn = LLVMAddFunction(c->module, func_name, fn_t);
				}
			} else {
				char *f_path = get_var_path(c, func_name);
				// An overloaded name with no type-matching candidate gets
				// its own diagnosis: the function exists, these arguments
				// don't fit any of its signatures.
				if (is_overloaded_name(c, func_name)) {
					int n_overloads = 0;
					for (int oi = 0; oi < c->overload_fn_count; oi++)
						if (strcmp(c->overload_fns[oi].bare, func_name) == 0)
							n_overloads++;
					still_error_named(STILL_E_TYPE, n, func_name,
						  "no overload of `%s` matches %d argument(s) "
						  "(%d declared)", f_path,
						  resolve_overload_arg_count(n),
						  n_overloads);
					exit(1);
				}
				// Did-you-mean over every declared fn in the program.
				const char *cands[129];
				int nc = 0;
				for (ASTNode *g = c->program_root ? c->program_root->next
												  : NULL;
					 g && nc < 128; g = g->next)
					if (g->type == NODE_FUNC_DECL)
						cands[nc++] = g->data.func.name;
				cands[nc] = NULL;
				const char *alt = still_diag_closest(func_name, cands);
				if (alt)
					still_diag_help("a function with a similar name exists: "
							   "`%s`",
							   alt);
				still_error_named(STILL_E_UNDEF, n, func_name,
					  "cannot find function `%s` in this scope", f_path);
				exit(1);
			}
		}

		int arg_count = 0;
		for (ASTNode *a = n->data.call.args; a; a = a->next)
			arg_count++;

		LLVMTypeRef func_type = LLVMGlobalGetValueType(fn);
		int param_count = LLVMCountParamTypes(func_type);
		if (arg_count < param_count ||
			(!LLVMIsFunctionVarArg(func_type) && arg_count != param_count)) {
			still_error(STILL_E_ARITY, n, "function `%s` expects %s%d arguments, got %d",
				 func_name, LLVMIsFunctionVarArg(func_type) ? "at least " : "",
				 param_count, arg_count);
			 exit(1);
		}

		ASTNode **evaluation_order=arena_alloc(c->arena,sizeof(*evaluation_order)*(arg_count ? arg_count : 1));
		ASTNode **parameter_order=arena_alloc(c->arena,sizeof(*parameter_order)*(arg_count ? arg_count : 1));
		int order=0;
		for (ASTNode *a=n->data.call.args; a; a=a->next,++order)
			evaluation_order[order]=parameter_order[order]=a;
		// Named arguments change ABI slots, while evaluation remains in source
		// order. Keep the AST intact for later generic specializations.
		int has_named_argument=0;
		for (ASTNode *a=n->data.call.args; a; a=a->next)
			has_named_argument |= a->has_arg_label;
		if (has_named_argument) {
			// Build the reordered chain by param index.
			ASTNode **reord =
				arena_alloc(c->arena, sizeof(ASTNode *) * (arg_count > 0 ? arg_count : 1));
			for (int s = 0; s < arg_count; s++)
				reord[s] = NULL;
			int *used=arena_alloc(c->arena,sizeof(*used)*(arg_count ? arg_count : 1));
			memset(used,0,sizeof(*used)*(arg_count ? arg_count : 1));
			int next_positional=0;
			for (ASTNode *a = n->data.call.args; a; a = a->next) {
				const char *label = a->has_arg_label ? a->arg_label : NULL;
				if (!label) {
					while (next_positional<arg_count && used[next_positional]) ++next_positional;
					reord[next_positional]=a; used[next_positional++]=1;
					continue;
				}
				int matched = -1;
				for (int p_i = 0; p_i < param_count; p_i++) {
					LLVMValueRef pv = LLVMGetParam(fn, p_i);
					if (!pv)
						continue;
					size_t sz = 0;
					const char *pn = LLVMGetValueName2(pv, &sz);
					if (pn && strlen(pn) == strlen(label) &&
						strncmp(pn, label, strlen(label)) == 0) {
						matched = p_i;
						break;
					}
				}
				if (matched < 0 || used[matched]) {
					still_error(STILL_E_ARGS, n,
						 "no unique parameter `%s` in call", label);
					exit(1);
				}
				used[matched] = 1;
				reord[matched] = a;
			}
			for (int p_i=0; p_i<arg_count; ++p_i) parameter_order[p_i]=reord[p_i];
		}

		size_t args_bytes =
			sizeof(LLVMValueRef) * (arg_count > 0 ? arg_count : 1);
		size_t params_bytes =
			sizeof(LLVMTypeRef) * (param_count > 0 ? param_count : 1);
		char *blob = arena_alloc(c->arena, args_bytes + params_bytes);
		LLVMValueRef *llvm_args = (LLVMValueRef *)blob;
		LLVMTypeRef *param_types = (LLVMTypeRef *)(blob + args_bytes);
		if (param_count > 0)
			LLVMGetParamTypes(func_type, param_types);

		ASTNode *arg_node = n->data.call.args;
		FunctionSignature *source_signature = wky_source_signature(c, fn);
        ASTNode *native = wky_c_abi_import(c,fn);
        if (source_signature && source_signature->declaration->data.func.is_destructor) {
            still_error(STILL_E_TYPE,n,"destructors run automatically; use release on the owning value"); exit(1);
        }
		if (source_signature && !wky_member_visible(source_signature->declaration,n->module_name)) {
			still_error(STILL_E_SCOPE,n,"private function or method `%s`",source_signature->declaration->data.func.name); exit(1);
		}
		if (source_signature && source_signature->declaration->data.func.is_unsafe)
			wky_require_unsafe(c,n,"calling an unsafe function");
		wky_check_call_safety(c,n,fn);
		int private_runtime = !strncmp(func_name,"__wky_",sizeof("__wky_")-1);
		if (native) wky_require_unsafe(c,n,"calling foreign code");
		else if (!n->data.call.compiler_generated && (private_runtime ||
		    (!LLVMCountBasicBlocks(fn) && !LLVMGetStringAttributeAtIndex(fn,LLVMAttributeFunctionIndex,
		    "wky.source",sizeof("wky.source")-1)))) {
			const char *safe[]={"sqrt","sqrtf","sin","sinf","cos","cosf","tan","tanf","exp","expf","log","logf", "log2","log2f","log10","log10f","pow","powf","fabs","fabsf","floor","floorf","ceil","ceilf","round","roundf","fmod","fmodf","abs","labs","llabs",NULL};
			int allowed=0; for (unsigned i=0; safe[i]; ++i) if (!strcmp(func_name,safe[i])) allowed=1;
			if (!allowed) wky_require_unsafe(c,n,private_runtime ? "calling a private runtime helper" : "calling foreign code");
		}
		ASTNode *source_parameter=source_signature ? source_signature->declaration->data.func.args :
            native ? native->data.extern_fn.args : NULL;
		Type **parameter_ast=arena_alloc(c->arena,sizeof(*parameter_ast)*(param_count ? param_count : 1));
		DeferFrame *saved_argument_defers=c->defer_stack;
		LLVMValueRef *argument_guards=arena_alloc(c->arena,sizeof(*argument_guards)*(arg_count ? arg_count : 1));
		LLVMValueRef *borrow_pins=arena_alloc(c->arena,sizeof(*borrow_pins)*(arg_count ? arg_count : 1));
		LLVMValueRef *borrow_temporaries=arena_alloc(c->arena,sizeof(*borrow_temporaries)*(arg_count ? arg_count : 1));
		for (int i=0; i<param_count; ++i) {
			parameter_ast[i]=source_signature && source_signature->parameters ? source_signature->parameters[i] : source_parameter ? source_parameter->data_type : NULL;
			if (source_parameter) source_parameter=source_parameter->next;
		}
		for (int evaluation_index=0; evaluation_index<arg_count; ++evaluation_index) {
			arg_node=evaluation_order[evaluation_index];
			int i=0;
			while (parameter_order[i]!=arg_node) ++i;
			Type *expected_ast = i<param_count ? wky_resolve_type(c,parameter_ast[i]) : NULL;
			wky_literal_context(c,arg_node,expected_ast);
			Type *actual = wky_expr_type(c, arg_node);
			if (expected_ast && expected_ast->kind==TYPE_PTR && expected_ast->borrowed) {
				actual=wky_resolve_type(c,actual);
				LLVMValueRef address=NULL;
				if (actual && (actual->kind==TYPE_PTR || actual->kind==TYPE_AMP)) {
					if (!wky_types_same(expected_ast->inner,actual->inner)) {
						still_error(STILL_E_TYPE,arg_node,"borrowed argument type must match its pointee"); exit(1);
					}
					if (!actual->borrowed) wky_require_unsafe(c,arg_node,"borrowing a raw pointer");
					address=codegen_expr(c,arg_node);
					if (!actual->borrowed)
						emit_check_or_trap(c,arg_node,LLVMBuildIsNotNull(c->builder,address,"borrow_present"),
						                   "cannot borrow a null pointer");
				} else if (actual && wky_types_same(actual,expected_ast->inner)) {
					wky_require_mutable(c,arg_node);
					int lvalue=arg_node->type==NODE_VAR_REF || arg_node->type==NODE_MEMBER_ACCESS ||
						arg_node->type==NODE_INDEX || arg_node->type==NODE_DEREF;
					if (lvalue) {
                        if (wky_address_alignment(c,arg_node) &&
                            LLVMABIAlignmentOfType(c->target_data,get_llvm_type(c,actual)) > 1) {
                            still_error(STILL_E_TYPE,arg_node,"a packed field cannot supply an aligned receiver"); exit(1);
                        }
						LLVMValueRef container=NULL;
						address=wky_memory_lvalue(c,arg_node,NULL,&container);
						if (!address) address=get_address(c,arg_node,NULL);
						if (container) {
							int pin=!source_signature || !wky_preserves_storage(c,source_signature->declaration);
							for (int later=evaluation_index+1; later<arg_count && !pin; ++later)
								pin=wky_expr_may_invalidate(c,evaluation_order[later]);
							if (pin) borrow_pins[i]=wky_memory_borrow_pin(c,arg_node,container);
						}
					}
					else {
						LLVMValueRef value=codegen_expr(c,arg_node);
						address=create_entry_block_alloca(c,LLVMTypeOf(value),"borrowed_receiver");
						LLVMBuildStore(c->builder,value,address);
						if (wky_contains_managed(c,actual,1)) {
							wky_memory_defer_value(c,address,actual); borrow_temporaries[i]=address;
						}
					}
				}
				if (!address) { still_error(STILL_E_TYPE,arg_node,"borrow requires a live argument of its declared type"); exit(1); }
				llvm_args[i]=address;
				continue;
			}
			if (wky_contains_managed(c, actual, 0) && !expected_ast) {
				still_error(STILL_E_TYPE, arg_node, "managed values require a typed Whisky parameter");
				exit(1);
			}
			if ((wky_is_managed(actual) || wky_is_managed(expected_ast)) &&
				(!actual || !expected_ast || !wky_types_same(actual, expected_ast))) {
				still_error(STILL_E_TYPE, arg_node, "managed argument type must exactly match its parameter; use ref_of to borrow");
				exit(1);
			}
            if (i<param_count && expected_ast) {
                LLVMValueRef view=wky_array_view(c,arg_node,expected_ast);
                if (view) { llvm_args[i]=view; continue; }
            }
			// Array -> slice decay: passing an `[N]T` lvalue where a
			// `[]T` param is expected builds a {&arr[0], N} view in one
			// constant pair -- no copy, no runtime work.
			if (i < param_count && arg_node->type == NODE_VAR_REF) {
				Scope *sv = scope_find(c, arg_node->data.var_ref.name);
			if (sv && sv->node && sv->node->data_type &&
				sv->node->data_type->kind == TYPE_ARRAY) {
					Type *at = sv->node->data_type;
					Type slice_t = {0};
					slice_t.kind = TYPE_SLICE;
					slice_t.inner = at->inner;
					LLVMTypeRef want = get_llvm_type(c, &slice_t);
					if (param_types[i] == want) {
						wky_require_mutable(c,arg_node);
						LLVMTypeRef ignored;
						LLVMValueRef arr_addr =
							get_address(c, arg_node, &ignored);
						LLVMTypeRef elem =
							get_llvm_type(c, at->inner);
						LLVMValueRef data = LLVMBuildGEP2(
							c->builder, elem, arr_addr,
							(LLVMValueRef[]){LLVMConstInt(
								LLVMInt64TypeInContext(c->context), 0,
								0)},
							1, "slice_data");
						LLVMValueRef len = LLVMConstInt(
							LLVMInt64TypeInContext(c->context),
							(unsigned long long)at->array_len, 0);
						LLVMValueRef view = LLVMGetUndef(want);
						view = LLVMBuildInsertValue(
							c->builder, view, data, 0, "slice_ins_data");
						view = LLVMBuildInsertValue(
							c->builder, view, len, 1, "slice_ins_len");
						llvm_args[i] = view;
						arg_node = arg_node->next;
						continue;
					}
				}
			}
			// Array params decay like C: passing an `[N]T` lvalue to a
			// pointer param passes the address of element 0 -- no copy,
			// no load of the whole array.
			if (i < param_count &&
				!native &&
				(!expected_ast || expected_ast->kind != TYPE_CALLBACK) &&
				LLVMGetTypeKind(param_types[i]) == LLVMPointerTypeKind &&
				arg_node->type == NODE_VAR_REF) {
				Scope *sv = scope_find(c, arg_node->data.var_ref.name);
				if (sv && sv->node && sv->node->data_type &&
					sv->node->data_type->kind == TYPE_ARRAY) {
					wky_require_mutable(c,arg_node);
					LLVMTypeRef ignored;
					llvm_args[i] = get_address(c, arg_node, &ignored);
					arg_node = arg_node->next;
					continue;
				}
			}
			LLVMValueRef val = codegen_expr(c, arg_node);

			if (i < param_count) {
				LLVMTypeRef expected = param_types[i];
				if (native) {
					llvm_args[i] = coerce_value(c,val,wky_expr_type(c,arg_node),expected,expected_ast);
					continue;
				}

				// Pointer parameter + lvalue argument: pass the ADDRESS of
				// the original storage -- `q.birthday()` with
				// `fn void birthday(P* p)` must mutate q itself. Loading
				// the struct value first and spilling to a temporary would
				// silently redirect every store into the temp.
				if ((!expected_ast || expected_ast->kind != TYPE_CALLBACK) &&
					LLVMGetTypeKind(expected) == LLVMPointerTypeKind &&
					arg_node->type != NODE_LITERAL) {
					int is_lvalue = arg_node->type == NODE_VAR_REF ||
									arg_node->type == NODE_MEMBER_ACCESS ||
									arg_node->type == NODE_INDEX ||
									arg_node->type == NODE_DEREF;
					// Slice-typed lvalues decay to their data pointer
					// instead of passing the pair's address.
					Type *lvt = arg_node->data_type;
					if (!lvt && arg_node->type == NODE_VAR_REF) {
						Scope *slv =
							scope_find(c,
									   arg_node->data.var_ref.name);
						lvt = (slv && slv->node) ? slv->node->data_type
												 : NULL;
					}
					if (lvt && lvt->kind == TYPE_SLICE)
						is_lvalue = 0;
					if (is_lvalue) {
						LLVMTypeRef pointee = NULL;
						LLVMValueRef addr =
							get_address(c, arg_node, &pointee);
						if (addr && pointee &&
							LLVMGetTypeKind(pointee) ==
								LLVMStructTypeKind) {
							wky_require_mutable(c,arg_node);
							llvm_args[i] = addr;
							arg_node = arg_node->next;
							continue;
						}
					}
				}
				// Decay at C boundaries: a str/[]u8 view passed where a
				// char* is expected contributes just its data pointer --
				// the storage keeps the trailing NUL so libc stays happy.
				if (!arg_node->data_type &&
					arg_node->type == NODE_VAR_REF) {
					Scope *svp =
						scope_find(c, arg_node->data.var_ref.name);
					arg_node->data_type =
						(svp && svp->node) ? svp->node->data_type : NULL;
				}
				if ((!expected_ast || expected_ast->kind != TYPE_CALLBACK) &&
					LLVMGetTypeKind(expected) == LLVMPointerTypeKind &&
					LLVMGetTypeKind(LLVMTypeOf(val)) ==
						LLVMStructTypeKind &&
					arg_node->data_type &&
					arg_node->data_type->kind == TYPE_SLICE &&
					arg_node->data_type->inner &&
					(arg_node->data_type->inner->kind == TYPE_U8 ||
					 arg_node->data_type->inner->kind == TYPE_CHAR)) {
					LLVMTypeRef want_ptr =
						LLVMPointerType(LLVMInt8TypeInContext(
							c->context), 0);
					val = LLVMBuildExtractValue(c->builder, val, 0,
												"str_decay");
					val = coerce_value(c, val, NULL, want_ptr, NULL);
					llvm_args[i] = val;
					arg_node = arg_node->next;
					continue;
				}
				// Auto-spill: function expects a pointer but caller is
				// passing an rvalue struct (e.g. f(&tmp) shape). Spill to
				// a local alloca and pass its address.
				if (LLVMGetTypeKind(expected) == LLVMPointerTypeKind &&
					LLVMGetTypeKind(LLVMTypeOf(val)) == LLVMStructTypeKind) {
					LLVMValueRef temp_alloc = create_entry_block_alloca(
						c, LLVMTypeOf(val), "self_temp");
					LLVMBuildStore(c->builder, val, temp_alloc);
					val = temp_alloc;
				}
				val = coerce_value(c, val, actual, expected, expected_ast);
			} else {
				// Vararg slot: C varargs require integer promotion to i32
				// and float promotion to f64. Signed narrow values must
				// SIGN-extend (%d of an i16 -600 printed 64936 when zext).
				LLVMTypeRef vt = LLVMTypeOf(val);
				LLVMTypeKind k = LLVMGetTypeKind(vt);
				// A str view decays to its char* in a vararg slot
				// (printf("%s\n", s)); the storage keeps the NUL.
				if (!arg_node->data_type &&
					arg_node->type == NODE_VAR_REF) {
					Scope *sva =
						scope_find(c, arg_node->data.var_ref.name);
					arg_node->data_type =
						(sva && sva->node) ? sva->node->data_type : NULL;
				}
				if (k == LLVMStructTypeKind && arg_node->data_type &&
					arg_node->data_type->kind == TYPE_SLICE &&
					arg_node->data_type->inner &&
					(arg_node->data_type->inner->kind == TYPE_U8 ||
					 arg_node->data_type->inner->kind == TYPE_CHAR)) {
					val = LLVMBuildExtractValue(c->builder, val, 0,
												"str_decay_va");
					llvm_args[i] = val;
					arg_node = arg_node->next;
					continue;
				}
				if (k == LLVMIntegerTypeKind && LLVMGetIntTypeWidth(vt) < 32) {
					int va_s =
						arg_node->data_type
							? type_is_signed(c, arg_node->data_type)
							: 0;
					if (!va_s && arg_node->type == NODE_VAR_REF) {
						Scope *sv = scope_find(
							c, arg_node->data.var_ref.name);
						if (sv && sv->node && sv->node->data_type)
							va_s = type_is_signed(c, sv->node->data_type);
					}
					val = va_s ? LLVMBuildSExt(c->builder, val,
											   LLVMInt32TypeInContext(
												   c->context),
											   "vararg_prom")
							   : LLVMBuildZExt(c->builder, val,
											   LLVMInt32TypeInContext(
												   c->context),
											   "vararg_prom");
				}
				else if (is_fp_kind(k) && k != LLVMDoubleTypeKind)
					val = LLVMBuildFPExt(c->builder, val,
										 LLVMDoubleTypeInContext(c->context),
										 "float_prom");
			}
			llvm_args[i] = val;
			Type *argument_type=wky_expr_type(c,arg_node);
			if (wky_contains_managed(c,argument_type,1) || (argument_type && argument_type->kind==TYPE_HANDLE)) {
				LLVMValueRef guard=create_entry_block_alloca(c,LLVMTypeOf(val),"argument_cleanup");
				LLVMBuildStore(c->builder,val,guard); wky_memory_defer_value(c,guard,argument_type);
				argument_guards[i]=guard;
			}
			arg_node = arg_node->next;
		}
		LLVMValueRef call = LLVMBuildCall2(c->builder, func_type, fn,
										   llvm_args, arg_count, "");
		for (int i=0; i<arg_count; ++i)
			if (argument_guards[i]) LLVMBuildStore(c->builder,LLVMConstNull(LLVMTypeOf(llvm_args[i])),argument_guards[i]);
		for (int i=arg_count-1; i>=0; --i) {
			if (borrow_pins[i]) wky_memory_cleanup(c,borrow_pins[i],1);
			if (borrow_temporaries[i]) wky_memory_cleanup_value(c,borrow_temporaries[i],parameter_ast[i]->inner);
		}
		c->defer_stack=saved_argument_defers;
		// Self-recursion in tail position: mark it so the backend emits a
		// jmp instead of call+ret (no stack growth on tail-recursive loops).
		// Only safe when this call is the whole result of the function --
		// approximated by: callee == current function and the call is not
		// inside a coroutine body.
		if (fn == c->current_func && !c->in_coroutine)
			LLVMSetTailCall(call, true);
		if (source_signature && source_signature->declaration->data.func.is_drip) {
			n->data_type=source_signature->return_type;
			return wky_coro_handle(c,call);
		}
		if (native && native->data.extern_fn.ret_type) n->data_type = native->data.extern_fn.ret_type;
		return call;
	}
