#include "internal.h"

static int parser_has_type_parameter(Type *type);
static Type *parser_infer_type_parameter(Type *formal, Type *actual);

Type *parser_deduce_node_type(Parser *p, ASTNode *n) {
	if (!n) return NULL;
	if (n->data_type) return n->data_type;
	if (n->type == NODE_VAR_REF) {
		ASTNode *decl = parser_find_decl(p, n->data.var_ref.name);
		if (decl && decl->data_type) return decl->data_type;
		if (decl && decl->type == NODE_VAR_DECL && decl->data.var_decl.init)
			return parser_deduce_node_type(p, decl->data.var_decl.init);
		if (decl && decl->type == NODE_FUNC_DECL && !decl->data.func.type_param_count) {
			Type *cb = arena_alloc(p->arena, sizeof(*cb));
			memset(cb, 0, sizeof(*cb));
			cb->kind = TYPE_CALLBACK;
			cb->name = decl->data.func.name;
			if (decl->data.func.ret_type) {
				cb->inner = decl->data.func.ret_type;
			} else {
				Type *vt = arena_alloc(p->arena, sizeof(*vt));
				memset(vt, 0, sizeof(*vt));
				vt->kind = TYPE_VOID;
				cb->inner = vt;
			}
			cb->has_effect_bound = decl->data.func.has_explicit_effects;
			cb->effect_bound = decl->data.func.effect_mask;
			int cnt = 0;
			for (ASTNode *a = decl->data.func.args; a && cnt < 16; a = a->next) cnt++;
			cb->argument_count = cnt;
			if (cnt) {
				cb->arguments = arena_alloc(p->arena, sizeof(*cb->arguments) * cnt);
				int i = 0;
				for (ASTNode *a = decl->data.func.args; a && i < cnt; a = a->next, ++i) {
					cb->arguments[i] = a->data_type;
					int m = a->data.var_decl.access_mode;
					cb->fn_param_modes[i] = (m == 2 || m == 3) ? m : 0;
				}
			}
			return cb;
		}
	}
	if (n->type == NODE_LITERAL) {
		return n->data_type;
	}
	if (n->type == NODE_BLOCK) {
		if (n->data.block.tail_expr)
			return parser_deduce_node_type(p, n->data.block.tail_expr);
		ASTNode *last = n->data.block.stmts;
		while (last && last->next) last = last->next;
		if (last && (last->type == NODE_MATCH || (last->type == NODE_IF && last->data.if_stmt.else_block)))
			return parser_deduce_node_type(p, last);
		return NULL;
	}
	if (n->type == NODE_IF && n->data.if_stmt.else_block) {
		Type *tt = parser_deduce_node_type(p, n->data.if_stmt.then_block);
		Type *et = parser_deduce_node_type(p, n->data.if_stmt.else_block);
		return parser_unify_types(p, tt, et);
	}
    if (n->type == NODE_ELSE_UNWRAP) {
        Type *et = parser_deduce_node_type(p, n->data.else_unwrap.expr);
        if (et && (et->kind == TYPE_RESULT || et->kind == TYPE_OPTION)) return et->inner;
        return NULL;
    }
    if (n->type == NODE_TERNARY) {
        Type *cond = parser_deduce_node_type(p,n->data.ternary.cond);
        Type *left = parser_deduce_node_type(p,n->data.ternary.then_expr);
        Type *right = parser_deduce_node_type(p,n->data.ternary.else_expr);
        if (cond && cond->kind == TYPE_SIMD_MASK) {
            if (left && left->kind == TYPE_SIMD) return left;
            if (right && right->kind == TYPE_SIMD) return right;
        }
        if (left && left->kind == TYPE_CALLBACK && wky_types_same(left,right)) return left;
    }
    if (n->type == NODE_AMP && n->data.deref.expr && n->data.deref.expr->type == NODE_VAR_REF) {
        const char *name = n->data.deref.expr->data.var_ref.name;
        ASTNode *function = parser_find_decl(p,name);
        if (function && function->type == NODE_FUNC_DECL && function->data.func.is_c_abi) {
            Type *callback = arena_alloc(p->arena,sizeof(*callback));
            callback->kind = TYPE_CALLBACK;
            callback->inner = function->data.func.ret_type;
            for (ASTNode *arg = function->data.func.args; arg; arg = arg->next)
                ++callback->argument_count;
            if (callback->argument_count)
                callback->arguments = arena_alloc(p->arena,callback->argument_count * sizeof(*callback->arguments));
            int index = 0;
            for (ASTNode *arg = function->data.func.args; arg; arg = arg->next)
                callback->arguments[index++] = arg->data_type;
            return n->data_type = callback;
        }
    }
	if (n->type == NODE_INDEX) {
		Type *object = parser_deduce_node_type(p, n->data.index.object);
		Type *it = parser_deduce_node_type(p, n->data.index.index);
		if (object && object->kind == TYPE_TENSOR)
			return parser_torch_make_type(p, TYPE_TENSOR, NULL);
		if (object && object->kind == TYPE_NN_MODULE) {
			if (n->data.index.object->type == NODE_VAR_REF) {
				ASTNode *fd = parser_find_decl(p, n->data.index.object->data.var_ref.name);
				if (fd && fd->type == NODE_VAR_DECL && fd->data.var_decl.model_elem_type)
					return fd->data.var_decl.model_elem_type;
			} else if (n->data.index.object->type == NODE_MEMBER_ACCESS &&
			           n->data.index.object->data.member_access.object) {
				Type *ot = parser_deduce_node_type(p, n->data.index.object->data.member_access.object);
				if (ot && ot->kind == TYPE_NN_MODULE && ot->name) {
					ASTNode *fd = parser_model_find_field(p, ot->name, n->data.index.object->data.member_access.member);
					if (fd && fd->data.var_decl.model_elem_type) return fd->data.var_decl.model_elem_type;
				}
			}
			return parser_torch_make_type(p, TYPE_NN_MODULE, NULL);
		}
		if (object && object->kind == TYPE_SIMD && it && it->kind == TYPE_SIMD)
			return parser_simd_make_type(p, object->inner->kind, it->array_len, it->is_native_simd, 0);
		if (object && (object->kind == TYPE_SLICE || object->kind == TYPE_ARRAY || object->kind == TYPE_VEC) &&
		    it && it->kind == TYPE_SIMD && object->inner)
			return parser_simd_make_type(p, object->inner->kind, it->array_len, it->is_native_simd, 0);
		return object ? object->inner : NULL;
	}
	if (n->type == NODE_DEREF) {
		Type *object = parser_deduce_node_type(p, n->data.deref.expr);
		return object ? object->inner : NULL;
	}
	if (n->type == NODE_SIMD_SHUFFLE) {
		Type *ot = parser_deduce_node_type(p, n->data.simd_shuffle.target);
		if (ot && ot->kind == TYPE_SIMD && ot->inner) {
			long out_lanes = n->data.simd_shuffle.is_slice
			    ? (n->data.simd_shuffle.slice_step == 2 ? ot->array_len / 2 : ot->array_len)
			    : (n->data.simd_shuffle.is_lambda ? ot->array_len : n->data.simd_shuffle.index_count);
			return parser_simd_make_type(p, ot->inner->kind, out_lanes, ot->is_native_simd && out_lanes == 0, 0);
		}
		return NULL;
	}
	if (n->type == NODE_STRING_LIT) {
		Type *st = arena_alloc(p->arena, sizeof(Type));
		st->kind = TYPE_SLICE;
		Type *ch = arena_alloc(p->arena, sizeof(Type));
		ch->kind = TYPE_U8;
		st->inner = ch;
		return st;
	}
	if (n->type == NODE_STEP_BLOCK) {
		return parser_torch_make_type(p, TYPE_TENSOR, NULL);
	}
	if (n->type == NODE_BINARY_OP) {
		Type *lt = parser_deduce_node_type(p, n->data.bin_op.left);
		Type *rt = parser_deduce_node_type(p, n->data.bin_op.right);
		int op = n->data.bin_op.op;
		if (op == TOK_AT ||
		    (lt && lt->kind == TYPE_TENSOR) ||
		    (rt && rt->kind == TYPE_TENSOR)) {
			return parser_torch_make_type(p, TYPE_TENSOR, NULL);
		}
		int is_cmp = (op == TOK_ISEQ || op == TOK_NOTEQ || op == TOK_LANGLE ||
		              op == TOK_RANGLE || op == TOK_LEQ || op == TOK_REQ);
		if (is_cmp && ((lt && lt->kind == TYPE_SIMD) || (rt && rt->kind == TYPE_SIMD))) {
			Type *vt = (lt && lt->kind == TYPE_SIMD) ? lt : rt;
			return parser_simd_make_type(p, TYPE_BOOL, vt->array_len, vt->is_native_simd, 1);
		}
		if (lt && lt->kind == TYPE_SIMD) return lt;
		if (rt && rt->kind == TYPE_SIMD) return rt;
		if (lt && lt->kind == TYPE_SIMD_MASK) return lt;
		return parser_unify_types(p,lt,rt);
	}
	if (n->type == NODE_CALL) {
		ASTNode *callee = n->data.call.callee;
		if (callee && callee->type == NODE_VAR_REF) {
			const char *name = callee->data.var_ref.name;
			if (!strcmp(name,"try")) {
				Type *input=parser_deduce_node_type(p,n->data.call.args);
				if (input && (input->kind==TYPE_OPTION || input->kind==TYPE_RESULT)) return input->inner;
			}
			if (!strcmp(name,"some")) {
				Type *inner=parser_deduce_node_type(p,n->data.call.args);
				if (inner) { Type *result=arena_alloc(p->arena,sizeof(*result)); result->kind=TYPE_OPTION; result->inner=inner; return result; }
			}
			if (!strcmp(name, "wide") && n->data.call.args && !n->data.call.args->next) {
				Type *src = parser_deduce_node_type(p, n->data.call.args);
				if (src && src->kind == TYPE_SIMD && src->inner) {
					TypeKind wk = src->inner->kind;
					if (wk == TYPE_U8) wk = TYPE_U16;
					else if (wk == TYPE_I8) wk = TYPE_I16;
					else if (wk == TYPE_U16) wk = TYPE_U32;
					else if (wk == TYPE_I16) wk = TYPE_I32;
					else if (wk == TYPE_U32) wk = TYPE_U64;
					else if (wk == TYPE_I32) wk = TYPE_I64;
					else if (wk == TYPE_F32) wk = TYPE_F64;
					return parser_simd_make_type(p, wk, src->array_len, src->is_native_simd, 0);
				}
			}
			if ((!strcmp(name, "narrow") || !strcmp(name, "narrow_sat")) &&
			    callee->data_type && n->data.call.args && !n->data.call.args->next) {
				Type *src = parser_deduce_node_type(p, n->data.call.args);
				if (src && src->kind == TYPE_SIMD)
					return parser_simd_make_type(p, callee->data_type->kind, src->array_len, src->is_native_simd, 0);
			}
			if ((!strcmp(name, "unzip2") || !strcmp(name, "unzip3")) && callee->data_type) {
				int k = !strcmp(name, "unzip3") ? 3 : 2;
				Type *ts[3] = { callee->data_type, callee->data_type, callee->data_type };
				return parser_get_or_create_tuple_type(p, ts, k);
			}
			if ((!strcmp(name, "read_ref") || !strcmp(name, "read_view") || !strcmp(name, "mut_view")) &&
			    n->data.call.args && !n->data.call.args->next) {
				Type *source = parser_deduce_node_type(p, n->data.call.args);
				if (source && (source->kind == TYPE_REF || source->borrowed)) source = source->inner;
				if (!source || source->kind == TYPE_PTR || source->kind == TYPE_AMP) return NULL;
				Type *element = source;
				int is_ref = !strcmp(name, "read_ref");
				if (!is_ref && (source->kind == TYPE_ARRAY || source->kind == TYPE_VEC ||
				    source->kind == TYPE_SLICE || source->kind == TYPE_HEAP || source->kind == TYPE_OWNER))
					element = source->inner;
				Type *view = arena_alloc(p->arena, sizeof(*view));
				view->kind = is_ref ? TYPE_REF : TYPE_SLICE;
				view->origin_access = is_ref ? 0 : (!strcmp(name, "mut_view") ? 2 : 1);
				view->inner = element;
				return view;
			}
            if (!strcmp(name, "vec_len") || !strcmp(name, "vec_capacity") ||
                !strcmp(name, "vec_try_reserve") || !strcmp(name, "vec_empty")) {
                Type *result = arena_alloc(p->arena, sizeof(*result));
                result->kind = (!strcmp(name, "vec_len") || !strcmp(name, "vec_capacity")) ? TYPE_I64 : TYPE_BOOL;
                return result;
            }
            if (!strcmp(name, "try_zip") && n->data.call.args && n->data.call.args->next &&
                !n->data.call.args->next->next) {
                Type *t0 = parser_deduce_node_type(p, n->data.call.args);
                Type *t1 = parser_deduce_node_type(p, n->data.call.args->next);
                if (t0 && (t0->kind == TYPE_REF || t0->kind == TYPE_AMP)) t0 = t0->inner;
                if (t1 && (t1->kind == TYPE_REF || t1->kind == TYPE_AMP)) t1 = t1->inner;
                if (t0 && t1 &&
                    (t0->kind == TYPE_ARRAY || t0->kind == TYPE_SLICE || t0->kind == TYPE_VEC || t0->kind == TYPE_STRIDE) &&
                    (t1->kind == TYPE_ARRAY || t1->kind == TYPE_SLICE || t1->kind == TYPE_VEC || t1->kind == TYPE_STRIDE)) {
                    Type *v0 = arena_alloc(p->arena, sizeof(*v0));
                    Type *v1 = arena_alloc(p->arena, sizeof(*v1));
                    v0->kind = (t0->kind == TYPE_STRIDE) ? TYPE_STRIDE : TYPE_SLICE;
                    v0->origin_access = 1; v0->inner = t0->inner; v0->is_text = t0->is_text;
                    v1->kind = (t1->kind == TYPE_STRIDE) ? TYPE_STRIDE : TYPE_SLICE;
                    v1->origin_access = 1; v1->inner = t1->inner; v1->is_text = t1->is_text;
                    Type *pair = parser_get_or_create_tuple_type(p, (Type *[]){v0, v1}, 2);
                    Type *opt = arena_alloc(p->arena, sizeof(*opt));
                    opt->kind = TYPE_OPTION;
                    opt->inner = pair;
                    n->data_type = opt;
                    return opt;
                }
            }
			if ((!strcmp(name, "sum") || !strcmp(name, "dot") || !strcmp(name, "min") || !strcmp(name, "max")) &&
			    n->data.call.args) {
				Type *seq = parser_deduce_node_type(p, n->data.call.args);
				if (seq && seq->kind == TYPE_REF) seq = seq->inner;
				if (seq && (seq->kind == TYPE_SLICE || seq->kind == TYPE_ARRAY || seq->kind == TYPE_STRIDE) && seq->inner) {
					if (!strcmp(name, "min") || !strcmp(name, "max")) return seq->inner;
					TypeKind ek = seq->inner->kind;
					if (ek == TYPE_I128 || ek == TYPE_U128) return seq->inner;
					Type *rt = arena_alloc(p->arena, sizeof(*rt));
					rt->kind = (ek == TYPE_F16 || ek == TYPE_BF16 || ek == TYPE_F32 || ek == TYPE_F64) ? TYPE_F64 :
					           (ek == TYPE_U8 || ek == TYPE_U16 || ek == TYPE_U32 || ek == TYPE_U64) ? TYPE_U64 : TYPE_I64;
					return rt;
				}
			}
            int signature=parser_select_signature(p,name,n->data.call.args,callee->data.var_ref.import_module);
            if (signature>=0) {
                if (p->fn_sigs[signature].declaration &&
                    p->fn_sigs[signature].declaration->data.func.is_kernel) {
                    for (ASTNode *ka = n->data.call.args; ka; ka = ka->next) {
                        Type *kat = parser_deduce_node_type(p, ka);
                        if (kat && kat->kind == TYPE_TENSOR)
                            return parser_torch_make_type(p, TYPE_TENSOR, NULL);
                    }
                }
                return parser_call_return_type(p,signature,n->data.call.args);
            }
		} else if (callee && callee->type == NODE_MEMBER_ACCESS &&
		           callee->data.member_access.object) {
			const char *mem = callee->data.member_access.member;
			{
				const char *segs[8];
				int sn = 0;
				ASTNode *cur = callee->data.member_access.object;
				while (cur && cur->type == NODE_MEMBER_ACCESS && sn < 7) {
					segs[sn++] = cur->data.member_access.member;
					cur = cur->data.member_access.object;
				}
				const char *full = NULL;
				if (cur && cur->type == NODE_VAR_REF &&
				    parser_is_torch_alias(p, cur->data.var_ref.name, &full) && full) {
					char ns[256];
					snprintf(ns, sizeof(ns), "%s", full);
					for (int i = sn - 1; i >= 0; --i) {
						size_t nl = strlen(ns);
						snprintf(ns + nl, sizeof(ns) - nl, ".%s", segs[i] ? segs[i] : "");
					}
					if (!strcmp(ns, "torch.nn"))
						return parser_torch_make_type(p, TYPE_NN_MODULE, NULL);
					if (!strcmp(ns, "torch.nn.utils") && mem && !strncmp(mem, "clip_grad_norm", 14)) {
						Type *ft = arena_alloc(p->arena, sizeof(Type)); ft->kind = TYPE_F64; return ft;
					}
					if (!strcmp(ns, "torch.nn.utils") || !strcmp(ns, "torch.nn.init")) {
						Type *vt = arena_alloc(p->arena, sizeof(Type)); vt->kind = TYPE_VOID; return vt;
					}
					if (!strcmp(ns, "torch.optim"))
						return parser_torch_make_type(p, TYPE_OPTIM, NULL);
					if (!strcmp(ns, "torch.optim.lr_scheduler"))
						return parser_torch_make_type(p, TYPE_LR_SCHEDULER, NULL);
					if (!strcmp(ns, "torch.amp") || !strcmp(ns, "torch.cuda.amp"))
						return parser_torch_make_type(p, TYPE_GRAD_SCALER, NULL);
					if (!strcmp(ns, "torch.nn.functional") || !strcmp(ns, "torch.linalg") ||
					    !strcmp(ns, "torch.fft") || !strcmp(ns, "torch.autograd"))
						return parser_torch_make_type(p, TYPE_TENSOR, NULL);
					if (!strcmp(ns, "torch")) {
						if (mem && !strcmp(mem, "load_data"))
							return parser_torch_make_type(p, TYPE_DATALOADER, NULL);
						if (mem && (!strcmp(mem, "is_grad_enabled") || !strcmp(mem, "equal") ||
						            !strcmp(mem, "allclose") || !strcmp(mem, "device_available")))
							return parser_bool_result_type(p);
						if (mem && !strcmp(mem, "get_num_threads")) {
							Type *it = arena_alloc(p->arena, sizeof(Type)); it->kind = TYPE_I64; return it;
						}
						if (mem && (!strcmp(mem, "save") || !strcmp(mem, "manual_seed") ||
						            !strcmp(mem, "set_num_threads"))) {
							Type *vt = arena_alloc(p->arena, sizeof(Type)); vt->kind = TYPE_VOID; return vt;
						}
						return parser_torch_make_type(p, TYPE_TENSOR, NULL);
					}
				}
			}
			Type *ot = parser_deduce_node_type(p, callee->data.member_access.object);
			if (ot && ot->kind == TYPE_REF) ot = ot->inner;
			if (ot && (ot->kind == TYPE_SLICE || ot->kind == TYPE_ARRAY || ot->kind == TYPE_STRIDE) &&
			    ot->inner && mem) {
				if (!strcmp(mem, "min") || !strcmp(mem, "max")) return ot->inner;
				if (!strcmp(mem, "sum") || !strcmp(mem, "dot")) {
					TypeKind ek = ot->inner->kind;
					if (ek == TYPE_I128 || ek == TYPE_U128) return ot->inner;
					Type *rt = arena_alloc(p->arena, sizeof(*rt));
					rt->kind = (ek == TYPE_F16 || ek == TYPE_BF16 || ek == TYPE_F32 || ek == TYPE_F64) ? TYPE_F64 :
					           (ek == TYPE_U8 || ek == TYPE_U16 || ek == TYPE_U32 || ek == TYPE_U64) ? TYPE_U64 : TYPE_I64;
					return rt;
				}
				if (!strcmp(mem, "find") || !strcmp(mem, "try_copy_from")) {
					Type *it = arena_alloc(p->arena, sizeof(*it)); it->kind = TYPE_I64;
					Type *opt = arena_alloc(p->arena, sizeof(*opt)); opt->kind = TYPE_OPTION; opt->inner = it;
					return opt;
				}
				if (!strcmp(mem, "count")) { Type *ut = arena_alloc(p->arena, sizeof(*ut)); ut->kind = TYPE_U64; return ut; }
				if (!strcmp(mem, "ct_eq")) return parser_bool_result_type(p);
			}
			if (ot && ot->kind == TYPE_VEC && mem) {
				if (!strcmp(mem, "drain") || !strcmp(mem, "splice") || !strcmp(mem, "insert") || !strcmp(mem, "extend")) {
					Type *vt = arena_alloc(p->arena, sizeof(*vt)); vt->kind = TYPE_VOID; return vt;
				}
				if (!strcmp(mem, "try_drain") || !strcmp(mem, "try_splice") || !strcmp(mem, "try_insert") || !strcmp(mem, "try_extend")) {
					Type *it = arena_alloc(p->arena, sizeof(*it)); it->kind = TYPE_I64;
					Type *opt = arena_alloc(p->arena, sizeof(*opt)); opt->kind = TYPE_OPTION; opt->inner = it;
					return opt;
				}
			}
			if (ot && ot->kind == TYPE_TENSOR) {
				if (mem && !strcmp(mem, "item")) {
					Type *ft = arena_alloc(p->arena, sizeof(Type));
					ft->kind = TYPE_F64;
					return ft;
				}
				if (mem && (!strcmp(mem, "item_i64") || !strcmp(mem, "numel") ||
				            !strcmp(mem, "ndim") || !strcmp(mem, "size"))) {
					Type *it = arena_alloc(p->arena, sizeof(Type));
					it->kind = TYPE_I64;
					return it;
				}
				if (mem && (!strcmp(mem, "backward") || !strcmp(mem, "zero_grad") || !strcmp(mem, "print"))) {
					Type *vt = arena_alloc(p->arena, sizeof(Type));
					vt->kind = TYPE_VOID;
					return vt;
				}
				if (mem && (!strcmp(mem, "allclose") || !strcmp(mem, "equal") ||
				            !strcmp(mem, "device") || !strcmp(mem, "dtype") ||
				            !strcmp(mem, "requires_grad"))) {
					Type *it = arena_alloc(p->arena, sizeof(Type));
					it->kind = TYPE_I32;
					return it;
				}
				return parser_torch_make_type(p, TYPE_TENSOR, NULL);
			}
			if (ot && ot->kind == TYPE_OPTIM && mem) {
				if (!strcmp(mem, "step")) return parser_torch_make_type(p, TYPE_TENSOR, NULL);
				if (!strcmp(mem, "get_lr")) { Type *ft = arena_alloc(p->arena, sizeof(Type)); ft->kind = TYPE_F64; return ft; }
				if (!strcmp(mem, "set_lr") || !strcmp(mem, "zero_grad")) { Type *vt = arena_alloc(p->arena, sizeof(Type)); vt->kind = TYPE_VOID; return vt; }
			}
			if (ot && ot->kind == TYPE_LR_SCHEDULER && mem) {
				if (!strcmp(mem, "get_last_lr")) { Type *ft = arena_alloc(p->arena, sizeof(Type)); ft->kind = TYPE_F64; return ft; }
				Type *vt = arena_alloc(p->arena, sizeof(Type)); vt->kind = TYPE_VOID; return vt;
			}
			if (ot && ot->kind == TYPE_GRAD_SCALER && mem) {
				if (!strcmp(mem, "scale")) return parser_torch_make_type(p, TYPE_TENSOR, NULL);
				if (!strcmp(mem, "get_scale")) { Type *ft = arena_alloc(p->arena, sizeof(Type)); ft->kind = TYPE_F64; return ft; }
				Type *vt = arena_alloc(p->arena, sizeof(Type)); vt->kind = TYPE_VOID; return vt;
			}
			if (ot && ot->kind == TYPE_NN_MODULE) {
				if (mem && (!strcmp(mem, "forward") || !strcmp(mem, "forward_qkv") ||
				            !strcmp(mem, "forward_2") || !strcmp(mem, "forward_pair") ||
				            !strcmp(mem, "forward_bilinear")))
					return parser_torch_make_type(p, TYPE_TENSOR, NULL);
				if (mem && (!strcmp(mem, "param_count") || !strcmp(mem, "child_count"))) {
					Type *it = arena_alloc(p->arena, sizeof(Type));
					it->kind = TYPE_I64;
					return it;
				}
				if (mem && (!strcmp(mem, "save") || !strcmp(mem, "load") || !strcmp(mem, "load_base") ||
				            !strcmp(mem, "train") || !strcmp(mem, "eval") || !strcmp(mem, "zero_grad") ||
				            !strcmp(mem, "to"))) {
					Type *vt = arena_alloc(p->arena, sizeof(Type));
					vt->kind = TYPE_VOID;
					return vt;
				}
			}
			if (callee->data.member_access.object->type == NODE_MEMBER_ACCESS) {
				Type *ct = parser_deduce_node_type(p, callee->data.member_access.object);
				if (ct && ct->kind == TYPE_NN_MODULE)
					return parser_torch_make_type(p, TYPE_TENSOR, NULL);
			}
		}
	}
	if (n->type == NODE_MEMBER_ACCESS) {
		Type *ot = parser_deduce_node_type(p, n->data.member_access.object);
		if (ot) {
			while (ot->kind == TYPE_PTR || ot->kind == TYPE_AMP) {
				if (!ot->inner) break;
				ot = ot->inner;
			}
			if ((ot->kind == TYPE_SLICE || ot->kind == TYPE_STRIDE || ot->kind == TYPE_ARRAY || ot->kind == TYPE_VEC) &&
				n->data.member_access.member &&
				strcmp(n->data.member_access.member, "len") == 0) {
				Type *t = arena_alloc(p->arena, sizeof(Type));
				t->kind = TYPE_I64;
				return t;
			}
			if ((ot->kind == TYPE_SIMD) && n->data.member_access.member &&
			    (!strcmp(n->data.member_access.member, "lo") || !strcmp(n->data.member_access.member, "hi"))) {
				return parser_simd_make_type(p, ot->inner->kind, ot->array_len / 2, ot->is_native_simd, 0);
			}
			if (ot->kind == TYPE_TENSOR && n->data.member_access.member) {
				const char *m = n->data.member_access.member;
				if (!strcmp(m, "grad"))
					return parser_torch_make_type(p, TYPE_TENSOR, NULL);
				if (!strcmp(m, "ndim") || !strcmp(m, "numel")) {
					Type *t = arena_alloc(p->arena, sizeof(Type));
					t->kind = TYPE_I64;
					return t;
				}
				if (!strcmp(m, "device") || !strcmp(m, "dtype") || !strcmp(m, "requires_grad")) {
					Type *t = arena_alloc(p->arena, sizeof(Type));
					t->kind = TYPE_I32;
					return t;
				}
			}
			if (ot->kind == TYPE_NN_MODULE && n->data.member_access.member) {
				const char *m = n->data.member_access.member;
				if (!strcmp(m, "len")) {
					Type *t = arena_alloc(p->arena, sizeof(Type));
					t->kind = TYPE_I64;
					return t;
				}
				if (!strcmp(m, "save") || !strcmp(m, "load") || !strcmp(m, "load_base") ||
				    !strcmp(m, "train") || !strcmp(m, "eval") || !strcmp(m, "zero_grad") ||
				    !strcmp(m, "param_count") || !strcmp(m, "child_count") ||
				    !strcmp(m, "to") || !strcmp(m, "forward") || !strcmp(m, "forward_qkv") ||
				    !strcmp(m, "forward_2") || !strcmp(m, "forward_pair") ||
				    !strcmp(m, "forward_bilinear")) {
					return NULL;
				}
				if (ot->name && parser_is_model_name(p, ot->name)) {
					ASTNode *fd = parser_model_find_field(p, ot->name, m);
					if (fd && fd->data_type) return fd->data_type;
					if (!strcmp(m, "weight") || !strcmp(m, "bias") ||
					    !strcmp(m, "running_mean") || !strcmp(m, "running_var") ||
					    !strcmp(m, "num_batches_tracked"))
						return parser_torch_make_type(p, TYPE_TENSOR, NULL);
					return NULL;
				}
				if (!strcmp(m, "weight") || !strcmp(m, "bias") ||
				    !strcmp(m, "running_mean") || !strcmp(m, "running_var") ||
				    !strcmp(m, "num_batches_tracked"))
					return parser_torch_make_type(p, TYPE_TENSOR, NULL);
				return parser_torch_make_type(p, TYPE_NN_MODULE, NULL);
			}
			if (ot->kind == TYPE_STRUCT && n->data.member_access.member) {
				return parser_find_field_type(p, ot, n->data.member_access.member);
			}
		}
	}
	if (n->type == NODE_CAST) {
		return n->data_type;
	}
	if (n->type == NODE_STRUCT_LITERAL) {
		return n->data_type;
	}
	return NULL;
}

static int parser_has_type_parameter(Type *type) {
    return type && ((type->kind==TYPE_STRUCT && type->name && !strcmp(type->name,"T")) ||
        parser_has_type_parameter(type->inner) || parser_has_type_parameter(type->error));
}

static Type *parser_infer_type_parameter(Type *formal, Type *actual) {
    if (!formal || !actual) return NULL;
    if (formal->kind==TYPE_STRUCT && formal->name && !strcmp(formal->name,"T")) return actual;
    Type *found=parser_infer_type_parameter(formal->inner,actual->inner);
    return found ? found : parser_infer_type_parameter(formal->error,actual->error);
}

/* Printing and inferred locals need the same concrete return shape as
 * specialization. A generic ref<T> parameter infers T from its element,
 * and named argument order never chooses the wrong inference operand. */
Type *parser_call_return_type(Parser *p,int signature,ASTNode *arguments) {
	Type *ret=p->fn_sigs[signature].ret;
	if (!parser_has_type_parameter(ret))
		return ret;
	ASTNode *position=arguments;
	for (ASTNode *parameter=p->fn_sigs[signature].parameters; parameter; parameter=parameter->next) {
		ASTNode *argument=NULL;
		for (ASTNode *a=arguments; a; a=a->next)
			if (a->has_arg_label && !strcmp(a->arg_label,parameter->data.var_decl.name)) { argument=a; break; }
		if (!argument) {
			while (position && position->has_arg_label) position=position->next;
			argument=position;
			if (position) position=position->next;
		}
		Type *formal=parameter->data_type;
		Type *actual=parser_deduce_node_type(p,argument);
		Type *inferred=parser_infer_type_parameter(formal,actual);
		if (inferred) {
			char *name="T";
			return parser_clone_and_subst_type(p->arena,ret,1,&name,&inferred,NULL,NULL);
		}
	}
	return ret;
}

int parser_select_signature(Parser *p, const char *name, ASTNode *arguments, const char *module) {
    int found=-1, candidates=0, best=-1, best_cost=1000000;
    for (int i=0; i<p->fn_sig_count; ++i) {
        ParserSignature *signature=&p->fn_sigs[i];
        if (strcmp(signature->name,name)) continue;
        if (module && (!signature->declaration || !signature->declaration->module_name ||
                       strcmp(signature->declaration->module_name, module))) continue;
        found=i; ++candidates;
        ASTNode *position=arguments;
        int count=0; for (ASTNode *a=arguments; a; a=a->next) ++count;
        if (count!=signature->nparams) continue;
        int cost=0, ok=1;
        for (ASTNode *formal=signature->parameters; formal && ok; formal=formal->next) {
            ASTNode *argument=NULL;
            for (ASTNode *a=arguments; a; a=a->next)
                if (a->has_arg_label && !strcmp(a->arg_label,formal->data.var_decl.name)) { argument=a; break; }
            if (!argument) {
                while (position && position->has_arg_label) position=position->next;
                argument=position; if (position) position=position->next;
            }
            Type *actual=parser_deduce_node_type(p,argument), *expected=formal->data_type;
            if (wky_types_same(actual,expected)) continue;
            if (expected && expected->kind==TYPE_PTR && wky_types_same(expected->inner,actual)) { ++cost; continue; }
            ok=0;
        }
        if (ok && cost<best_cost) { best=i; best_cost=cost; }
        else if (ok && cost==best_cost) best=-1;
    }
    return candidates==1 ? found : best;
}
