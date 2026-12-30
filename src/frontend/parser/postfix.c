#include "internal.h"

static ASTNode *parser_postfix_inner(Parser *p);

static void stamp_simd_or_atomic_call_type(Parser *p, ASTNode *call, const char *name, Type *arg) {
	if (!name || !call) return;
	if (!strcmp(name, "simd_sum") || !strcmp(name, "simd_max") || !strcmp(name, "simd_min")) {
		if (arg && arg->kind == TYPE_SIMD && arg->inner) call->data_type = arg->inner;
	} else if (!strcmp(name, "simd_mask_any") || !strcmp(name, "simd_mask_all")) {
		call->data_type = parser_bool_result_type(p);
	} else if (!strcmp(name, "simd_mask_first")) {
		Type *mt = arena_alloc(p->arena, sizeof(Type));
		mt->kind = TYPE_I64;
		call->data_type = mt;
	} else if (!strcmp(name, "simd_mask_count") || !strcmp(name, "simd_mask_bits")) {
		Type *mt = arena_alloc(p->arena, sizeof(Type));
		mt->kind = TYPE_U64;
		call->data_type = mt;
	} else if (!strcmp(name, "__wky_atomic_load") || !strcmp(name, "__wky_atomic_exchange") ||
	           !strcmp(name, "__wky_atomic_fetch_add") || !strcmp(name, "__wky_atomic_fetch_sub") ||
	           !strcmp(name, "__wky_atomic_fetch_and") || !strcmp(name, "__wky_atomic_fetch_or") ||
	           !strcmp(name, "__wky_atomic_fetch_xor") || !strcmp(name, "__wky_atomic_fetch_min") ||
	           !strcmp(name, "__wky_atomic_fetch_max")) {
		if (arg && arg->kind == TYPE_ATOMIC && arg->inner) call->data_type = arg->inner;
	} else if (!strcmp(name, "__wky_atomic_cas") || !strcmp(name, "__wky_atomic_cas_strong") ||
	           !strcmp(name, "__wky_atomic_cas_weak") || !strcmp(name, "__wky_atomic_is_lock_free") ||
	           !strcmp(name, "__wky_atomic_is_always_lock_free") ||
	           !strcmp(name, "atomic_is_lock_free") || !strcmp(name, "atomic_always_lock_free")) {
		call->data_type = parser_bool_result_type(p);
	} else if (!strcmp(name, "__wky_atomic_store") || !strcmp(name, "__wky_atomic_wait") ||
	           !strcmp(name, "__wky_atomic_notify_one") || !strcmp(name, "__wky_atomic_notify_all") ||
	           !strcmp(name, "atomic_fence")) {
		Type *vt = arena_alloc(p->arena, sizeof(Type));
		vt->kind = TYPE_VOID;
		call->data_type = vt;
	}
}

ASTNode *parser_postfix(Parser *p) {
	Token start=p->cur;
	ASTNode *node=parser_postfix_inner(p);
	if (node && !node->column) {
		node->line=start.line; node->column=(int)start.posA; node->span_length=(int)start.len;
	}
	return node;
}

static ASTNode *parser_postfix_inner(Parser *p) {
	ASTNode *expr = parser_primary(p);
	while (expr) {
		// TypeName { ... } in expression position: a struct literal. The
		// identifier must name a declared struct, so `if (x) { ... }`-style
		// blocks after bare identifiers never reach here.
		if (p->cur.type == TOK_LBRACE && expr->type == NODE_VAR_REF) {
			int names_struct = expr->data_type && expr->data_type->argument_count;
			ASTNode *st_node = NULL;
			for (int si = 0; si < p->struct_name_count; si++) {
				if (strcmp(p->struct_names[si],
						   expr->data.var_ref.name) == 0) {
					names_struct = 1;
					st_node = p->struct_nodes[si];
					break;
				}
			}
			if (!names_struct) {
				for (int gi = 0; gi < p->generic_struct_count; gi++) {
					if (strcmp(p->generic_structs[gi].name,
							   expr->data.var_ref.name) == 0) {
						names_struct = 1;
						st_node = p->generic_structs[gi].node;
						break;
					}
				}
			}
			if (names_struct) {
				if (st_node && st_node->module_name && p->cur_module &&
					strcmp(st_node->module_name, p->cur_module) != 0 && !st_node->is_pub) {
					parser_report_error(p, "E0006: struct '%s' is private to its module",
								 st_node->data.struct_decl.name);
				}
				Type *st_t = arena_alloc(p->arena, sizeof(Type));
				st_t->kind = TYPE_STRUCT;
				st_t->name = expr->data.var_ref.name;
				ASTNode *lit = parser_struct_literal(p);
				lit->data_type = expr->data_type && expr->data_type->argument_count ? expr->data_type : st_t;
				if (st_node && st_node->module_name && p->cur_module &&
					strcmp(st_node->module_name, p->cur_module) != 0) {
					for (StructInitItem *it = lit->data.struct_lit.items; it; it = it->next) {
						if (it->field_name) {
							for (ASTNode *f = st_node->data.struct_decl.fields; f; f = f->next) {
								if (strcmp(f->data.var_decl.name, it->field_name) == 0) {
									if (!f->is_pub) {
										parser_report_error(p, "E0006: field '%s' on struct '%s' is private to its module",
													 it->field_name, st_node->data.struct_decl.name);
									}
									break;
								}
							}
						}
					}
				}
				return lit;
			}
		}
		if (p->cur.type == TOK_DOT && expr->type == NODE_VAR_REF) {
			const char *sname = expr->data.var_ref.name;
            parser_require_impls(p, sname);
			Token next_tok = lexer_peek(p->lexer);
			if (!strcmp(sname, "memory_order") && next_tok.type == TOK_IDENTIFIER) {
				long ord_val = -1;
				if (!strcmp(next_tok.text, "relaxed")) ord_val = 0;
				else if (!strcmp(next_tok.text, "acquire")) ord_val = 1;
				else if (!strcmp(next_tok.text, "release")) ord_val = 2;
				else if (!strcmp(next_tok.text, "acq_rel")) ord_val = 3;
				else if (!strcmp(next_tok.text, "seq_cst")) ord_val = 4;
				if (ord_val >= 0) {
					parser_advance(p); // eat '.'
					parser_advance(p); // eat order name
					ASTNode *lit = arena_alloc(p->arena, sizeof(ASTNode));
					lit->type = NODE_LITERAL;
					lit->line = p->prev.line;
					lit->data.literal.i64_val = ord_val;
					Type *mt = arena_alloc(p->arena, sizeof(Type));
					mt->kind = TYPE_ENUM;
					mt->name = "memory_order";
					lit->data_type = mt;
					expr = lit;
					continue;
				}
			}
			if (parser_is_enum_name(p, sname) && next_tok.type == TOK_IDENTIFIER) {
				EnumVariant *ev = parser_find_enum_variant_in_parser(p, sname, next_tok.text);
				if (ev) {
					parser_advance(p); // eat '.'
					parser_advance(p); // eat variant name
					char *mangled=parser_qualified_name(p,sname,"_",ev->name);
					Type *en_t = arena_alloc(p->arena, sizeof(Type));
					en_t->kind = TYPE_ENUM;
					en_t->name = (char *)sname;

					if (ev->payload_count == 0 && p->cur.type != TOK_LPAREN) {
						ASTNode *call = arena_alloc(p->arena, sizeof(ASTNode));
						call->type = NODE_CALL;
						call->line = p->prev.line;
						ASTNode *callee = arena_alloc(p->arena, sizeof(ASTNode));
						callee->type = NODE_VAR_REF;
						callee->data.var_ref.name = arena_strdup(p->arena, mangled);
						call->data.call.callee = callee;
						call->data.call.args = NULL;
						call->data_type = en_t;
						expr = call;
						continue;
					} else {
						ASTNode *vref = arena_alloc(p->arena, sizeof(ASTNode));
						vref->type = NODE_VAR_REF;
						vref->data.var_ref.name = arena_strdup(p->arena, mangled);
						vref->data_type = en_t;
						vref->line = p->prev.line;
						expr = vref;
						continue;
					}
				}
			}
			if (next_tok.type == TOK_IDENTIFIER) {
				char *mangled=parser_qualified_name(p,sname,"__",next_tok.text);
				ASTNode *cdecl = parser_associated_constant(p,mangled);
				if (cdecl && cdecl->type == NODE_VAR_DECL && cdecl->data.var_decl.is_const) {
					parser_advance(p); // eat '.'
					parser_advance(p); // eat identifier
					if (!wky_member_visible(cdecl, p->cur_module))
						parser_report_error_code(p, STILL_E_SCOPE, "private associated constant '%s' on struct '%s'",
									 next_tok.text, sname);
					ASTNode *cref = arena_alloc(p->arena, sizeof(ASTNode));
					cref->type = NODE_VAR_REF;
					cref->data.var_ref.name = arena_strdup(p->arena, mangled);
					cref->data_type = cdecl->data_type;
					cref->line = p->prev.line;
					expr = cref;
					continue;
				}
			}
		}
		if (p->cur.type == TOK_DOT) {
			parser_advance(p);
			// SoA rewrite (IDEAS 2.7): `ps[i].x` on a @soa struct value
			// becomes `ps.x[i]` -- member access binds before indexing, so
			// each field is its own contiguous array. Applied at parse time
			// by rebuilding the node chain.
			if (expr->type == NODE_INDEX &&
				expr->data.index.object->type == NODE_VAR_REF &&
				parser_is_soa_struct_var(
					p, expr->data.index.object->data.var_ref.name)) {
				char *mname2 = p->cur.text;
				if (parser_is_ident_like(p->cur.type))
					parser_advance(p);
				else
					parser_consume(p, TOK_IDENTIFIER, "Expected member name");
				ASTNode *member2 = arena_alloc(p->arena, sizeof(ASTNode));
				member2->type = NODE_MEMBER_ACCESS;
				member2->data.member_access.object =
					expr->data.index.object;
				member2->data.member_access.member = mname2;
				ASTNode *index2 = arena_alloc(p->arena, sizeof(ASTNode));
				index2->type = NODE_INDEX;
				index2->line = expr->line;
				index2->data.index.object = member2;
				index2->data.index.index = expr->data.index.index;
				expr = index2;
				continue;
			}
			ASTNode *member = arena_alloc(p->arena, sizeof(ASTNode));
			member->type = NODE_MEMBER_ACCESS;
			member->line = p->prev.line;
			member->data.member_access.object = expr;
			char *mname = NULL;
			if (p->cur.type == TOK_INT_LIT) {
				char buf[32];
				snprintf(buf, sizeof(buf), "_%s", p->cur.text);
				mname = arena_strdup(p->arena, buf);
				parser_advance(p);
			} else if (parser_is_ident_like(p->cur.type)) {
				mname = p->cur.text;
				parser_advance(p);
			} else {
				mname = p->cur.text;
				parser_consume(p, TOK_IDENTIFIER, "Expected member name");
			}
			member->data.member_access.member = mname;
			// Slice builtins: `xs.len` is i64, `xs.data` is T*. Bare var
			// refs need the decl-table lookup; typed exprs carry it already.
			if (!member->data_type) {
				Type *obj_t = NULL;
				if (expr->type == NODE_VAR_REF) {
					ASTNode *decl =
						parser_find_decl(p, expr->data.var_ref.name);
					obj_t = decl ? decl->data_type : NULL;
				} else {
					obj_t = expr->data_type;
				}
				if (!obj_t)
					obj_t = parser_deduce_node_type(p, expr);
				if (obj_t && obj_t->kind == TYPE_PTR && obj_t->inner)
					obj_t = obj_t->inner;
				if (obj_t && (obj_t->kind == TYPE_SLICE ||
							  obj_t->kind == TYPE_ARRAY)) {
					if (strcmp(member->data.member_access.member,
							   "len") == 0) {
						Type *lt = arena_alloc(p->arena, sizeof(Type));
						lt->kind = TYPE_I64;
						member->data_type = lt;
					} else if (strcmp(member->data.member_access.member,
									  "data") == 0) {
						Type *pt = arena_alloc(p->arena, sizeof(Type));
						pt->kind = TYPE_PTR;
						pt->inner = obj_t->inner;
						member->data_type = pt;
					}
				} else if (obj_t && obj_t->kind == TYPE_SIMD && obj_t->inner &&
				           (!strcmp(member->data.member_access.member, "lo") ||
				            !strcmp(member->data.member_access.member, "hi"))) {
					member->data_type = parser_simd_make_type(
						p, obj_t->inner->kind, obj_t->array_len / 2, obj_t->is_native_simd, 0);
				}
			}
			if (p->cur.type != TOK_LPAREN) member = parser_field_access(p, member);
			if (p->cur.type == TOK_LBRACE && mname && !strcmp(mname, "step")) {
				Type *ot = parser_deduce_node_type(p, expr);
				if (ot && ot->kind == TYPE_OPTIM) {
					ASTNode *sb = arena_alloc(p->arena, sizeof(ASTNode));
					sb->type = NODE_STEP_BLOCK;
					sb->line = member->line;
					sb->data.step_block.optim = expr;
					sb->data.step_block.body = parser_step_block_body(p);
					sb->data_type = parser_torch_make_type(p, TYPE_TENSOR, NULL);
					expr = sb;
					continue;
				}
			}
			expr = member;
		} else if (p->cur.type == TOK_ARROW) {
			parser_advance(p);
			// Transform expr->member to (*expr).member
			ASTNode *deref = arena_alloc(p->arena, sizeof(ASTNode));
			deref->type = NODE_DEREF;
			deref->data.deref.expr = expr;

			// Type Inference for Deref
			if (expr->data_type && expr->data_type->kind == TYPE_PTR) {
				deref->data_type = expr->data_type->inner;
			}

			ASTNode *member = arena_alloc(p->arena, sizeof(ASTNode));
			member->type = NODE_MEMBER_ACCESS;
			member->line = p->prev.line;
			member->data.member_access.object = deref;
			char *arr_mname = NULL;
			if (p->cur.type == TOK_INT_LIT) {
				char buf[32];
				snprintf(buf, sizeof(buf), "_%s", p->cur.text);
				arr_mname = arena_strdup(p->arena, buf);
				parser_advance(p);
			} else if (parser_is_ident_like(p->cur.type)) {
				arr_mname = p->cur.text;
				parser_advance(p);
			} else {
				arr_mname = p->cur.text;
				parser_consume(p, TOK_IDENTIFIER, "Expected member name after ->");
			}
			member->data.member_access.member = arr_mname;
			if (p->cur.type != TOK_LPAREN) member = parser_field_access(p, member);
			if (p->cur.type == TOK_LBRACE && arr_mname && !strcmp(arr_mname, "step")) {
				Type *ot = parser_deduce_node_type(p, expr);
				if (ot && ot->kind == TYPE_OPTIM) {
					ASTNode *sb = arena_alloc(p->arena, sizeof(ASTNode));
					sb->type = NODE_STEP_BLOCK;
					sb->line = member->line;
					sb->data.step_block.optim = expr;
					sb->data.step_block.body = parser_step_block_body(p);
					sb->data_type = parser_torch_make_type(p, TYPE_TENSOR, NULL);
					expr = sb;
					continue;
				}
			}
			expr = member;
		} else if (p->cur.type == TOK_LBRACKET) {
			parser_advance(p);
			ASTNode *idx = NULL;
			int is_slice = 0;
			int is_inclusive = 0;
			int has_length = 0;
			ASTNode *start_node = NULL;
			ASTNode *end_node = NULL;
			ASTNode *range_value = NULL;

			// SIMD shuffle lambda: v[i => i ^ 1]
			if (p->cur.type == TOK_IDENTIFIER && lexer_peek(p->lexer).type == TOK_FAT_ARROW) {
				char *lparam = p->cur.text;
				parser_advance(p); // param
				parser_advance(p); // '=>'
				ASTNode *lbody = parser_expr(p);
				parser_consume(p, TOK_RBRACKET, "Expected ']' after shuffle lambda");
				ASTNode *sh = arena_alloc(p->arena, sizeof(ASTNode));
				sh->type = NODE_SIMD_SHUFFLE;
				sh->line = p->cur.line;
				sh->data.simd_shuffle.target = expr;
				sh->data.simd_shuffle.is_lambda = 1;
				sh->data.simd_shuffle.lambda_param = lparam;
				sh->data.simd_shuffle.lambda_body = lbody;
				sh->data_type = parser_deduce_node_type(p, sh);
				expr = sh;
				continue;
			}

			// SIMD Python-slice shuffle: v[::-1], v[::2]
			if (p->cur.type == TOK_COLON && lexer_peek(p->lexer).type == TOK_COLON) {
				parser_advance(p);
				parser_advance(p);
				ASTNode *step_expr = parser_expr(p);
				long step_val = 0;
				if (step_expr && step_expr->type == NODE_LITERAL) {
					step_val = (long)step_expr->data.literal.i64_val;
				} else if (step_expr && step_expr->type == NODE_BINARY_OP &&
				           step_expr->data.bin_op.op == TOK_MINUS &&
				           step_expr->data.bin_op.left && step_expr->data.bin_op.left->type == NODE_LITERAL &&
				           step_expr->data.bin_op.right && step_expr->data.bin_op.right->type == NODE_LITERAL) {
					step_val = (long)(step_expr->data.bin_op.left->data.literal.i64_val -
					                  step_expr->data.bin_op.right->data.literal.i64_val);
				} else {
					parser_report_error_code(p, STILL_E_TYPE, "SIMD slice step must be a constant integer (-1 or 2)");
				}
				parser_consume(p, TOK_RBRACKET, "Expected ']' after SIMD slice shuffle");
				if (step_val != -1 && step_val != 2)
					parser_report_error_code(p, STILL_E_TYPE, "SIMD slice step must be -1 or 2");
				ASTNode *sh = arena_alloc(p->arena, sizeof(ASTNode));
				sh->type = NODE_SIMD_SHUFFLE;
				sh->line = p->cur.line;
				sh->data.simd_shuffle.target = expr;
				sh->data.simd_shuffle.is_slice = 1;
				sh->data.simd_shuffle.slice_start = 0;
				sh->data.simd_shuffle.slice_step = (int)step_val;
				sh->data_type = parser_deduce_node_type(p, sh);
				expr = sh;
				continue;
			}

			if (p->cur.type == TOK_DOTDOT || p->cur.type == TOK_DOTDOTEQ) {
				is_slice = 1;
				is_inclusive = (p->cur.type == TOK_DOTDOTEQ);
				parser_advance(p);
				if (p->cur.type != TOK_RBRACKET &&
					!(p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "step"))) {
					end_node = parser_expr(p);
				}
			} else {
				idx = parser_expr(p);
				// SIMD Python-slice shuffle with start: v[1::2]
				if (p->cur.type == TOK_COLON && lexer_peek(p->lexer).type == TOK_COLON) {
					parser_advance(p);
					parser_advance(p);
					ASTNode *step_expr = parser_expr(p);
					long start_val = (idx && idx->type == NODE_LITERAL) ? (long)idx->data.literal.i64_val : -1;
					long step_val = (step_expr && step_expr->type == NODE_LITERAL) ? (long)step_expr->data.literal.i64_val : 0;
					parser_consume(p, TOK_RBRACKET, "Expected ']' after SIMD slice shuffle");
					if (start_val < 0 || start_val > 1 || step_val != 2)
						parser_report_error_code(p, STILL_E_TYPE, "SIMD slice shuffle expects [::-1], [::2], or [1::2]");
					ASTNode *sh = arena_alloc(p->arena, sizeof(ASTNode));
					sh->type = NODE_SIMD_SHUFFLE;
					sh->line = p->cur.line;
					sh->data.simd_shuffle.target = expr;
					sh->data.simd_shuffle.is_slice = 1;
					sh->data.simd_shuffle.slice_start = (int)start_val;
					sh->data.simd_shuffle.slice_step = (int)step_val;
					sh->data_type = parser_deduce_node_type(p, sh);
					expr = sh;
					continue;
				}
				// Tensor multi-axis indexing: img[0, label] -> img[0][label]
				if (p->cur.type == TOK_COMMA) {
					Type *et = parser_deduce_node_type(p, expr);
					if (et && et->kind == TYPE_TENSOR) {
						ASTNode *cur_e = expr;
						ASTNode *cur_i = idx;
						for (;;) {
							ASTNode *ix = arena_alloc(p->arena, sizeof(ASTNode));
							ix->type = NODE_INDEX;
							ix->line = p->prev.line;
							ix->data.index.object = cur_e;
							ix->data.index.index = cur_i;
							ix->data_type = parser_torch_make_type(p, TYPE_TENSOR, NULL);
							cur_e = ix;
							if (p->cur.type != TOK_COMMA) break;
							parser_advance(p);
							cur_i = parser_expr(p);
						}
						parser_consume(p, TOK_RBRACKET, "Expected ']' after tensor indices");
						expr = cur_e;
						continue;
					}
					// SIMD index-list shuffle: v[3, 2, 1, 0] or (a, b)[0, 4, 1, 5]
					ASTNode *sh = arena_alloc(p->arena, sizeof(ASTNode));
					sh->type = NODE_SIMD_SHUFFLE;
					sh->line = p->cur.line;
					if (expr->type == NODE_STRUCT_LITERAL && expr->data.struct_lit.items &&
					    expr->data.struct_lit.items->next && !expr->data.struct_lit.items->next->next &&
					    expr->data.struct_lit.items->field_name &&
					    !strcmp(expr->data.struct_lit.items->field_name, "_0") &&
					    expr->data.struct_lit.items->next->field_name &&
					    !strcmp(expr->data.struct_lit.items->next->field_name, "_1")) {
						sh->data.simd_shuffle.target = expr->data.struct_lit.items->value;
						sh->data.simd_shuffle.target2 = expr->data.struct_lit.items->next->value;
					} else {
						sh->data.simd_shuffle.target = expr;
					}
					int ic = 0;
					ASTNode *cur_idx = idx;
					for (;;) {
						if (ic >= 64) {
							parser_report_error_code(p, STILL_E_ARITY, "SIMD shuffle supports up to 64 lanes");
							break;
						}
						if (!cur_idx || cur_idx->type != NODE_LITERAL) {
							parser_report_error_code(p, STILL_E_TYPE, "SIMD shuffle lane index must be a constant integer");
							sh->data.simd_shuffle.indices[ic++] = 0;
						} else {
							sh->data.simd_shuffle.indices[ic++] = (int32_t)cur_idx->data.literal.i64_val;
						}
						if (p->cur.type != TOK_COMMA) break;
						parser_advance(p);
						cur_idx = parser_expr(p);
					}
					sh->data.simd_shuffle.index_count = ic;
					parser_consume(p, TOK_RBRACKET, "Expected ']' after SIMD shuffle indices");
					sh->data_type = parser_deduce_node_type(p, sh);
					expr = sh;
					continue;
				}
				if (p->cur.type == TOK_DOTDOT || p->cur.type == TOK_DOTDOTEQ) {
					is_slice = 1;
					is_inclusive = (p->cur.type == TOK_DOTDOTEQ);
					start_node = idx;
					parser_advance(p);
					if (p->cur.type != TOK_RBRACKET) {
						end_node = parser_expr(p);
					}
				} else if (idx && idx->type == NODE_RANGE) {
					is_slice = 1;
					is_inclusive = idx->data.range.is_inclusive;
					has_length = idx->data.range.has_length;
					start_node = idx->data.range.left;
					end_node = idx->data.range.right;
				} else if (idx) {
					Type *index_type = parser_deduce_node_type(p, idx);
					if (index_type && index_type->is_range) {
						is_slice = 1;
						range_value = idx;
					}
				}
			}
			ASTNode *step_node = (idx && idx->type == NODE_RANGE) ? idx->data.range.step : NULL;
			if (is_slice && !step_node && p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "step")) {
				parser_advance(p);
				step_node = parser_expr(p);
			}
			parser_consume(p, TOK_RBRACKET, "Expected ']' after index");

			if (is_slice) {
				ASTNode *sindex = arena_alloc(p->arena, sizeof(ASTNode));
				sindex->type = NODE_SLICE_INDEX;
				sindex->line = p->cur.line;
				sindex->data.slice_index.object = expr;
				sindex->data.slice_index.start = start_node;
				sindex->data.slice_index.end = end_node;
				sindex->data.slice_index.step = step_node;
				sindex->data.slice_index.range_value = range_value;
				sindex->data.slice_index.is_inclusive = is_inclusive;
				sindex->data.slice_index.has_length = has_length;

				Type *base = parser_deduce_node_type(p, expr);
				if (base && (base->kind == TYPE_REF || base->kind == TYPE_AMP) && base->inner)
					base = base->inner;
				Type *elem_t = base ? base->inner : NULL;
				if (!elem_t) {
					elem_t = arena_alloc(p->arena, sizeof(Type));
					elem_t->kind = TYPE_I32;
				}
				Type *slice_t = arena_alloc(p->arena, sizeof(Type));
				slice_t->kind = step_node ? TYPE_STRIDE : TYPE_SLICE;
				slice_t->inner = elem_t;
				slice_t->is_text = base && base->is_text;
				sindex->data_type = slice_t;
				expr = sindex;
				continue;
			}

			ASTNode *index = arena_alloc(p->arena, sizeof(ASTNode));
			index->type = NODE_INDEX;
			index->line = p->cur.line;
			index->module_name = p->cur_module;
			index->data.index.object = expr;
			index->data.index.index = idx;
			// Element type: peel one array/pointer/slice layer.
			if (!index->data_type && expr->type == NODE_VAR_REF) {
				ASTNode *decl = parser_find_decl(p, expr->data.var_ref.name);
				if (decl && decl->data_type &&
					(decl->data_type->kind == TYPE_ARRAY ||
					 decl->data_type->kind == TYPE_PTR ||
					 decl->data_type->kind == TYPE_SLICE ||
					 decl->data_type->kind == TYPE_AMP ||
                         decl->data_type->kind == TYPE_OWNER || decl->data_type->kind == TYPE_REF))
					index->data_type = decl->data_type->inner;
			}
			if (expr->data_type && expr->data_type->kind == TYPE_TENSOR) {
				index->data_type = parser_torch_make_type(p, TYPE_TENSOR, NULL);
			} else if (expr->data_type &&
				(expr->data_type->kind == TYPE_ARRAY ||
				 expr->data_type->kind == TYPE_PTR ||
				 expr->data_type->kind == TYPE_SLICE ||
				 expr->data_type->kind == TYPE_AMP ||
                     expr->data_type->kind == TYPE_OWNER || expr->data_type->kind == TYPE_REF)) {
				index->data_type = expr->data_type->inner;
			}
			// Operator-provided indexing (IDEAS 1.2): `g[i]` on a struct
			// with impl `self_index` becomes that call -- the expression's
			// type is the METHOD'S return type, stamped here so downstream
			// consumers (varargs str decay, coercions) see it.
			if (!index->data_type) {
				Type *ibase = parser_deduce_node_type(p, expr);
				if (ibase && ibase->kind == TYPE_STRUCT && ibase->name) {
					parser_require_impls(p, ibase->name);
					char *imethod=parser_qualified_name(p,ibase->name,"__","self_index");
					ASTNode operand = *expr, key = *idx;
					operand.next = &key;
					key.next = NULL;
					int signature = parser_select_signature(p, imethod, &operand, NULL);
					if (signature >= 0) index->data_type = p->fn_sigs[signature].ret;
					if (parser_fn_sig_known(p, imethod)) index->data.index.overload_name = imethod;
					char *setter = parser_qualified_name(p, ibase->name, "__", "self_index_set");
					if (parser_fn_sig_known(p, setter)) index->data.index.setter_name = setter;
				}
			}
			expr = index;
		} else if (p->cur.type == TOK_LPAREN) {
			parser_advance(p);

			// --- NEW: Detect Method Call and Transform ---
			int is_method_call = 0;
			ASTNode *self_obj = NULL;
			char *struct_name = NULL;
			char *method_name = NULL;

			int is_assoc_call = 0; // Type.fn(...) associated-function call
			if (expr->type == NODE_MEMBER_ACCESS) {
				self_obj = expr->data.member_access.object;
				method_name = expr->data.member_access.member;

				// Associated functions first: `Vec.new(...)` where the
				// object NAMES a struct (not a variable) and `Vec__new`
				// exists. The callee mangles; nothing is injected -- the
				// declared signature IS the argument list.
				if (self_obj->type == NODE_VAR_REF && method_name) {
					const char *tname =
						self_obj->data.var_ref.name;
					int t_is_struct = 0;
					for (int si = 0; si < p->struct_name_count; si++) {
						if (strcmp(p->struct_names[si], tname) == 0) {
							t_is_struct = 1;
							break;
						}
					}
					if (t_is_struct && !parser_find_decl(p, tname)) {
						char *amangled=parser_qualified_name(p,tname,"__",method_name);
						if (parser_fn_sig_known(p, amangled)) {
							struct_name = arena_strdup(p->arena, tname);
							is_method_call = 1;
							is_assoc_call = 1;
						}
					}
				}

				// Resolve the receiver's struct type. A bare var ref looks
				// up its declaration; a member chain (`d.Base.who()`) walks
				// each hop's declared field type; a deref peels one pointer.
				Type *recv_t = NULL;
				if (self_obj->type == NODE_VAR_REF) {
					ASTNode *decl = parser_find_decl(p, self_obj->data.var_ref.name);
					recv_t = decl ? decl->data_type : NULL;
					// `c.bump()` where c is Counter*: peel one pointer layer
					// so pointer receivers resolve like value ones.
					if (recv_t && (recv_t->kind == TYPE_PTR || recv_t->kind == TYPE_AMP || recv_t->kind == TYPE_REF || recv_t->kind == TYPE_OWNER) && recv_t->inner)
						recv_t = recv_t->inner;
				} else if (self_obj->type == NODE_MEMBER_ACCESS) {
					// Walk the chain from the root, following declared
					// field types (embedding paths included).
					ASTNode *root = self_obj;
					while (root->type == NODE_MEMBER_ACCESS)
						root = root->data.member_access.object;
					if (root->type == NODE_VAR_REF ||
						root->type == NODE_DEREF) {
						if (self_obj->data_type) {
							recv_t = self_obj->data_type;
						} else {
							// Rebuild type by walking fields of the root's
							// struct through each named hop.
							ASTNode *chain[32];
							int cn = 0;
							for (ASTNode *h = self_obj;
								 h && h->type == NODE_MEMBER_ACCESS &&
									 cn < 32;
								 h = h->data.member_access.object)
								chain[cn++] = h;
							ASTNode *rdecl =
								root->type == NODE_VAR_REF
									? parser_find_decl(
										  p,
										  root->data.var_ref.name)
									: NULL;
							Type *cur_t =
								rdecl ? rdecl->data_type : NULL;
							if (cur_t && cur_t->kind == TYPE_PTR &&
								cur_t->inner)
								cur_t = cur_t->inner;
							for (int hi = cn - 1; hi >= 0 && cur_t;
								 hi--) {
								const char *hop =
									chain[hi]->data.member_access
										.member;
								Type *next_t =
									parser_find_field_type(p, cur_t, hop);
								cur_t = next_t;
							}
							recv_t = cur_t;
						}
					}
					if (recv_t && (recv_t->kind == TYPE_PTR || recv_t->kind == TYPE_AMP || recv_t->kind == TYPE_REF || recv_t->kind == TYPE_OWNER) && recv_t->inner)
						recv_t = recv_t->inner;
				} else if (self_obj->type == NODE_DEREF) {
					ASTNode *inner = self_obj->data.deref.expr;
					if (inner->type == NODE_VAR_REF) {
						ASTNode *decl = parser_find_decl(p, inner->data.var_ref.name);
						if (decl && decl->data_type &&
							decl->data_type->kind == TYPE_PTR &&
							decl->data_type->inner &&
							decl->data_type->inner->kind == TYPE_STRUCT) {
							recv_t = decl->data_type->inner;
						}
					}
				}
				if (!recv_t) {
					recv_t = parser_deduce_node_type(p, self_obj);
					if (recv_t && (recv_t->kind == TYPE_PTR || recv_t->kind == TYPE_AMP || recv_t->kind == TYPE_REF || recv_t->kind == TYPE_OWNER) && recv_t->inner)
						recv_t = recv_t->inner;
				}
				if (recv_t && (recv_t->kind == TYPE_STRUCT || recv_t->kind == TYPE_NN_MODULE) && recv_t->name) {
					if (recv_t->kind == TYPE_STRUCT) {
						struct_name = recv_t->name;
						is_method_call = 1;
					} else {
						const char *owner = NULL;
						if (parser_model_has_method(p, recv_t->name, method_name, &owner) && owner) {
							struct_name = (char *)owner;
							is_method_call = 1;
						} else {
							char *mm = parser_qualified_name(p, recv_t->name, "__", method_name);
							if (parser_fn_sig_known(p, mm)) {
								struct_name = recv_t->name;
								is_method_call = 1;
							}
						}
					}
				}
			}
			// ---------------------------------------------

			ASTNode *call = arena_alloc(p->arena, sizeof(ASTNode));
			call->type = NODE_CALL;
			call->module_name=p->cur_module;
			call->line = p->prev.line;

			// Parse arguments: positional `expr` or named `name: expr`.
			// Named args carry their label on the node (var_decl.name);
			// codegen matches them to parameters by name and reorders.
			ASTNode *head = NULL;
			ASTNode **tail = &head;
			while (!p->had_error && p->cur.type != TOK_RPAREN && p->cur.type != TOK_EOF) {
				ASTNode *arg = NULL;
				int call_arg_mode = 0;
				if (p->cur.type == TOK_MUT ||
				    (p->cur.type == TOK_IDENTIFIER &&
				     (!strcmp(p->cur.text, "take") || !strcmp(p->cur.text, "out") ||
				      !strcmp(p->cur.text, "read")))) {
					Token nx = lexer_peek(p->lexer);
					int is_read_kw = (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "read"));
					int mode_follows = nx.type == TOK_IDENTIFIER || nx.type == TOK_STAR ||
					                   nx.type == TOK_AMP || (!is_read_kw && nx.type == TOK_LPAREN);
					if (mode_follows) {
						if (is_read_kw) {
							parser_report_error_code(p, STILL_E_TYPE,
								"immutable read-only is now the silent default; remove 'read' at call site");
							return expr;
						}
						call_arg_mode = (p->cur.type == TOK_MUT) ? 2 :
						                (!strcmp(p->cur.text, "take") ? 3 : 4);
						parser_advance(p);
					}
				}
				if ((parser_is_ident_like(p->cur.type) || p->cur.type == TOK_BATCH) &&
					lexer_peek(p->lexer).type == TOK_COLON) {
					char *label = p->cur.text;
					parser_advance(p); // name
					parser_advance(p); // ':'
					if (label && !strcmp(label, "dtype") &&
					    p->cur.type >= TOK_BOOL && p->cur.type <= TOK_F64) {
						arg = arena_alloc(p->arena, sizeof(ASTNode));
						arg->type = NODE_STRING_LIT;
						arg->line = p->cur.line;
						arg->data.str_lit.s_val = arena_strdup(p->arena, p->cur.text);
						arg->data.str_lit.len = strlen(p->cur.text);
						parser_advance(p);
					} else {
						arg = parser_expr(p);
					}
					if (arg) {
						arg->has_arg_label = 1;
						arg->arg_label = arena_strdup(p->arena, label);
					}
				} else {
					arg = parser_expr(p);
				}
				if (arg && arg->type == NODE_RANGE && !arg->data.range.step &&
				    p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "step")) {
					parser_advance(p);
					arg->data.range.step = parser_expr(p);
				}
				if (arg && call_arg_mode) arg->arg_mode = call_arg_mode;
				*tail = arg;
				if (arg) {
					tail = &(*tail)->next;
					if (p->cur.type == TOK_COMMA)
						parser_advance(p);
				} else
					break;
			}
			parser_consume(p, TOK_RPAREN, "Expected ')' after arguments");

			if (self_obj && method_name && !is_method_call) {
				Type *base = parser_deduce_node_type(p, self_obj);
				if (base && (base->kind == TYPE_REF || base->kind == TYPE_AMP)) base = base->inner;
				if (base && (base->kind == TYPE_ARRAY || base->kind == TYPE_SLICE) &&
					(!strcmp(method_name, "find") || !strcmp(method_name, "count") ||
					 !strcmp(method_name, "ct_eq") || !strcmp(method_name, "try_copy_from"))) {
					Type *result = arena_alloc(p->arena, sizeof(*result));
					result->kind = !strcmp(method_name, "count") ? TYPE_U64 : TYPE_BOOL;
					if (!strcmp(method_name, "find") || !strcmp(method_name, "try_copy_from")) {
						Type *index = arena_alloc(p->arena, sizeof(*index));
						index->kind = TYPE_I64;
						result->kind = TYPE_OPTION;
						result->inner = index;
					}
					call->data_type = result;
					call->data.call.callee = expr;
					call->data.call.args = head;
					expr = call;
					continue;
				}
				if (base && (base->kind == TYPE_ARRAY || base->kind == TYPE_SLICE) &&
					(!strcmp(method_name, "split_at") || !strcmp(method_name, "try_split_at"))) {
					int fallible = !strcmp(method_name, "try_split_at");
					if (!head || head->next || head->type == NODE_RANGE) {
						parser_report_error_code(p, STILL_E_TYPE,
							fallible ? "try_split_at expects one index" : "split_at expects one index");
						return expr;
					}
					Type *view = arena_alloc(p->arena, sizeof(*view));
					view->kind = TYPE_SLICE;
					view->origin_access = 1;
					view->inner = base->inner;
					view->is_text = base->is_text;
					Type *pair = parser_get_or_create_tuple_type(p, (Type *[]){view, view}, 2);
					call->type = NODE_SLICE_SPLIT;
					call->data.slice_split.object = self_obj;
					call->data.slice_split.index = head;
					call->data.slice_split.is_fallible = fallible;
					call->data.slice_split.view_type = view;
					if (fallible) {
						Type *opt = arena_alloc(p->arena, sizeof(*opt));
						opt->kind = TYPE_OPTION;
						opt->inner = pair;
						call->data_type = opt;
					} else {
						call->data_type = pair;
					}
					expr = call;
					continue;
				}
				if (base && (base->kind == TYPE_ARRAY || base->kind == TYPE_SLICE) &&
					(!strcmp(method_name, "get") || !strcmp(method_name, "clamp"))) {
					int clamp = !strcmp(method_name, "clamp");
					Type *arg_type = head ? parser_deduce_node_type(p, head) : NULL;
					int reusable = arg_type && arg_type->is_range;
					if (!head || head->next || (clamp && head->type != NODE_RANGE && !reusable)) {
						parser_report_error_code(p, STILL_E_TYPE,
							clamp ? "clamp expects one range" : "get expects one index or range");
						return expr;
					}
					ASTNode *slice = arena_alloc(p->arena, sizeof(*slice));
					Type *view = arena_alloc(p->arena, sizeof(*view));
					slice->type = NODE_SLICE_INDEX;
					slice->line = call->line;
					slice->data.slice_index.object = self_obj;
					slice->data.slice_index.clamp_range = clamp;
					slice->data_type = view;
					view->kind = TYPE_SLICE;
					view->inner = base->inner;
					view->is_text = base->is_text;
					if (head->type == NODE_RANGE) {
						slice->data.slice_index.start = head->data.range.left;
						slice->data.slice_index.end = head->data.range.right;
						slice->data.slice_index.is_inclusive = head->data.range.is_inclusive;
						slice->data.slice_index.has_length = head->data.range.has_length;
						slice->data.slice_index.step = head->data.range.step;
						if (head->data.range.step) view->kind = TYPE_STRIDE;
						slice->data.slice_index.get_range = !clamp;
					} else if (reusable) {
						slice->data.slice_index.range_value = head;
						slice->data.slice_index.get_range = !clamp;
					} else {
						slice->data.slice_index.start = head;
						slice->data.slice_index.get_element = 1;
						view->kind = TYPE_REF;
						view->is_text = 0;
					}
					if (!clamp) {
						Type *option = arena_alloc(p->arena, sizeof(*option));
						option->kind = TYPE_OPTION;
						option->inner = view;
						slice->data_type = option;
					}
					expr = slice;
					continue;
				}
			}

			// Rewrite standard collection calls before specialization, so method
			// syntax goes through the same intrinsic or verified function path.
			if (self_obj && method_name) {
				const char *name = NULL;
				int wrap_rev = 0;
				Type *receiver = parser_deduce_node_type(p, self_obj);
				if (receiver && receiver->kind == TYPE_REF) receiver = receiver->inner;
				if (receiver && receiver->kind == TYPE_VEC) {
					static const struct { const char *method, *function; } methods[] = {
						{"push", "vec_push"}, {"pop", "std_vec_pop"}, {"get", "std_vec_get"},
						{"view", "read_view"}, {"len", "vec_len"}, {"capacity", "vec_capacity"},
						{"empty", "vec_empty"}, {"reserve", "vec_reserve"},
						{"try_reserve", "vec_try_reserve"}, {"iter", "iter_vec"},
						{"iter_ref", "iter_vec_ref"}
					};
					for (size_t i = 0; i < sizeof(methods) / sizeof(methods[0]); ++i)
						if (!strcmp(methods[i].method, method_name)) { name = methods[i].function; break; }
					if (!name && !strcmp(method_name, "rev_iter")) {
						name = "iter_vec";
						wrap_rev = 1;
					}
					if (!name && (!strcmp(method_name, "try_drain") || !strcmp(method_name, "try_splice") ||
					              !strcmp(method_name, "try_insert") || !strcmp(method_name, "try_extend"))) {
						Type *len_t = arena_alloc(p->arena, sizeof(*len_t));
						len_t->kind = TYPE_I64;
						Type *opt_t = arena_alloc(p->arena, sizeof(*opt_t));
						opt_t->kind = TYPE_OPTION;
						opt_t->inner = len_t;
						call->data_type = opt_t;
						call->data.call.callee = expr;
						call->data.call.args = head;
						expr = call;
						continue;
					}
					if (!name && (!strcmp(method_name, "drain") || !strcmp(method_name, "splice") ||
					              !strcmp(method_name, "insert") || !strcmp(method_name, "extend"))) {
						Type *vt = arena_alloc(p->arena, sizeof(*vt));
						vt->kind = TYPE_VOID;
						call->data_type = vt;
						call->data.call.callee = expr;
						call->data.call.args = head;
						expr = call;
						continue;
					}
					if (name) {
						self_obj->next = head;
						head = self_obj;
					}
				} else if (receiver && receiver->kind == TYPE_SLICE) {
					if (!strcmp(method_name, "iter") && !head) name = "iter_slice";
					else if (!strcmp(method_name, "iter_ref") && !head) name = "iter_slice_ref";
					else if (!strcmp(method_name, "rev_iter") && !head) { name = "iter_slice"; wrap_rev = 1; }
					else if (!strcmp(method_name, "bytes") && !head &&
					         (receiver->is_text || (receiver->inner && receiver->inner->kind == TYPE_U8)))
						name = "iter_bytes";
					else if (!strcmp(method_name, "chars") && !head && receiver->is_text)
						name = "iter_chars";
					if (name) {
						self_obj->next = head;
						head = self_obj;
					} else if (receiver->inner && (!strcmp(method_name, "min") || !strcmp(method_name, "max"))) {
						call->data_type = receiver->inner;
					} else if (receiver->inner && (!strcmp(method_name, "sum") || !strcmp(method_name, "dot"))) {
						TypeKind ek = receiver->inner->kind;
						if (ek == TYPE_I128 || ek == TYPE_U128) call->data_type = receiver->inner;
						else {
							Type *rt = arena_alloc(p->arena, sizeof(*rt));
							rt->kind = (ek == TYPE_F16 || ek == TYPE_BF16 || ek == TYPE_F32 || ek == TYPE_F64) ? TYPE_F64 :
							           (ek == TYPE_U8 || ek == TYPE_U16 || ek == TYPE_U32 || ek == TYPE_U64) ? TYPE_U64 : TYPE_I64;
							call->data_type = rt;
						}
					} else if (!strcmp(method_name, "find") || !strcmp(method_name, "try_copy_from")) {
						Type *it = arena_alloc(p->arena, sizeof(*it)); it->kind = TYPE_I64;
						Type *ot = arena_alloc(p->arena, sizeof(*ot)); ot->kind = TYPE_OPTION; ot->inner = it;
						call->data_type = ot;
					} else if (!strcmp(method_name, "count")) {
						Type *ut = arena_alloc(p->arena, sizeof(*ut)); ut->kind = TYPE_U64;
						call->data_type = ut;
					} else if (!strcmp(method_name, "ct_eq")) {
						call->data_type = parser_bool_result_type(p);
					}
				} else if (receiver && receiver->kind == TYPE_STRIDE) {
					if (!strcmp(method_name, "iter") && !head) name = "iter_stride";
					else if (!strcmp(method_name, "rev_iter") && !head) { name = "iter_stride"; wrap_rev = 1; }
					if (name) {
						self_obj->next = head;
						head = self_obj;
					} else if (receiver->inner && (!strcmp(method_name, "min") || !strcmp(method_name, "max"))) {
						call->data_type = receiver->inner;
					} else if (receiver->inner && (!strcmp(method_name, "sum") || !strcmp(method_name, "dot"))) {
						TypeKind ek = receiver->inner->kind;
						if (ek == TYPE_I128 || ek == TYPE_U128) call->data_type = receiver->inner;
						else {
							Type *rt = arena_alloc(p->arena, sizeof(*rt));
							rt->kind = (ek == TYPE_F16 || ek == TYPE_BF16 || ek == TYPE_F32 || ek == TYPE_F64) ? TYPE_F64 :
							           (ek == TYPE_U8 || ek == TYPE_U16 || ek == TYPE_U32 || ek == TYPE_U64) ? TYPE_U64 : TYPE_I64;
							call->data_type = rt;
						}
					} else if (!strcmp(method_name, "find")) {
						Type *it = arena_alloc(p->arena, sizeof(*it)); it->kind = TYPE_I64;
						Type *ot = arena_alloc(p->arena, sizeof(*ot)); ot->kind = TYPE_OPTION; ot->inner = it;
						call->data_type = ot;
					} else if (!strcmp(method_name, "count")) {
						Type *ut = arena_alloc(p->arena, sizeof(*ut)); ut->kind = TYPE_U64;
						call->data_type = ut;
					} else if (!strcmp(method_name, "ct_eq")) {
						call->data_type = parser_bool_result_type(p);
					}
				} else if (receiver && receiver->kind == TYPE_ARRAY) {
					if (!strcmp(method_name, "iter") && !head) name = "iter_slice";
					else if (!strcmp(method_name, "iter_ref") && !head) name = "iter_slice_ref";
					else if (!strcmp(method_name, "rev_iter") && !head) { name = "iter_slice"; wrap_rev = 1; }
					if (name) {
						ASTNode *sl = arena_alloc(p->arena, sizeof(*sl));
						sl->type = NODE_SLICE_INDEX;
						sl->line = self_obj->line;
						sl->data.slice_index.object = self_obj;
						Type *st = arena_alloc(p->arena, sizeof(*st));
						st->kind = TYPE_SLICE;
						st->inner = receiver->inner;
						sl->data_type = st;
						sl->next = head;
						head = sl;
					} else if (receiver->inner && (!strcmp(method_name, "min") || !strcmp(method_name, "max"))) {
						call->data_type = receiver->inner;
					} else if (receiver->inner && (!strcmp(method_name, "sum") || !strcmp(method_name, "dot"))) {
						TypeKind ek = receiver->inner->kind;
						if (ek == TYPE_I128 || ek == TYPE_U128) call->data_type = receiver->inner;
						else {
							Type *rt = arena_alloc(p->arena, sizeof(*rt));
							rt->kind = (ek == TYPE_F16 || ek == TYPE_BF16 || ek == TYPE_F32 || ek == TYPE_F64) ? TYPE_F64 :
							           (ek == TYPE_U8 || ek == TYPE_U16 || ek == TYPE_U32 || ek == TYPE_U64) ? TYPE_U64 : TYPE_I64;
							call->data_type = rt;
						}
					} else if (!strcmp(method_name, "find") || !strcmp(method_name, "try_copy_from")) {
						Type *it = arena_alloc(p->arena, sizeof(*it)); it->kind = TYPE_I64;
						Type *ot = arena_alloc(p->arena, sizeof(*ot)); ot->kind = TYPE_OPTION; ot->inner = it;
						call->data_type = ot;
					} else if (!strcmp(method_name, "count")) {
						Type *ut = arena_alloc(p->arena, sizeof(*ut)); ut->kind = TYPE_U64;
						call->data_type = ut;
					} else if (!strcmp(method_name, "ct_eq")) {
						call->data_type = parser_bool_result_type(p);
					}
				} else if (receiver && receiver->kind == TYPE_STRUCT && receiver->name) {
					int expl_n = 0;
					for (ASTNode *a = head; a; a = a->next) expl_n++;
					if (!parser_struct_has_method(p, receiver->name, method_name, expl_n + 1)) {
						int needs_iter = 0;
						Type *item_t = parser_iter_item_type(p, receiver, &needs_iter);
						if (item_t && !needs_iter) {
							if (!strcmp(method_name, "zip") && expl_n == 1) name = "iter_zip";
							else if (!strcmp(method_name, "zip_shortest") && expl_n == 1) name = "iter_zip_shortest";
							else if (!strcmp(method_name, "chain") && expl_n == 1) name = "iter_chain";
							else if (!strcmp(method_name, "skip") && expl_n == 1) name = "iter_skip_fwd";
							else if (!strcmp(method_name, "step_by") && expl_n == 1) name = "iter_step_fwd";
							else if (!strcmp(method_name, "count") && expl_n == 0) name = "iter_count";
							else if (!strcmp(method_name, "min") && expl_n == 0) name = "iter_min";
							else if (!strcmp(method_name, "max") && expl_n == 0) name = "iter_max";
							else if (!strcmp(method_name, "first") && expl_n == 0) name = "iter_first";
							else if (!strcmp(method_name, "last") && expl_n == 0) name = "iter_last";
							else if (!strcmp(method_name, "nth") && expl_n == 1) name = "iter_nth";
							else if (!strcmp(method_name, "advance_by") && expl_n == 1) name = "iter_advance_by";
							else if (!strcmp(method_name, "collect_vec") && expl_n == 0) name = "iter_collect_vec";
							else if (!strcmp(method_name, "sum") && expl_n == 0) {
								if (item_t->kind == TYPE_I128)
									name = "iter_sum_i128";
								else if (item_t->kind == TYPE_U128)
									name = "iter_sum_u128";
								else if (item_t->kind == TYPE_F32 || item_t->kind == TYPE_F64 ||
								         item_t->kind == TYPE_F16 || item_t->kind == TYPE_BF16)
									name = "iter_sum_f64";
								else if (item_t->kind == TYPE_U8 || item_t->kind == TYPE_U16 ||
								         item_t->kind == TYPE_U32 || item_t->kind == TYPE_U64)
									name = "iter_sum_u64";
								else
									name = "iter_sum_i64";
							}
							if (name) {
								self_obj->next = head;
								head = self_obj;
							}
						}
					}
				}
				if (!name && receiver && receiver->kind == TYPE_SIMD) {
					if (!strcmp(method_name, "sum")) name = "simd_sum";
					else if (!strcmp(method_name, "max")) name = "simd_max";
					else if (!strcmp(method_name, "min")) name = "simd_min";
					if (name) {
						self_obj->next = head;
						head = self_obj;
					}
				} else if (receiver && receiver->kind == TYPE_SIMD_MASK) {
					if (!strcmp(method_name, "any")) name = "simd_mask_any";
					else if (!strcmp(method_name, "all")) name = "simd_mask_all";
					else if (!strcmp(method_name, "first")) name = "simd_mask_first";
					else if (!strcmp(method_name, "count")) name = "simd_mask_count";
					else if (!strcmp(method_name, "bits")) name = "simd_mask_bits";
					if (name) {
						self_obj->next = head;
						head = self_obj;
					}
				} else if (receiver && receiver->kind == TYPE_STRUCT && receiver->name &&
				           !strcmp(method_name, "entry") &&
				           (!strcmp(receiver->name, "map_u64") ||
				            !strcmp(receiver->name, "bytes_map") ||
				            !strcmp(receiver->name, "ordered_map_u64"))) {
					name = !strcmp(receiver->name, "map_u64") ? "map_u64_entry_mut"
					     : (!strcmp(receiver->name, "bytes_map") ? "bytes_map_entry_mut"
					        : "ordered_map_entry_mut");
					self_obj->next = head;
					head = self_obj;
				} else if (receiver && receiver->kind == TYPE_ATOMIC) {
					if (!strcmp(method_name, "load")) name = "__wky_atomic_load";
					else if (!strcmp(method_name, "store")) name = "__wky_atomic_store";
					else if (!strcmp(method_name, "exchange")) name = "__wky_atomic_exchange";
					else if (!strcmp(method_name, "cas")) name = "__wky_atomic_cas";
					else if (!strcmp(method_name, "compare_exchange_strong")) name = "__wky_atomic_cas_strong";
					else if (!strcmp(method_name, "compare_exchange_weak")) name = "__wky_atomic_cas_weak";
					else if (!strcmp(method_name, "fetch_add")) name = "__wky_atomic_fetch_add";
					else if (!strcmp(method_name, "fetch_sub")) name = "__wky_atomic_fetch_sub";
					else if (!strcmp(method_name, "fetch_and")) name = "__wky_atomic_fetch_and";
					else if (!strcmp(method_name, "fetch_or")) name = "__wky_atomic_fetch_or";
					else if (!strcmp(method_name, "fetch_xor")) name = "__wky_atomic_fetch_xor";
					else if (!strcmp(method_name, "fetch_min")) name = "__wky_atomic_fetch_min";
					else if (!strcmp(method_name, "fetch_max")) name = "__wky_atomic_fetch_max";
					else if (!strcmp(method_name, "wait")) name = "__wky_atomic_wait";
					else if (!strcmp(method_name, "notify_one")) name = "__wky_atomic_notify_one";
					else if (!strcmp(method_name, "notify_all")) name = "__wky_atomic_notify_all";
					else if (!strcmp(method_name, "is_lock_free")) name = "__wky_atomic_is_lock_free";
					else if (!strcmp(method_name, "is_always_lock_free")) name = "__wky_atomic_is_always_lock_free";
					if (name) {
						call->data.call.compiler_generated = 1;
						self_obj->next = head;
						head = self_obj;
					}
				} else if (self_obj->type == NODE_MEMBER_ACCESS) {
					ASTNode *root = self_obj->data.member_access.object;
					if (root && root->type == NODE_VAR_REF && !strcmp(root->data.var_ref.name, "std") &&
					    !parser_find_decl(p, "std")) {
						const char *module = self_obj->data.member_access.member;
						if (!strcmp(module, "algo")) name = parser_qualified_name(p, "std_algo", "_", method_name);
						if (!strcmp(module, "vec")) {
							if (!strcmp(method_name, "new")) name = "vec_new";
							if (!strcmp(method_name, "with_capacity")) name = "vec_with_capacity";
						}
					} else if (root && root->type == NODE_MEMBER_ACCESS &&
					           root->data.member_access.object &&
					           root->data.member_access.object->type == NODE_VAR_REF &&
					           !strcmp(root->data.member_access.object->data.var_ref.name, "std") &&
					           !strcmp(root->data.member_access.member, "simd") &&
					           !parser_find_decl(p, "std")) {
						const char *arch = self_obj->data.member_access.member;
						if (!strcmp(arch, "neon") || !strcmp(arch, "avx512") || !strcmp(arch, "avx2")) {
							char *pfx = parser_qualified_name(p, "std_simd", "_", arch);
							name = parser_qualified_name(p, pfx, "_", method_name);
						}
					}
				}
				if (name) {
					ASTNode *callee = arena_alloc(p->arena, sizeof(*callee));
					callee->type = NODE_VAR_REF;
					callee->line = expr->line;
					callee->module_name = expr->module_name;
					callee->data.var_ref.name = arena_strdup(p->arena, name);
					call->data.call.callee = callee;
					call->data.call.args = head;
					if (!strncmp(name, "iter_", 5)) {
						int iter_fn_known = parser_fn_sig_known(p, name);
						for (int gi = 0; gi < p->generic_function_count && !iter_fn_known; ++gi) {
							if (p->generic_functions[gi]->data.func.name &&
							    !strcmp(p->generic_functions[gi]->data.func.name, name))
								iter_fn_known = 1;
						}
						if (!iter_fn_known) {
							parser_report_error_code(p, STILL_E_TYPE,
								"'.%s()' requires 'import std.iter;'", method_name);
							expr = call;
							continue;
						}
					}
					parser_specialize_call(p, call);
					stamp_simd_or_atomic_call_type(p, call, name, receiver);
					if (!call->data_type) call->data_type = parser_deduce_node_type(p, call);
					if (wrap_rev && !p->had_error) {
						ASTNode *rcall = arena_alloc(p->arena, sizeof(*rcall));
						rcall->type = NODE_CALL;
						rcall->line = expr->line;
						ASTNode *rcallee = arena_alloc(p->arena, sizeof(*rcallee));
						rcallee->type = NODE_VAR_REF;
						rcallee->line = expr->line;
						rcallee->module_name = expr->module_name;
						rcallee->data.var_ref.name = "iter_rev";
						rcall->data.call.callee = rcallee;
						rcall->data.call.args = call;
						parser_specialize_call(p, rcall);
						if (!rcall->data_type) rcall->data_type = parser_deduce_node_type(p, rcall);
						expr = rcall;
					} else {
						expr = call;
					}
					continue;
				}
			}

            if (parser_interface_call(p, call, expr, head)) {
                expr = call;
                continue;
            }
            int known_struct_method = 0;
            if (is_method_call && struct_name && method_name) {
                parser_require_impls(p, struct_name);
                char *mm_check = parser_qualified_name(p, struct_name, "__", method_name);
                if (parser_fn_sig_known(p, mm_check)) known_struct_method = 1;
            }
            Type *callee_type = known_struct_method ? NULL : parser_deduce_node_type(p, expr);
            if (expr->type == NODE_VAR_REF && parser_is_model_name(p, expr->data.var_ref.name) &&
                !parser_find_decl(p, expr->data.var_ref.name)) {
                char *ctor = parser_qualified_name(p, expr->data.var_ref.name, "__", "new");
                ASTNode *new_callee = arena_alloc(p->arena, sizeof(ASTNode));
                new_callee->type = NODE_VAR_REF;
                new_callee->line = expr->line;
                new_callee->data.var_ref.name = ctor;
                call->data.call.callee = new_callee;
                call->data.call.args = head;
                call->data_type = parser_torch_make_type(p, TYPE_NN_MODULE, expr->data.var_ref.name);
                expr = call;
                continue;
            }
            if (!is_method_call && callee_type && callee_type->kind == TYPE_NN_MODULE) {
                if (callee_type->name && parser_is_model_name(p, callee_type->name)) {
                    char *fwd = parser_qualified_name(p, callee_type->name, "__", "forward");
                    ASTNode *fwd_callee = arena_alloc(p->arena, sizeof(ASTNode));
                    fwd_callee->type = NODE_VAR_REF;
                    fwd_callee->line = expr->line;
                    fwd_callee->data.var_ref.name = fwd;
                    expr->next = head;
                    call->data.call.callee = fwd_callee;
                    call->data.call.args = expr;
                    int sig = parser_select_signature(p, fwd, call->data.call.args, NULL);
                    call->data_type = sig >= 0 ? parser_call_return_type(p, sig, call->data.call.args)
                                               : parser_torch_make_type(p, TYPE_TENSOR, NULL);
                } else {
                    call->data.call.callee = expr;
                    call->data.call.args = head;
                    call->data_type = parser_torch_make_type(p, TYPE_TENSOR, NULL);
                }
                expr = call;
                continue;
            }
            if (callee_type && callee_type->kind == TYPE_CALLBACK && !callee_type->name) {
                expr->data_type = callee_type;
                call->data.call.callee = expr;
                call->data.call.args = head;
                call->data_type = callee_type->inner;
                expr = call;
                continue;
            }
            if (!known_struct_method && callee_type &&
                (callee_type->kind == TYPE_BOX_LAMBDA ||
                 (callee_type->kind == TYPE_STRUCT && parser_is_lambda_struct_name(p, callee_type->name, NULL)))) {
                ASTNode *lcall = parser_try_rewrite_lambda_call(p, expr, head, expr->line);
                if (lcall) {
                    expr = lcall;
                    continue;
                }
            }
			if (is_method_call && struct_name) {
                parser_require_impls(p, struct_name);
				// 1. Mangle the name: "User" + "_" + "add" -> "User_add"
				// (arena-owned: mangled names live as long as the AST)
				size_t len = strlen(struct_name) + strlen(method_name) + 4;
				char *mangled = arena_alloc(p->arena, len);
				snprintf(mangled, len, "%s__%s", struct_name, method_name);

				// 2. Change Callee to a simple VAR_REF (Function Name)
				ASTNode *new_callee = arena_alloc(p->arena, sizeof(ASTNode));
				new_callee->type = NODE_VAR_REF;
				new_callee->data.var_ref.name = mangled;
				call->data.call.callee = new_callee;


				// Look at the full overload set when binding a receiver.
				// Preserve instance-qualified calls with explicitly supplied
				// parameters (such as `k.add(a, b)`) when no receiver applies.
				int expl_args = 0;
				for (ASTNode *a3 = head; a3; a3 = a3->next)
					expl_args++;
				int inject_self = 0;
				int outer_known = 0;
				if (!is_assoc_call) {
					int legacy_receiver = 0;
					int explicit_arguments = 0;
					for (int si2 = p->fn_sig_count - 1; si2 >= 0; si2--) {
						ParserSignature *signature = &p->fn_sigs[si2];
						if (strcmp(signature->name, mangled)) continue;
						outer_known = 1;
						if (signature->nparams == expl_args) explicit_arguments = 1;
						if (signature->nparams != expl_args + 1) continue;
						if (signature->declaration && signature->declaration->data.func.has_receiver)
							inject_self = 1;
						else legacy_receiver = 1;
					}
					if (!inject_self && !explicit_arguments) inject_self = legacy_receiver;
				}
				// Embedding promotion (IDEAS 3): `e.describe()` where
				// describe lives on an EMBEDDED Person retargets to
				// Person__describe with the receiver rewritten to
				// e.Person. Parse-time rewrite -- codegen sees an ordinary
				// method call, so the emitted code costs exactly what a
				// hand-written e.Person.describe() would.
				if (!is_assoc_call && !outer_known) {
					WkyMemberPath path = parser_promoted_method_path(p, struct_name, method_name);
					if (path.matches == 1 && path.depth) {
						new_callee->data.var_ref.name = path.member->data.func.name;
						for (unsigned hop = 0; hop < path.depth; ++hop) {
							ASTNode *member = arena_alloc(p->arena, sizeof(*member));
							member->type = NODE_MEMBER_ACCESS;
							member->line = self_obj->line;
							member->module_name = p->cur_module;
							member->data.member_access.object = self_obj;
							member->data.member_access.member = path.fields[hop]->data.var_decl.name;
							member->data_type = path.fields[hop]->data_type;
							self_obj = member;
						}
						inject_self = 1;
					}
				}
				if (inject_self) {
					ASTNode *self_arg = self_obj;
					self_arg->next = head;
					call->data.call.args = self_arg;
				} else {
					call->data.call.args = head;
				}
			} else {
				int is_print = 0;
				int is_println = 0;
				if (expr->type == NODE_VAR_REF) {
					ASTNode *decl = parser_find_decl(p, expr->data.var_ref.name);
					if (!decl || decl->type != NODE_FUNC_DECL) {
						if (strcmp(expr->data.var_ref.name, "print") == 0) is_print = 1;
						else if (strcmp(expr->data.var_ref.name, "println") == 0) is_println = 1;
					}
				} else if (expr->type == NODE_MEMBER_ACCESS &&
						   expr->data.member_access.object->type == NODE_VAR_REF &&
						   strcmp(expr->data.member_access.object->data.var_ref.name, "stdc") == 0) {
					if (strcmp(expr->data.member_access.member, "print") == 0) is_print = 1;
					else if (strcmp(expr->data.member_access.member, "println") == 0) is_println = 1;
				}

				if (is_print || is_println) {
					parser_desugar_print_call(p, call, head, is_println);
				} else {
					// Standard function call behavior
					call->data.call.callee = expr;
					call->data.call.args = head;

				}
			}

            parser_pack_format_args(p, call);
            parser_specialize_call(p, call);
			// Stamp the call's type from the callee's declared return
			// type, so `let x = f()` infers the real type (f32 stays f32)
			// instead of falling back to u32 and truncating the value.
			{
				ASTNode *leaf = call->data.call.callee;
				while (leaf && leaf->type == NODE_MEMBER_ACCESS)
					leaf = leaf->data.member_access.object;
				const char *nm =
					(leaf && leaf->type == NODE_VAR_REF)
						? leaf->data.var_ref.name
						: NULL;
				if (nm) {
                    int signature=parser_select_signature(p,nm,call->data.call.args,leaf->data.var_ref.import_module);
                    if (signature>=0 && p->fn_sigs[signature].declaration &&
                        p->fn_sigs[signature].declaration->data.func.is_destructor)
                        parser_report_error_code(p, STILL_E_TYPE, "destructors run automatically; use release on the owning value");
                    if (signature>=0) call->data_type=parser_call_return_type(p,signature,call->data.call.args);
                    if (signature>=0 && p->fn_sigs[signature].declaration &&
                        p->fn_sigs[signature].declaration->data.func.is_kernel) {
                        for (ASTNode *ka = call->data.call.args; ka; ka = ka->next) {
                            Type *kat = parser_deduce_node_type(p, ka);
                            if (kat && kat->kind == TYPE_TENSOR) {
                                call->data_type = parser_torch_make_type(p, TYPE_TENSOR, NULL);
                                break;
                            }
                        }
                    }
				}
			}
			// The process API returns a sized byte view, including for inferred locals.
			ASTNode *std_call = call->type == NODE_CALL ? call->data.call.callee : NULL;
			if (std_call && std_call->type == NODE_VAR_REF) {
				const char *name = std_call->data.var_ref.name;
				Type *arg = call->data.call.args ? parser_deduce_node_type(p, call->data.call.args) : NULL;
				const char *numeric_op = !strncmp(name,"checked_",8) ? name+8 :
					!strncmp(name,"wrap_",5) ? name+5 : !strncmp(name,"sat_",4) ? name+4 : NULL;
				if (numeric_op && (!strcmp(numeric_op,"add") || !strcmp(numeric_op,"sub") ||
					!strcmp(numeric_op,"mul")) && arg)
					call->data_type=arg;
				if (!strncmp(name,"lossy_",6)) {
					const char *names[]={"i8","u8","i16","u16","i32","u32","i64","u64","i128","u128",NULL};
					TypeKind kinds[]={TYPE_I8,TYPE_U8,TYPE_I16,TYPE_U16,TYPE_I32,TYPE_U32,TYPE_I64,TYPE_U64,TYPE_I128,TYPE_U128};
					for (unsigned i=0;names[i];++i) if (!strcmp(name+6,names[i])) {
						Type *t=arena_alloc(p->arena,sizeof(*t)); t->kind=kinds[i]; call->data_type=t; break;
					}
				}
				if (!strcmp(name, "adopt_resource") || !strcmp(name, "resource_address")) {
					Type *type = arena_alloc(p->arena, sizeof(*type));
					type->kind = TYPE_RESOURCE;
					if (!strcmp(name, "resource_address")) {
						type->kind = TYPE_PTR;
						type->inner = arena_alloc(p->arena, sizeof(*type->inner));
						type->inner->kind = TYPE_U8;
					}
					call->data_type = type;
				} else if (!strcmp(name, "ref_of") || !strcmp(name, "ref_slice") ||
					!strcmp(name, "move") || !strcmp(name, "clone") || !strcmp(name, "try_clone")) {
					if (arg) {
						Type *mt = arena_alloc(p->arena, sizeof(Type));
						*mt = *arg;
						if (!strcmp(name, "ref_of") || !strcmp(name, "ref_slice")) mt->kind = TYPE_REF;
                        if (!strcmp(name,"ref_of") && arg->kind!=TYPE_OWNER && arg->kind!=TYPE_REF)
                            mt->inner=arg->kind==TYPE_ARRAY ? arg->inner : arg;
						if ((!strcmp(name,"clone") || !strcmp(name,"try_clone")) &&
                            (arg->kind==TYPE_OWNER || arg->kind==TYPE_REF)) mt->kind=TYPE_OWNER;
						call->data_type = mt;
					}
				} else if (!strcmp(name, "simd_sum") || !strcmp(name, "simd_max") || !strcmp(name, "simd_min") ||
				           !strcmp(name, "simd_mask_any") || !strcmp(name, "simd_mask_all") ||
				           !strcmp(name, "simd_mask_first") || !strcmp(name, "simd_mask_count") ||
				           !strcmp(name, "simd_mask_bits") || !strncmp(name, "__wky_atomic_", 13) ||
				           !strcmp(name, "atomic_is_lock_free") || !strcmp(name, "atomic_always_lock_free") ||
				           !strcmp(name, "atomic_fence")) {
					stamp_simd_or_atomic_call_type(p, call, name, arg);
				} else if (!strcmp(name, "wide") && arg && arg->kind == TYPE_SIMD && arg->inner) {
					call->data_type = parser_deduce_node_type(p, call);
				} else if ((!strcmp(name, "narrow") || !strcmp(name, "narrow_sat")) && std_call->data_type && arg && arg->kind == TYPE_SIMD) {
					call->data_type = parser_simd_make_type(p, std_call->data_type->kind, arg->array_len, arg->is_native_simd, 0);
				} else if ((!strcmp(name, "unzip2") || !strcmp(name, "unzip3")) && std_call->data_type) {
					int k = !strcmp(name, "unzip3") ? 3 : 2;
					Type *ts[3] = { std_call->data_type, std_call->data_type, std_call->data_type };
					call->data_type = parser_get_or_create_tuple_type(p, ts, k);
				} else if (!strcmp(name, "atomic_new") && arg) {
					Type *at = arena_alloc(p->arena, sizeof(Type));
					at->kind = TYPE_ATOMIC;
					at->inner = arg;
					call->data_type = at;
				} else if (!strcmp(name, "mem_len") || !strcmp(name, "mem_metric") || !strcmp(name,"mem_capacity") ||
					!strcmp(name,"try_resize") || !strcmp(name,"resize") ||
					!strcmp(name, "allocated") || !strcmp(name, "ref_overlaps") || !strcmp(name, "arena")) {
					Type *mt = arena_alloc(p->arena, sizeof(Type));
					mt->kind = !strcmp(name, "arena") ? TYPE_ARENA :
						(!strcmp(name, "allocated") || !strcmp(name,"try_resize") || !strcmp(name, "ref_overlaps")) ? TYPE_BOOL :
						!strcmp(name,"resize") ? TYPE_I32 : TYPE_U64;
					call->data_type = mt;
				}
			}
			if (std_call && std_call->type == NODE_MEMBER_ACCESS &&
				strcmp(std_call->data.member_access.member, "arg_at") == 0) {
				ASTNode *mid = std_call->data.member_access.object;
				if (mid && mid->type == NODE_MEMBER_ACCESS && strcmp(mid->data.member_access.member, "process") == 0 &&
					mid->data.member_access.object->type == NODE_VAR_REF &&
					strcmp(mid->data.member_access.object->data.var_ref.name, "std") == 0) {
					Type *byte = arena_alloc(p->arena, sizeof(Type)); byte->kind = TYPE_U8;
					Type *view = arena_alloc(p->arena, sizeof(Type)); view->kind = TYPE_SLICE; view->inner = byte;
					call->data_type = view;
				}
			}
			if (std_call && std_call->type == NODE_MEMBER_ACCESS && !call->data_type) {
				call->data_type = parser_deduce_node_type(p, call);
			}
			// -----------------------------------------

			expr = call;
		} else {
			break;
		}
	}
	return expr;
}
