#include "internal.h"

static ASTNode *parser_postfix_inner(Parser *p);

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
	while (1) {
		// TypeName { ... } in expression position: a struct literal. The
		// identifier must name a declared struct, so `if (x) { ... }`-style
		// blocks after bare identifiers never reach here.
		if (p->cur.type == TOK_LBRACE && expr->type == NODE_VAR_REF) {
			int names_struct = 0;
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
				lit->data_type = st_t;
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
			Token next_tok = lexer_peek(p->lexer);
			if (parser_is_enum_name(p, sname) && next_tok.type == TOK_IDENTIFIER) {
				EnumVariant *ev = parser_find_enum_variant_in_parser(p, sname, next_tok.text);
				if (ev) {
					parser_advance(p); // eat '.'
					parser_advance(p); // eat variant name
					char mangled[256];
					snprintf(mangled, sizeof(mangled), "%s_%s", sname, ev->name);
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
				char mangled[256];
				snprintf(mangled, sizeof(mangled), "%s__%s", sname, next_tok.text);
				ASTNode *cdecl = parser_find_decl(p, mangled);
				if (cdecl && cdecl->type == NODE_VAR_DECL && cdecl->data.var_decl.is_const) {
					parser_advance(p); // eat '.'
					parser_advance(p); // eat identifier
					if (cdecl->module_name && p->cur_module &&
						strcmp(cdecl->module_name, p->cur_module) != 0 && !cdecl->is_pub) {
						parser_report_error(p, "E0006: associated constant '%s' on struct '%s' is private to its module",
									 next_tok.text, sname);
					}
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
				if (obj_t && obj_t->kind == TYPE_STRUCT && obj_t->name) {
					for (int si = 0; si < p->struct_name_count; si++) {
						if (strcmp(p->struct_names[si], obj_t->name) == 0) {
							for (ASTNode *f = p->struct_nodes[si]->data.struct_decl.fields; f; f = f->next) {
								if (strcmp(f->data.var_decl.name, member->data.member_access.member) == 0) {
									member->data_type = f->data_type;
									if (p->cur.type != TOK_LPAREN && f->module_name && p->cur_module &&
										strcmp(f->module_name, p->cur_module) != 0 && !f->is_pub) {
										parser_report_error(p, "E0006: field '%s' on struct '%s' is private to its module",
													 f->data.var_decl.name, obj_t->name);
									}
									break;
								}
							}
							break;
						}
					}
				}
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
			if (deref->data_type && deref->data_type->kind == TYPE_STRUCT && deref->data_type->name) {
				for (int si = 0; si < p->struct_name_count; si++) {
					if (strcmp(p->struct_names[si], deref->data_type->name) == 0) {
						for (ASTNode *f = p->struct_nodes[si]->data.struct_decl.fields; f; f = f->next) {
							if (strcmp(f->data.var_decl.name, member->data.member_access.member) == 0) {
								member->data_type = f->data_type;
								if (p->cur.type != TOK_LPAREN && f->module_name && p->cur_module &&
									strcmp(f->module_name, p->cur_module) != 0 && !f->is_pub) {
									parser_report_error(p, "E0006: field '%s' on struct '%s' is private to its module",
												 f->data.var_decl.name, deref->data_type->name);
								}
								break;
							}
						}
						break;
					}
				}
			}
			expr = member;
		} else if (p->cur.type == TOK_LBRACKET) {
			parser_advance(p);
			ASTNode *idx = NULL;
			int is_slice = 0;
			int is_inclusive = 0;
			ASTNode *start_node = NULL;
			ASTNode *end_node = NULL;

			if (p->cur.type == TOK_DOTDOT || p->cur.type == TOK_DOTDOTEQ) {
				is_slice = 1;
				is_inclusive = (p->cur.type == TOK_DOTDOTEQ);
				parser_advance(p);
				if (p->cur.type != TOK_RBRACKET) {
					end_node = parser_expr(p);
				}
			} else {
				idx = parser_expr(p);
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
					start_node = idx->data.range.left;
					end_node = idx->data.range.right;
				}
			}
			parser_consume(p, TOK_RBRACKET, "Expected ']' after index");

			if (is_slice) {
				ASTNode *sindex = arena_alloc(p->arena, sizeof(ASTNode));
				sindex->type = NODE_SLICE_INDEX;
				sindex->line = p->cur.line;
				sindex->data.slice_index.object = expr;
				sindex->data.slice_index.start = start_node;
				sindex->data.slice_index.end = end_node;
				sindex->data.slice_index.is_inclusive = is_inclusive;

				Type *elem_t = NULL;
				if (expr->data_type && (expr->data_type->kind == TYPE_ARRAY ||
										expr->data_type->kind == TYPE_PTR ||
										expr->data_type->kind == TYPE_SLICE ||
										expr->data_type->kind == TYPE_AMP ||
                     expr->data_type->kind == TYPE_OWNER || expr->data_type->kind == TYPE_REF)) {
					elem_t = expr->data_type->inner;
				} else if (expr->type == NODE_VAR_REF) {
					ASTNode *decl = parser_find_decl(p, expr->data.var_ref.name);
					if (decl && decl->data_type &&
						(decl->data_type->kind == TYPE_ARRAY ||
						 decl->data_type->kind == TYPE_PTR ||
						 decl->data_type->kind == TYPE_SLICE ||
						 decl->data_type->kind == TYPE_AMP ||
                         decl->data_type->kind == TYPE_OWNER || decl->data_type->kind == TYPE_REF)) {
						elem_t = decl->data_type->inner;
					}
				}
				if (!elem_t) {
					elem_t = arena_alloc(p->arena, sizeof(Type));
					elem_t->kind = TYPE_I32;
				}
				Type *slice_t = arena_alloc(p->arena, sizeof(Type));
				slice_t->kind = TYPE_SLICE;
				slice_t->inner = elem_t;
				sindex->data_type = slice_t;
				expr = sindex;
				continue;
			}

			ASTNode *index = arena_alloc(p->arena, sizeof(ASTNode));
			index->type = NODE_INDEX;
			index->line = p->cur.line;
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
			if (expr->data_type &&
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
				Type *ibase = expr->data_type;
				if (!ibase && expr->type == NODE_VAR_REF) {
					ASTNode *idecl =
						parser_find_decl(p, expr->data.var_ref.name);
					ibase = idecl ? idecl->data_type : NULL;
				}
				if (ibase && ibase->kind == TYPE_STRUCT && ibase->name &&
					strlen(ibase->name) > 1) {
					char imethod[512];
					snprintf(imethod, sizeof(imethod), "%s__self_index",
							 ibase->name);
					for (int ik = p->fn_sig_count - 1; ik >= 0; ik--) {
						if (strcmp(p->fn_sigs[ik].name, imethod) == 0) {
							index->data_type = p->fn_sigs[ik].ret;
							break;
						}
					}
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
						char amangled[256];
						snprintf(amangled, sizeof(amangled), "%s__%s",
								 tname, method_name);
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
					if (recv_t && recv_t->kind == TYPE_PTR && recv_t->inner)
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
					if (recv_t && recv_t->kind == TYPE_PTR && recv_t->inner)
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
					if (recv_t && recv_t->kind == TYPE_PTR && recv_t->inner)
						recv_t = recv_t->inner;
				}
				if (recv_t && recv_t->kind == TYPE_STRUCT && recv_t->name) {
					struct_name = recv_t->name;
					is_method_call = 1;
				}
			}
			// ---------------------------------------------

			ASTNode *call = arena_alloc(p->arena, sizeof(ASTNode));
			call->type = NODE_CALL;
			call->line = p->prev.line;

			// Parse arguments: positional `expr` or named `name: expr`.
			// Named args carry their label on the node (var_decl.name);
			// codegen matches them to parameters by name and reorders.
			ASTNode *head = NULL;
			ASTNode **tail = &head;
			while (!p->had_error && p->cur.type != TOK_RPAREN && p->cur.type != TOK_EOF) {
				ASTNode *arg = NULL;
				if (p->cur.type == TOK_IDENTIFIER &&
					lexer_peek(p->lexer).type == TOK_COLON) {
					char *label = p->cur.text;
					parser_advance(p); // name
					parser_advance(p); // ':'
					arg = parser_expr(p);
					if (arg) {
						arg->has_arg_label = 1;
						arg->arg_label = arena_strdup(p->arena, label);
					}
				} else {
					arg = parser_expr(p);
				}
				*tail = arg;
				if (arg) {
					tail = &(*tail)->next;
					if (p->cur.type == TOK_COMMA)
						parser_advance(p);
				} else
					break;
			}
			parser_consume(p, TOK_RPAREN, "Expected ')' after arguments");

			// --- NEW: Rewrite AST for Method Calls ---
			if (is_method_call && struct_name) {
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

				ASTNode *mdecl = parser_find_decl(p, mangled);
				if (mdecl && mdecl->type == NODE_FUNC_DECL) {
					if (mdecl->module_name && p->cur_module &&
						strcmp(mdecl->module_name, p->cur_module) != 0 && !mdecl->is_pub) {
						parser_report_error(p, "E0006: method '%s' on struct '%s' is private to its module",
									 method_name, struct_name);
					}
				}

				// 3. Receiver binding. Whisky methods declare the receiver
				// explicitly (`fn u32 add(User a, User b)` called as
				// `k.add(a, b)` binds k->a). Inject the receiver as the
				// first argument ONLY when the declared parameter count is
				// exactly one more than the explicit argument count --
				// otherwise the explicit arguments already carry it (or
				// ignore it), and injecting would shift every parameter.
				int expl_args = 0;
				for (ASTNode *a3 = head; a3; a3 = a3->next)
					expl_args++;
				int inject_self = 0;
				if (!is_assoc_call) {
					for (int si2 = p->fn_sig_count - 1; si2 >= 0; si2--) {
						if (strcmp(p->fn_sigs[si2].name, mangled) == 0) {
							inject_self =
								p->fn_sigs[si2].nparams == expl_args + 1;
							break;
						}
					}
				}
				// Embedding promotion (IDEAS 3): `e.describe()` where
				// describe lives on an EMBEDDED Person retargets to
				// Person__describe with the receiver rewritten to
				// e.Person. Parse-time rewrite -- codegen sees an ordinary
				// method call, so the emitted code costs exactly what a
				// hand-written e.Person.describe() would.
				if (!inject_self && !is_assoc_call) {
					int outer_known = 0;
					for (int k = p->fn_sig_count - 1; k >= 0; k--) {
						if (strcmp(p->fn_sigs[k].name, mangled) == 0) {
							outer_known = 1;
							break;
						}
					}
					if (!outer_known && struct_name) {
						char decl_struct[128], path[256];
						if (parser_promoted_method_lookup(
								p, struct_name, method_name, 0,
								decl_struct, sizeof(decl_struct),
								path, sizeof(path))) {
							size_t qlen = strlen(decl_struct) +
										  strlen(method_name) + 4;
							char *qmangled =
								arena_alloc(p->arena, qlen);
							snprintf(qmangled, qlen, "%s__%s",
									 decl_struct, method_name);
							new_callee->data.var_ref.name = qmangled;
							// Receiver: obj.<path> -- one MEMBER_ACCESS per
							// hop, innermost last.
							ASTNode *recv = self_obj;
							char hop[128];
							int off = 0;
							while (sscanf(path + off, "%127[^.]", hop) == 1) {
								ASTNode *ma = arena_alloc(
									p->arena, sizeof(ASTNode));
								ma->type = NODE_MEMBER_ACCESS;
								ma->data.member_access.object = recv;
								ma->data.member_access.member =
									arena_strdup(p->arena, hop);
								off += strlen(hop);
								if (path[off] == '.')
									off++;
								recv = ma;
							}
							self_obj = recv;
							// Receiver binds to the promoted method's
							// declared parameter.
							inject_self = 1;
						}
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
					if (expr->type == NODE_VAR_REF) {
						const char *fn_name = expr->data.var_ref.name;
						ASTNode *decl = parser_find_decl(p, fn_name);
						if (decl && decl->type == NODE_FUNC_DECL) {
							if (decl->module_name && p->cur_module &&
								strcmp(decl->module_name, p->cur_module) != 0 && !decl->is_pub) {
								parser_report_error(p, "E0006: function '%s' is private to its module", fn_name);
							}
						}
					}
				}
			}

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
					for (int si = p->fn_sig_count - 1; si >= 0; si--) {
						if (strcmp(p->fn_sigs[si].name, nm) == 0) {
							call->data_type=parser_call_return_type(p,si,call->data.call.args);
							break;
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
					const char *names[]={"i8","u8","i16","u16","i32","u32","i64","u64",NULL};
					TypeKind kinds[]={TYPE_I8,TYPE_U8,TYPE_I16,TYPE_U16,TYPE_I32,TYPE_U32,TYPE_I64,TYPE_U64};
					for (unsigned i=0;names[i];++i) if (!strcmp(name+6,names[i])) {
						Type *t=arena_alloc(p->arena,sizeof(*t)); t->kind=kinds[i]; call->data_type=t; break;
					}
				}
				if (!strcmp(name, "ref_of") || !strcmp(name, "ref_slice") ||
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
				} else if (!strcmp(name, "mem_len") || !strcmp(name, "mem_metric") || !strcmp(name,"mem_capacity") ||
					!strcmp(name,"try_resize") || !strcmp(name,"resize") ||
					!strcmp(name, "allocated") || !strcmp(name, "arena")) {
					Type *mt = arena_alloc(p->arena, sizeof(Type));
					mt->kind = !strcmp(name, "arena") ? TYPE_ARENA :
						(!strcmp(name, "allocated") || !strcmp(name,"try_resize")) ? TYPE_BOOL :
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
			// -----------------------------------------

			expr = call;
		} else {
			break;
		}
	}
	return expr;
}
