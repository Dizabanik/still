#include "internal.h"

ASTNode *parse_program(Parser *p) {
	p->declarations_only = 1;
	ASTNode *prog = arena_alloc(p->arena, sizeof(ASTNode));
	prog->type = NODE_PROGRAM;
	ASTNode **tail = &prog->next;
	p->prog_tail = &tail;

	while (!p->had_error && p->cur.type != TOK_EOF) {
		if (p->cur.type == TOK_ERROR) {
			parser_synchronize(p);
			continue;
		}

		int is_pub = 0;
		if (p->cur.type == TOK_PUB) {
			is_pub = 1;
			parser_advance(p);
		}

		if (p->cur.type == TOK_FN || p->cur.type == TOK_PURE ||
            (p->cur.type==TOK_IDENTIFIER && !strcmp(p->cur.text,"unsafe") && lexer_peek(p->lexer).type==TOK_FN) ||
			p->cur.type == TOK_ATTRIBUTE) {
			// Attribute placement does not depend on declaration visibility.
			int attributed_struct = 0;
			if (p->cur.type == TOK_ATTRIBUTE) {
				Lexer la = *p->lexer;
				Token nt = lexer_next(&la);
				while (nt.type == TOK_ATTRIBUTE) nt = lexer_next(&la);
				if (nt.type == TOK_PUB) nt = lexer_next(&la);
				attributed_struct = nt.type == TOK_STRUCT;
			}
			if (!attributed_struct)
				parser_function(p, &tail, NULL, is_pub);
			else
				goto parse_soa_struct;
		} else if (p->cur.type == TOK_EXTERN) {
			// extern "c" fn ret name(args...);  -- a C symbol declaration.
			// No body is parsed or emitted; the linker resolves it. Exact
			// prototypes matter (a wrong one is UB), so the declared types
			// flow straight into the LLVM function type.
			parser_advance(p);
			char *cc = NULL;
			if (p->cur.type == TOK_STRING_LIT) {
				cc = p->cur.text;
				parser_advance(p);
			}
			parser_consume(p, TOK_FN, "Expected 'fn' after extern");

			Type *ret_type = NULL;
			if (parser_is_type_token(p->cur.type)) {
				Token next = lexer_peek(p->lexer);
				if (next.type == TOK_IDENTIFIER)
					ret_type = parser_type(p);
			}
			char *fn_name = p->cur.text;
			parser_consume(p, TOK_IDENTIFIER, "Expected function name");
			parser_consume(p, TOK_LPAREN, "Expected '('");

			ASTNode *args_head = NULL;
			ASTNode **args_tail = &args_head;
			int is_variadic = 0;
			while (!p->had_error && p->cur.type != TOK_RPAREN && p->cur.type != TOK_EOF) {
				if (p->cur.type == TOK_DOT || p->cur.type == TOK_DOTDOT) {
					// `...` lexes as DOTDOT+DOT (since `..` became the
					// spread token) or, before that change, three DOTs.
					is_variadic = 1;
					while (p->cur.type == TOK_DOT ||
						   p->cur.type == TOK_DOTDOT)
						parser_advance(p);
					break;
				}
				Type *arg_type = NULL;
				char *arg_name = NULL;
				if (p->cur.type == TOK_IDENTIFIER &&
					lexer_peek(p->lexer).type == TOK_COLON) {
					parser_report_declaration_style_error(p);
					break;
				} else if (parser_is_type_token(p->cur.type) || p->cur.type == TOK_LPAREN) {
					// C-style: `f64 x` -- type first.
					arg_type = parser_type(p);
					arg_name = p->cur.text;
					parser_consume(p, TOK_IDENTIFIER, "Arg name");
				} else {
					parser_report_error(p, "Expected 'Type name' parameter");
					break;
				}

				ASTNode *arg = arena_alloc(p->arena, sizeof(ASTNode));
				arg->type = NODE_VAR_DECL;
				arg->data.var_decl.name = arg_name;
				arg->data_type = arg_type;
				*args_tail = arg;
				args_tail = &arg->next;
				if (p->cur.type == TOK_COMMA)
					parser_advance(p);
				else
					break;
			}
			parser_consume(p, TOK_RPAREN, "Expected ')'");
			if (!ret_type) {
				if (p->cur.type == TOK_ARROW) {
					parser_advance(p);
					ret_type = parser_type(p);
				} else if (parser_is_type_token(p->cur.type) && p->cur.type != TOK_SEMICOLON) {
					ret_type = parser_type(p);
				}
			}
			parser_consume(p, TOK_SEMICOLON,
					"Expected ';' after extern declaration (no body)");

			ASTNode *node = arena_alloc(p->arena, sizeof(ASTNode));
			node->type = NODE_EXTERN_FN;
			node->data.extern_fn.name = fn_name;
			node->data.extern_fn.ret_type = ret_type;
			node->data.extern_fn.args = args_head;
			node->data.extern_fn.is_variadic = is_variadic;
			(void)cc; // v1: only the C ABI exists; kept for future ABIs
			*tail = node;
			tail = &node->next;

			// Register the signature for let-inference too.
			if (PARSER_GROW(p, fn_sigs, p->fn_sig_count + 1) && ret_type) {
				int np2 = 0;
				for (ASTNode *a2 = args_head; a2; a2 = a2->next)
					np2++;
				p->fn_sigs[p->fn_sig_count].name = fn_name;
				p->fn_sigs[p->fn_sig_count].ret = ret_type;
				p->fn_sigs[p->fn_sig_count].parameters = args_head;
				p->fn_sigs[p->fn_sig_count].nparams = np2;
				p->fn_sig_count++;
			}
		} else if (p->cur.type == TOK_STRUCT) {
parse_soa_struct:;
			int soa_attr = 0;
			while (p->cur.type == TOK_ATTRIBUTE) {
				if (strcmp(p->cur.text, "soa") == 0)
					soa_attr = 1;
				else {
					parser_report_error(p, "Only @soa is supported on struct declarations");
					return prog;
				}
				parser_advance(p);
			}
			if (p->cur.type == TOK_PUB) { is_pub = 1; parser_advance(p); }
			parser_consume(p, TOK_STRUCT, "Expected 'struct'");
			ASTNode *st = arena_alloc(p->arena, sizeof(ASTNode));
			st->type = NODE_STRUCT_DECL;
			st->line = p->prev.line;
			st->declaration_offset = p->prev.pos + 1;
			st->data.struct_decl.name = p->cur.text;
			parser_consume(p, TOK_IDENTIFIER, "Struct name");

			char *type_param = NULL;
			char *type_params[8];
			int type_param_count = 0;
			if (p->cur.type == TOK_LPAREN) {
				parser_advance(p);
				while (!p->had_error && p->cur.type != TOK_RPAREN && p->cur.type != TOK_EOF) {
					char *tp = p->cur.text;
					parser_consume(p, TOK_IDENTIFIER, "Expected type parameter");
					if (type_param_count == 8) { parser_report_error_code(p,STILL_E_ARITY,"generic structs support up to 8 type parameters"); break; }
					type_params[type_param_count++] = tp;
					if (p->cur.type == TOK_COMMA)
						parser_advance(p);
					else
						break;
				}
				parser_consume(p, TOK_RPAREN, "Expected ')' after type parameter(s)");
				if (type_param_count > 0)
					type_param = type_params[0];
			}
			st->data.struct_decl.type_param = type_param;
			st->data.struct_decl.type_param_count = type_param_count;
			for (int tpi = 0; tpi < type_param_count; tpi++)
				st->data.struct_decl.type_params[tpi] = type_params[tpi];
			st->is_pub = is_pub;
			st->module_name = p->cur_module;

			if (type_param_count == 0 && PARSER_STRUCTS(p)) {
				p->struct_names[p->struct_name_count] =
					st->data.struct_decl.name;
				p->struct_nodes[p->struct_name_count] = st;
				p->struct_name_count++;
			}
			if (type_param_count > 0) {
				if (PARSER_GROW(p, generic_structs, p->generic_struct_count + 1)) {
					p->generic_structs[p->generic_struct_count].name =
						st->data.struct_decl.name;
					p->generic_structs[p->generic_struct_count].type_param =
						type_param;
					p->generic_structs[p->generic_struct_count].type_param_count =
						type_param_count;
					for (int tpi = 0; tpi < type_param_count; tpi++)
						p->generic_structs[p->generic_struct_count].type_params[tpi] =
							type_params[tpi];
					p->generic_structs[p->generic_struct_count].node = st;
					p->generic_struct_count++;
				}
			}
			parser_consume(p, TOK_LBRACE, "{");

			ASTNode *fields_head = NULL;
			ASTNode **fields_tail = &fields_head;

			while (!p->had_error && p->cur.type != TOK_RBRACE && p->cur.type != TOK_EOF) {
				int f_pub = 0;
				if (p->cur.type == TOK_PUB) {
					f_pub = 1;
					parser_advance(p);
				}
				Type *f_type = parser_type(p);
				// Embedded struct (IDEAS 3): `struct Employee { Person; u32
				// badge; }`. A type followed directly by ';' embeds it --
				// Go-style composition. The field is stored under the
				// struct's own name so field promotion can find it.
				if (f_type->kind == TYPE_STRUCT && f_type->name &&
					p->cur.type == TOK_SEMICOLON) {
					parser_consume(p, TOK_SEMICOLON, ";");
					ASTNode *emb = arena_alloc(p->arena, sizeof(ASTNode));
					emb->type = NODE_VAR_DECL;
                    emb->is_embedded = 1;
					emb->data.var_decl.name = f_type->name;
					emb->data_type = f_type;
					emb->is_pub = f_pub;
					emb->module_name = p->cur_module;
					*fields_tail = emb;
					fields_tail = &emb->next;
					continue;
				}
				char *f_name = p->cur.text;
				if (parser_is_ident_like(p->cur.type))
					parser_advance(p);
				else
					parser_consume(p, TOK_IDENTIFIER, "Field name");
				// Field default value (IDEAS 1.3): `f32 zoom = 1.0;`.
				// The expression must fold at compile time; struct
				// literals that omit the field use it as the seed.
				ASTNode *f_default = NULL;
				if (p->cur.type == TOK_ASSIGN) {
					parser_advance(p);
					f_default = parser_expr(p);
				}
				parser_consume(p, TOK_SEMICOLON, ";");

				ASTNode *field = arena_alloc(p->arena, sizeof(ASTNode));
				field->type = NODE_VAR_DECL;
				field->data.var_decl.name = f_name;
				field->data_type = f_type;
				field->data.var_decl.field_default = f_default;
				field->is_pub = f_pub;
				field->module_name = p->cur_module;
				*fields_tail = field;
				fields_tail = &field->next;
			}
			parser_consume(p, TOK_RBRACE, "}");
			st->data.struct_decl.fields = fields_head;
			st->data.struct_decl.is_soa = soa_attr;
			if (soa_attr && PARSER_GROW(p, soa_structs, p->soa_count + 1))
				p->soa_structs[p->soa_count++] = st->data.struct_decl.name;

            if (type_param_count>0) continue;

			*tail = st;
			tail = &st->next;
		} else if (p->cur.type == TOK_ENUM) {
			parser_enum(p, &tail);
		} else if (p->cur.type == TOK_IMPORT) {
			parser_advance(p);
			if (p->cur.type == TOK_STRING_LIT) {
				// `import "lib/file.wky";` -- a real multi-file import.
				// The driver expands these before compilation (see
				// expand_imports); the parser just validates the shape.
				char *path = p->cur.text;
				parser_consume(p, TOK_STRING_LIT, "Expected quoted path");
				parser_consume(p, TOK_SEMICOLON, ";");
				ASTNode *imp = arena_alloc(p->arena, sizeof(ASTNode));
				imp->type = NODE_IMPORT;
				imp->data.import.lib_name = path;
				*tail = imp;
				tail = &imp->next;
			} else {
				// `import stdc;` -- module-namespace marker only; stdc.*
				// calls resolve to C symbols in codegen.
				char *name = p->cur.text;
				parser_consume(p, TOK_IDENTIFIER, "Lib name or quoted path");
				parser_consume(p, TOK_SEMICOLON, ";");
				ASTNode *imp = arena_alloc(p->arena, sizeof(ASTNode));
				imp->type = NODE_IMPORT;
				imp->data.import.lib_name = name;
				*tail = imp;
				tail = &imp->next;
			}
		} else if (p->cur.type == TOK_ALIAS) {
			ASTNode *s = parser_statement(p);
			if (s) {
				s->is_pub = is_pub;
				s->module_name = p->cur_module;
			}
			*tail = s;
			while (*tail)
				tail = &(*tail)->next;
		} else if (p->cur.type == TOK_IMPL) {
			Token impl_token = p->cur;
			parser_advance(p);
			char *type_params[8];
			int type_param_count = 0;
			if (p->cur.type == TOK_LPAREN) {
				parser_advance(p);
				while (!p->had_error && p->cur.type != TOK_RPAREN && p->cur.type != TOK_EOF) {
					char *tp = p->cur.text;
					parser_consume(p, TOK_IDENTIFIER, "Expected type parameter");
					if (type_param_count == 8) { parser_report_error_code(p,STILL_E_ARITY,"generic impls support up to 8 type parameters"); break; }
					type_params[type_param_count++] = tp;
					if (p->cur.type == TOK_COMMA)
						parser_advance(p);
					else
						break;
				}
				parser_consume(p, TOK_RPAREN, "Expected ')' after type parameter(s)");
			}
			char *sname = p->cur.text;
			parser_consume(p, TOK_IDENTIFIER, "Impl struct name");
			if (p->cur.type == TOK_LPAREN) {
				parser_advance(p);
				int count2 = 0;
				char *params2[8];
				while (!p->had_error && p->cur.type != TOK_RPAREN && p->cur.type != TOK_EOF) {
					char *tp = p->cur.text;
					parser_consume(p, TOK_IDENTIFIER, "Expected type parameter");
					if (count2 == 8) { parser_report_error_code(p,STILL_E_ARITY,"generic impls support up to 8 type parameters"); break; }
					params2[count2++] = tp;
					if (p->cur.type == TOK_COMMA)
						parser_advance(p);
					else
						break;
				}
				parser_consume(p, TOK_RPAREN, "Expected ')' after type parameter(s)");
				if (type_param_count == 0) {
					type_param_count = count2;
					for (int i = 0; i < count2; i++)
						type_params[i] = params2[i];
				} else {
					int matches=type_param_count==count2;
					for (int i=0; i<count2 && matches; ++i) matches=!strcmp(type_params[i],params2[i]);
					if (!matches) parser_report_error_code(p,STILL_E_TYPE,"impl type arguments must match its declared parameters in order");
				}
			}
			char *type_param = (type_param_count > 0) ? type_params[0] : NULL;
			parser_consume(p, TOK_LBRACE, "{");

			ASTNode *methods_head = NULL;
			ASTNode **methods_tail = &methods_head;

			while (!p->had_error && p->cur.type != TOK_RBRACE && p->cur.type != TOK_EOF) {
				int item_pub = 0;
				if (p->cur.type == TOK_PUB) {
					item_pub = 1;
					parser_advance(p);
				}
				if (p->cur.type == TOK_CONST) {
					parser_const_decl(p, &methods_tail, sname, item_pub);
				} else {
					parser_function(p, &methods_tail, sname, item_pub);
				}
			}
			parser_consume(p, TOK_RBRACE, "}");

			ASTNode *st = arena_alloc(p->arena, sizeof(ASTNode));
			st->type = NODE_IMPL_BLOCK;
			st->line = impl_token.line;
			st->column = (int)impl_token.posA;
			st->span_length = (int)impl_token.len;
			st->data.impl.struct_name = sname;
			st->data.impl.type_param = type_param;
			st->data.impl.type_param_count = type_param_count;
			for (int i = 0; i < type_param_count; i++)
				st->data.impl.type_params[i] = type_params[i];
			st->data.impl.methods = methods_head;
			st->is_pub = is_pub;
			st->module_name = p->cur_module;

			if (type_param_count > 0) {
				if (PARSER_GROW(p, generic_impls, p->generic_impl_count + 1)) {
					p->generic_impls[p->generic_impl_count].struct_name = sname;
					p->generic_impls[p->generic_impl_count].type_param = type_param;
					p->generic_impls[p->generic_impl_count].type_param_count = type_param_count;
					for (int i = 0; i < type_param_count; i++)
						p->generic_impls[p->generic_impl_count].type_params[i] = type_params[i];
					p->generic_impls[p->generic_impl_count].node = st;
					p->generic_impl_count++;
				}
				for (int gi = 0; gi < p->generic_struct_count; gi++) {
					if (strcmp(p->generic_structs[gi].name, sname) == 0) {
						int g_num_params = p->generic_structs[gi].type_param_count > 0 ? p->generic_structs[gi].type_param_count : 1;
						if (g_num_params!=type_param_count) {
							parser_report_error_code(p,STILL_E_ARITY,"generic impl type parameters must match struct '%s'",sname);
							break;
						}
						for (int inst_i = 0; inst_i < p->generic_structs[gi].inst_count; inst_i++) {
							Type *conc_multi[8];
							for (int pi = 0; pi < g_num_params; pi++) {
								conc_multi[pi] = p->generic_structs[gi].instantiations_multi[inst_i][pi];
								if (!conc_multi[pi] && pi == 0)
									conc_multi[pi] = p->generic_structs[gi].instantiations[inst_i];
							}
							char *inst_sname=parser_instantiation_name(p,sname,conc_multi,g_num_params);

							ASTNode *inst_methods = NULL;
							ASTNode **m_tail = &inst_methods;
							for (ASTNode *m = methods_head; m; m = m->next) {
								ASTNode *cm = parser_clone_and_subst_node(p, m, type_param_count, type_params, conc_multi, sname, inst_sname);
								*m_tail = cm;
								m_tail = &cm->next;
								parser_register_impl_member(p,cm);
							}
							ASTNode *ib = arena_alloc(p->arena, sizeof(ASTNode));
							ib->type = NODE_IMPL_BLOCK;
							ib->data.impl.struct_name = arena_strdup(p->arena, inst_sname);
							ib->data.impl.methods = inst_methods;
							ib->is_pub = is_pub;
							ib->module_name = p->cur_module;
							if (p->prog_tail && *p->prog_tail) {
								**p->prog_tail = ib;
								*p->prog_tail = &ib->next;
							}
						}
						break;
					}
				}
				continue;
			}

			*tail = st;
			tail = &st->next;
		} else {
			int is_global_decl = p->cur.type == TOK_CONST ||
				p->cur.type == TOK_ORBIT || p->cur.type == TOK_LET ||
				parser_is_c_style_declaration(p);

			if (is_global_decl) {
				ASTNode *s = parser_statement(p);
				if (s) {
					s->is_pub = is_pub;
					s->module_name = p->cur_module;
				}
				*tail = s;
				while (*tail)
					tail = &(*tail)->next;
			} else {
				parser_report_error(p, "Unexpected top-level token: %s", p->cur.text);
				parser_advance(p);
			}
		}
	}
	p->declarations_only = 0;
	if (!p->had_error) parser_validate_declarations(p,prog);
	if (!p->had_error) parser_materialize_program(p,prog);
	p->prog_tail = NULL;
	return prog;
}
