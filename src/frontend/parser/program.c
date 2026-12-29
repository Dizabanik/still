#include "internal.h"

static int is_builtin_import_root(const char *name) {
    return name && (!strcmp(name, "std") || !strcmp(name, "core") ||
                    !strcmp(name, "alloc") || !strcmp(name, "collections"));
}

static int is_fn_clause_kw_prog(const char *s) {
	if (!s) return 0;
	return !strcmp(s, "requires") || !strcmp(s, "ensures") ||
	       !strcmp(s, "ok") || !strcmp(s, "err");
}

ASTNode *parse_program(Parser *p) {
	p->declarations_only = 1;
	ASTNode *prog = arena_alloc(p->arena, sizeof(ASTNode));
	prog->type = NODE_PROGRAM;
	ASTNode **tail = &prog->next;
	p->program = prog;
	p->prog_tail = &tail;

	while (!p->had_error && p->cur.type != TOK_EOF) {
		if (p->cur.type == TOK_ERROR) {
			parser_synchronize(p);
			continue;
		}
		if (p->cur.type == TOK_ATTRIBUTE && !strcmp(p->cur.text, "proof_only")) {
			parser_advance(p);
			if (p->cur.type == TOK_SEMICOLON) parser_advance(p);
			prog->is_proof_only = 1;
			continue;
		}

		int is_pub = 0;
		if (p->cur.type == TOK_PUB) {
			is_pub = 1;
			parser_advance(p);
		}

		if (p->cur.type == TOK_DEFAULT) {
			ASTNode *def = parser_torch_default(p);
			if (def) {
				def->module_name = p->cur_module;
				*tail = def;
				tail = &def->next;
			}
			continue;
		}
		if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "model") &&
		    lexer_peek(p->lexer).type == TOK_IDENTIFIER) {
			parser_model_decl(p, &tail, is_pub);
			continue;
		}
		if (p->cur.type == TOK_FN || p->cur.type == TOK_PURE ||
            (p->cur.type==TOK_IDENTIFIER &&
             (!strcmp(p->cur.text,"unsafe") || !strcmp(p->cur.text,"spec") || !strcmp(p->cur.text,"proof") || !strcmp(p->cur.text,"math")) &&
             lexer_peek(p->lexer).type==TOK_FN) ||
			p->cur.type == TOK_ATTRIBUTE) {
			// Attribute placement does not depend on declaration visibility.
			int attributed_struct = 0;
			int attributed_extern = 0;
			if (p->cur.type == TOK_ATTRIBUTE) {
				Lexer la = *p->lexer;
				Token nt = lexer_next(&la);
				/* Skip balanced (...) arguments and comma-separated attribute lists. */
				if (nt.type == TOK_LPAREN) {
					int depth = 1;
					nt = lexer_next(&la);
					while (depth > 0 && nt.type != TOK_EOF) {
						if (nt.type == TOK_LPAREN) ++depth;
						else if (nt.type == TOK_RPAREN) --depth;
						nt = lexer_next(&la);
					}
				}
				while (nt.type == TOK_ATTRIBUTE || nt.type == TOK_COMMA) {
					if (nt.type == TOK_COMMA) {
						nt = lexer_next(&la);
						if (nt.type != TOK_IDENTIFIER && !parser_is_ident_like(nt.type))
							break;
					}
					nt = lexer_next(&la);
					if (nt.type == TOK_LPAREN) {
						int depth = 1;
						nt = lexer_next(&la);
						while (depth > 0 && nt.type != TOK_EOF) {
							if (nt.type == TOK_LPAREN) ++depth;
							else if (nt.type == TOK_RPAREN) --depth;
							nt = lexer_next(&la);
						}
					}
				}
				if (nt.type == TOK_PUB) nt = lexer_next(&la);
				if (nt.type == TOK_EXTERN) {
					attributed_extern = 1;
				} else {
					if (nt.type == TOK_IDENTIFIER &&
					    (!strcmp(nt.text, "view") || !strcmp(nt.text, "unique") || !strcmp(nt.text, "resource")))
						nt = lexer_next(&la);
					attributed_struct = nt.type == TOK_STRUCT;
				}
			}
			if (attributed_extern)
				goto parse_extern_decl;
			else if (!attributed_struct)
				parser_function(p, &tail, NULL, is_pub);
			else
				goto parse_soa_struct;
		} else if (p->cur.type == TOK_EXTERN) {
		parse_extern_decl:;
			int ext_no_abort = 0, ext_total = 0, ext_noalloc = 0, ext_fallible_alloc = 0;
			int ext_has_effects = 0;
			unsigned ext_effect_mask = 0;
			unsigned long long ext_max_depth = 0;
			char *ext_req = NULL, *ext_ens = NULL, *ext_ens_ok = NULL, *ext_ens_err = NULL;
			int ext_in_attr_list = 0;
			while (!p->had_error && parser_next_attr(p, &ext_in_attr_list)) {
				if (!strcmp(p->cur.text, "no_abort")) { ext_no_abort = 1; parser_advance(p); }
				else if (!strcmp(p->cur.text, "total")) { ext_total = 1; parser_advance(p); }
				else if (!strcmp(p->cur.text, "noalloc")) { ext_noalloc = 1; parser_advance(p); }
				else if (!strcmp(p->cur.text, "fallible_alloc")) { ext_fallible_alloc = 1; parser_advance(p); }
				else if (!strcmp(p->cur.text, "effects")) {
					parser_advance(p);
					char *raw = parser_capture_attr_expr(p);
					const char *bad = NULL; size_t bad_len = 0;
					unsigned m = parser_parse_effects_mask_ex(raw, &bad, &bad_len);
					if (bad) {
						parser_report_error_code(p, STILL_E_TYPE,
							"unknown effect '%.*s' in `@effects(...)`", (int)bad_len, bad);
						break;
					}
					ext_has_effects = 1;
					ext_effect_mask = m;
				} else if (!strcmp(p->cur.text, "requires")) {
					parser_advance(p); ext_req = parser_capture_attr_expr(p);
				} else if (!strcmp(p->cur.text, "ensures")) {
					parser_advance(p); ext_ens = parser_capture_attr_expr(p);
				} else if (!strcmp(p->cur.text, "ensures_ok")) {
					parser_advance(p); ext_ens_ok = parser_capture_attr_expr(p);
				} else if (!strcmp(p->cur.text, "ensures_err")) {
					parser_advance(p); ext_ens_err = parser_capture_attr_expr(p);
				} else if (!strcmp(p->cur.text, "max_depth")) {
					parser_advance(p);
					char *raw = parser_capture_attr_expr(p);
					if (!raw || sscanf(raw, "%llu", &ext_max_depth) != 1 || ext_max_depth == 0) {
						parser_report_error_code(p, STILL_E_TYPE, "@max_depth requires a positive integer");
						break;
					}
				} else {
					parser_report_error(p, "unsupported attribute on extern declaration");
					break;
				}
			}
			if (p->cur.type == TOK_PUB) { is_pub = 1; parser_advance(p); }
			Token declaration = p->cur;
			// extern "c" fn ret name(args...);  -- a C symbol declaration.
			// The linker resolves the symbol. By-value records get an ABI
			// adapter for the exact prototype declared here.
			parser_advance(p);
			if (p->cur.type == TOK_STRING_LIT) {
				if (strcmp(p->cur.text,"c")) {
					parser_report_error(p,"extern supports only the \"c\" ABI");
					break;
				}
				parser_advance(p);
			}
			int c_abi = p->cur.type == TOK_ATTRIBUTE && !strcmp(p->cur.text,"c_abi");
			if (c_abi) {
				parser_advance(p);
			} else if (p->cur.type == TOK_AT) {
				/* After the "c" string the lexer treats @ as a matrix operator. */
				Token attr = lexer_peek(p->lexer);
				if (attr.type == TOK_IDENTIFIER && !strcmp(attr.text, "c_abi")) {
					c_abi = 1;
					parser_advance(p);
					parser_advance(p);
				}
			}
			parser_consume(p, TOK_FN, "Expected 'fn' after extern");

			Type *ret_type = NULL;
			if (parser_is_type_token(p->cur.type)) {
				Token next = lexer_peek(p->lexer);
				if (next.type == TOK_IDENTIFIER || next.type == TOK_STAR || next.type == TOK_LANGLE ||
					next.type == TOK_AMP || next.type == TOK_COLON || next.type == TOK_DOT || p->cur.type == TOK_LBRACKET)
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
					lexer_peek(p->lexer).type == TOK_COLON && !parser_peek_projection(p)) {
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
				} else if (parser_is_type_token(p->cur.type) && p->cur.type != TOK_SEMICOLON &&
				           !(p->cur.type == TOK_IDENTIFIER &&
				             (!strcmp(p->cur.text, "requires") || !strcmp(p->cur.text, "ensures") ||
				              !strcmp(p->cur.text, "ok") || !strcmp(p->cur.text, "err")))) {
					ret_type = parser_type(p);
				}
			}
			while (!p->had_error && p->cur.type == TOK_IDENTIFIER &&
			       (!strcmp(p->cur.text, "requires") || !strcmp(p->cur.text, "ensures") ||
			        !strcmp(p->cur.text, "ok") || !strcmp(p->cur.text, "err"))) {
				const char *kw = p->cur.text;
				parser_advance(p);
				if (!strcmp(kw, "requires")) {
					char *raw = parser_capture_bare_clause(p, 1, is_fn_clause_kw_prog);
					ext_req = (char *)parser_conjoin_expr(p->arena, ext_req, raw);
				} else if (!strcmp(kw, "ensures")) {
					char *raw = parser_capture_bare_clause(p, 1, is_fn_clause_kw_prog);
					ext_ens = (char *)parser_conjoin_expr(p->arena, ext_ens, raw);
				} else if (p->cur.type == TOK_FAT_ARROW) {
					int is_ok = !strcmp(kw, "ok");
					parser_advance(p);
					char *raw = parser_capture_bare_clause(p, 1, is_fn_clause_kw_prog);
					if (is_ok) ext_ens_ok = (char *)parser_conjoin_expr(p->arena, ext_ens_ok, raw);
					else ext_ens_err = (char *)parser_conjoin_expr(p->arena, ext_ens_err, raw);
				}
			}
			parser_consume(p, TOK_SEMICOLON,
					"Expected ';' after extern declaration (no body)");

			ASTNode *node = arena_alloc(p->arena, sizeof(ASTNode));
			node->type = NODE_EXTERN_FN;
			node->is_pub = is_pub;
			node->line = declaration.line;
			node->column = (int)declaration.posA;
			node->module_name = p->cur_module;
			node->data.extern_fn.name = fn_name;
			node->data.extern_fn.ret_type = ret_type;
			node->data.extern_fn.args = args_head;
			node->data.extern_fn.is_variadic = is_variadic;
			node->data.extern_fn.is_c_abi = c_abi;
			node->data.extern_fn.is_no_abort = ext_no_abort;
			node->data.extern_fn.is_total = ext_total;
			node->data.extern_fn.is_noalloc = ext_noalloc;
			node->data.extern_fn.is_fallible_alloc = ext_fallible_alloc;
			node->data.extern_fn.has_explicit_effects = ext_has_effects;
			node->data.extern_fn.effect_mask = ext_effect_mask;
			node->data.extern_fn.max_depth = ext_max_depth;
			node->data.extern_fn.requires_expr = ext_req;
			node->data.extern_fn.ensures_expr = ext_ens;
			node->data.extern_fn.ensures_ok_expr = ext_ens_ok;
			node->data.extern_fn.ensures_err_expr = ext_ens_err;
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
		} else if (p->cur.type == TOK_STRUCT ||
		           (p->cur.type == TOK_IDENTIFIER &&
		            (!strcmp(p->cur.text, "view") || !strcmp(p->cur.text, "unique") || !strcmp(p->cur.text, "resource")) &&
		            lexer_peek(p->lexer).type == TOK_STRUCT)) {
parse_soa_struct:;
			int soa_attr = 0, c_attr = 0, packed_attr = 0, union_attr = 0, align_bytes = 0;
            const char *align_parameter = NULL;
			int is_view_struct = 0, is_unique_struct = 0;
			const char *struct_inv_expr = NULL;
			int st_in_attr_list = 0;
			while (!p->had_error && parser_next_attr(p, &st_in_attr_list)) {
				if (strcmp(p->cur.text, "soa") == 0)
					soa_attr = 1;
                else if (!strcmp(p->cur.text,"c_layout")) c_attr = 1;
                else if (!strcmp(p->cur.text,"packed")) packed_attr = 1;
                else if (!strcmp(p->cur.text,"c_union")) union_attr = 1;
                else if (!strcmp(p->cur.text,"inv")) {
                    parser_advance(p);
                    if (p->cur.type != TOK_LPAREN) {
                        parser_report_error(p, "Expected '(' after @inv");
                        return prog;
                    }
                    size_t s = p->lexer->pos, e = s;
                    int d = 1;
                    while (d > 0 && p->lexer->pos < p->lexer->len) {
                        char ch = p->lexer->src[p->lexer->pos++];
                        if (ch == '\n') { p->lexer->line++; p->lexer->posL = p->lexer->pos; }
                        else if (ch == '(') d++;
                        else if (ch == ')') { d--; if (!d) { e = p->lexer->pos - 1; break; } }
                    }
                    p->lexer->posA = p->lexer->pos;
                    while (s < e && (p->lexer->src[s] == ' ' || p->lexer->src[s] == '\t')) s++;
                    while (e > s && (p->lexer->src[e - 1] == ' ' || p->lexer->src[e - 1] == '\t')) e--;
                    char *inv = arena_alloc(p->arena, e - s + 1);
                    if (e > s) memcpy(inv, p->lexer->src + s, e - s);
                    inv[e - s] = '\0';
                    struct_inv_expr = inv;
                    p->lexer->attr_paren_depth = 0;
                    p->lexer->in_attr_header = 0;
                    p->lexer->attr_after_item = 1;
                    p->lexer->expect_attr_name = 0;
                    p->lexer->prev_ends_expr = 0;
                    parser_advance(p);
                    continue;
                }
                else if (!strcmp(p->cur.text,"align")) {
                    parser_advance(p);
                    parser_consume(p, TOK_LPAREN, "Expected '(' after @align");
                    if (p->cur.type == TOK_IDENTIFIER) {
                        align_parameter = p->cur.text;
                    } else {
                        long long val = (p->cur.type == TOK_INT_LIT) ? strtoll(p->cur.text, NULL, 0) : -1;
                        if (val < 1 || val > 4096 || (val & (val - 1)) != 0) {
                            parser_report_error_code(p, STILL_E_TYPE, "@align requires a power-of-two byte alignment between 1 and 4096");
                            return prog;
                        }
                        align_bytes = (int)val;
                    }
                    parser_advance(p);
                    parser_consume(p, TOK_RPAREN, "Expected ')' after @align value");
                    continue;
                }
				else {
					parser_report_error(p, "Only @soa, @inv, and C layout attributes are supported on struct declarations");
					return prog;
				}
				parser_advance(p);
			}
			if (p->cur.type == TOK_PUB) { is_pub = 1; parser_advance(p); }
			if (p->cur.type == TOK_IDENTIFIER && lexer_peek(p->lexer).type == TOK_STRUCT) {
				if (!strcmp(p->cur.text, "view")) { is_view_struct = 1; parser_advance(p); }
				else if (!strcmp(p->cur.text, "unique") || !strcmp(p->cur.text, "resource")) {
					is_unique_struct = 1; parser_advance(p);
				}
			}
			parser_consume(p, TOK_STRUCT, "Expected 'struct'");
			ASTNode *st = arena_alloc(p->arena, sizeof(ASTNode));
			st->type = NODE_STRUCT_DECL;
			st->line = p->prev.line;
			st->declaration_offset = p->prev.pos + 1;
			st->data.struct_decl.name = p->cur.text;
			st->data.struct_decl.is_view = is_view_struct;
			st->data.struct_decl.is_unique = is_unique_struct;
			st->data.struct_decl.inv_expr = struct_inv_expr;
			parser_consume(p, TOK_IDENTIFIER, "Struct name");

			char *type_params[8];
            unsigned value_parameters = 0;
            int type_param_count = p->cur.type == TOK_LANGLE
                ? parser_generic_parameters(p, type_params, &value_parameters, "generic structs support up to 8 type parameters") : 0;
            char *type_param = type_param_count ? type_params[0] : NULL;
			st->data.struct_decl.type_param = type_param;
            st->data.struct_decl.value_parameters = value_parameters;
            st->data.struct_decl.align_parameter = align_parameter;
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
            st->data.struct_decl.is_c_layout = c_attr;
            if (p->cur.type == TOK_SEMICOLON) {
                if (!c_attr || packed_attr || union_attr || align_bytes || soa_attr || type_param_count) {
                    parser_report_error_code(p,STILL_E_TYPE,"an opaque struct requires @c_layout and a concrete name");
                    return prog;
                }
                parser_advance(p);
                st->data.struct_decl.is_opaque = 1;
                *tail = st;
                tail = &st->next;
                continue;
            }
            p->type_parameters = type_params;
            p->type_parameter_count = type_param_count;
            p->value_parameters = value_parameters;
            if (align_parameter && !parser_is_value_parameter(p, align_parameter))
                parser_report_error_code(p, STILL_E_TYPE, "@align parameter '%s' must be a u64 generic parameter", align_parameter);
            ValueConstraint *values = NULL;
            TypeRequirement *requirements = parser_type_requirements(p, type_params, type_param_count, &values);
            if (requirements) parser_report_error_code(p, STILL_E_TYPE, "struct constraints must constrain compile-time values");
            st->data.struct_decl.value_constraints = values;
            parser_validate_value_constraints(p, values, type_param_count);
			parser_consume(p, TOK_LBRACE, "{");

			ASTNode *fields_head = NULL;
			ASTNode **fields_tail = &fields_head;

			while (!p->had_error && p->cur.type != TOK_RBRACE && p->cur.type != TOK_EOF) {
				if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "invariant") &&
				    lexer_peek(p->lexer).type != TOK_SEMICOLON) {
					parser_advance(p);
					char *inv = parser_capture_bare_clause(p, 1, NULL);
					parser_consume(p, TOK_SEMICOLON, "Expected ';' after struct invariant");
					st->data.struct_decl.inv_expr =
						parser_conjoin_expr(p->arena, st->data.struct_decl.inv_expr, inv);
					continue;
				}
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
                    emb->line = p->prev.line;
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
                int field_line = p->cur.line;
				if (parser_is_ident_like(p->cur.type))
					parser_advance(p);
				else
					parser_consume(p, TOK_IDENTIFIER, "Field name");
				// Field default value (IDEAS 1.3): `f32 zoom = 1.0;`.
				// The expression must fold at compile time; struct
				// literals that omit the field use it as the seed.
				ASTNode *f_default = NULL;
                void *default_tokens = NULL;
				if (p->cur.type == TOK_ASSIGN) {
					parser_advance(p);
					if (type_param_count) default_tokens = parser_save_input(p);
					f_default = parser_expr(p);
				}
				// Read-only view law: forbid `mut` fields inside `view struct`!
				if (is_view_struct && f_type &&
				    (f_type->kind == TYPE_REF || f_type->kind == TYPE_SLICE) &&
				    f_type->origin_access == 2) {
					parser_report_error_code(p, STILL_E_TYPE,
						"view struct fields are strictly read-only; 'mut' fields are forbidden");
					return prog;
				}
				if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "slot") &&
				    lexer_peek(p->lexer).type == TOK_LPAREN) {
					parser_report_error_code(p, STILL_E_TYPE,
						"per-field slot(k) annotations were removed; views use simple merged read-only origins");
					return prog;
				}
				parser_consume(p, TOK_SEMICOLON, ";");

				ASTNode *field = arena_alloc(p->arena, sizeof(ASTNode));
				field->type = NODE_VAR_DECL;
                field->line = field_line;
				field->data.var_decl.name = f_name;
				field->data_type = f_type;
				field->data.var_decl.field_default = f_default;
                field->data.var_decl.default_tokens = default_tokens;
				field->is_pub = f_pub;
				field->module_name = p->cur_module;
				*fields_tail = field;
				fields_tail = &field->next;
			}
			parser_consume(p, TOK_RBRACE, "}");
			st->data.struct_decl.fields = fields_head;
            st->data.struct_decl.is_complete = 1;
            p->type_parameters = NULL;
            p->type_parameter_count = 0;
            p->value_parameters = 0;
			st->data.struct_decl.is_soa = soa_attr;
            st->data.struct_decl.is_packed = packed_attr;
            st->data.struct_decl.is_c_union = union_attr;
            st->data.struct_decl.align_bytes = align_bytes;
            if ((c_attr && (soa_attr || type_param_count)) || ((packed_attr || union_attr) && !c_attr))
                parser_report_error_code(p, STILL_E_TYPE,
                    "@c_layout requires a concrete non-SoA struct, and @packed/@c_union require @c_layout");
			if (soa_attr && PARSER_GROW(p, soa_structs, p->soa_count + 1))
				p->soa_structs[p->soa_count++] = st->data.struct_decl.name;

            if (type_param_count>0) continue;

			*tail = st;
			tail = &st->next;
		} else if (p->cur.type == TOK_ENUM) {
			ASTNode **enum_slot = tail;
			parser_enum(p, &tail);
			for (ASTNode *e = *enum_slot; e; e = e->next) e->is_pub = is_pub;
		} else if (parser_keyword(p, "from")) {
			parser_advance(p);
			parser_module_import(p, 1);
		} else if (p->cur.type == TOK_IMPORT) {
			parser_advance(p);
			if (p->cur.type == TOK_STRING_LIT) {
				// `import "lib/file.wky";` -- a real multi-file import.
				// The driver expands these before compilation (see
				// expand_imports); the parser just validates the shape.
				const char *owner = p->cur_module;
				char *path = p->cur.text;
				parser_bind_file_import(p, owner, path);
				parser_consume(p, TOK_STRING_LIT, "Expected quoted path");
				parser_consume(p, TOK_SEMICOLON, ";");
				ASTNode *imp = arena_alloc(p->arena, sizeof(ASTNode));
				imp->type = NODE_IMPORT;
				imp->data.import.lib_name = path;
				*tail = imp;
				tail = &imp->next;
			} else if (p->cur.type == TOK_IDENTIFIER && is_builtin_import_root(p->cur.text)) {
				parser_module_import(p, 0);
			} else {
				ASTNode *imp = parser_torch_import(p);
				if (imp) {
					imp->module_name = p->cur_module;
					*tail = imp;
					tail = &imp->next;
				}
			}
		} else if (p->cur.type == TOK_ALIAS ||
		           (parser_keyword(p, "type") && lexer_peek(p->lexer).type == TOK_IDENTIFIER)) {
			ASTNode *s = parser_statement(p);
			if (s) {
				s->is_pub = is_pub;
				s->module_name = p->cur_module;
			}
			*tail = s;
			while (*tail)
				tail = &(*tail)->next;
		} else if (parser_keyword(p, "interface")) {
			parser_interface(p, is_pub);
		} else if (p->cur.type == TOK_IMPL) {
			Token impl_token = p->cur;
			parser_advance(p);
			char *type_params[8];
            unsigned value_parameters = 0;
            int type_param_count = p->cur.type == TOK_LANGLE
                ? parser_generic_parameters(p, type_params, &value_parameters, "generic impls support up to 8 type parameters") : 0;
			char *sname = p->cur.text;
			parser_consume(p, TOK_IDENTIFIER, "Impl struct name");
			if (p->cur.type == TOK_LANGLE) {
				parser_advance(p);
				int count2 = 0;
				char *params2[8];
				while (!p->had_error && p->cur.type != TOK_RANGLE && p->cur.type != TOK_SHR &&
				       p->cur.type != TOK_REQ && p->cur.type != TOK_EOF) {
					if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "comptime")) {
						parser_advance(p);
						(void)parser_type(p);
					}
					char *tp = p->cur.text;
					parser_consume(p, TOK_IDENTIFIER, "Expected type parameter");
					if (count2 == 8) { parser_report_error_code(p,STILL_E_ARITY,"generic impls support up to 8 type parameters"); break; }
					params2[count2++] = tp;
					if (p->cur.type == TOK_COMMA)
						parser_advance(p);
					else
						break;
				}
				parser_consume_type_end(p);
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
			int specialization = parser_keyword(p, "specialize");
			if (specialization) parser_advance(p);
			const char *interface_name = NULL;
			if (p->cur.type == TOK_COLON) {
				parser_advance(p);
				interface_name = p->cur.text;
				parser_consume(p, TOK_IDENTIFIER, "Expected interface name after ':'");
			}
			p->type_parameters = type_params;
			p->type_parameter_count = type_param_count;
			p->value_parameters = value_parameters;
			TypeRequirement *requirements = parser_type_requirements(p, type_params, type_param_count, NULL);
            if (specialization && (!type_param_count || !requirements || interface_name))
                parser_report_error_code(p, STILL_E_TYPE,
                    "specialize requires a constrained generic inherent impl");
			char *type_param = (type_param_count > 0) ? type_params[0] : NULL;
			void *member_tokens = type_param_count ? parser_save_input(p) : NULL;
			ASTNode *st = arena_alloc(p->arena, sizeof(*st));
			memcpy(st->data.impl.type_params, type_params, type_param_count * sizeof(*type_params));
			p->type_parameters = st->data.impl.type_params;
			p->type_parameter_count = type_param_count;
			st->type = NODE_IMPL_BLOCK;
			st->line = impl_token.line;
			st->column = (int)impl_token.posA;
			st->span_length = (int)impl_token.len;
			st->data.impl.struct_name = sname;
			st->data.impl.type_param = type_param;
			st->data.impl.type_param_count = type_param_count;
			st->data.impl.member_tokens = member_tokens;
			st->data.impl.interface_name = interface_name;
            st->data.impl.is_specialization = specialization;
			st->data.impl.requirements = requirements;
			st->data.impl.value_parameters = value_parameters;
			st->is_pub = is_pub;
			st->module_name = p->cur_module;

			ASTNode **methods_tail = &st->data.impl.methods;
			p->active_impl = st;
			parser_read_impl_members(p, sname, &methods_tail);
			p->active_impl = NULL;
			p->type_parameters = NULL;
			p->type_parameter_count = 0;
			p->value_parameters = 0;

			parser_impl_contract(p, st);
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
				continue;
			}

			*tail = st;
			tail = &st->next;
		} else if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "test") &&
		           lexer_peek(p->lexer).type == TOK_STRING_LIT) {
			Token ttok = p->cur;
			parser_advance(p); // 'test'
			char *raw_name = p->cur.text ? p->cur.text : "unnamed";
			parser_consume(p, TOK_STRING_LIT, "Expected test name string after 'test'");
			size_t rlen = strlen(raw_name);
			size_t nbuf = rlen + 48;
			char *fname = arena_alloc(p->arena, nbuf);
			size_t pos = (size_t)snprintf(fname, nbuf, "wky_test_%d_", ttok.line);
			for (size_t i = 0; i < rlen && pos + 1 < nbuf; ++i) {
				unsigned char ch = (unsigned char)raw_name[i];
				fname[pos++] = ((ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') ||
				                (ch >= '0' && ch <= '9') || ch == '_') ? (char)ch : '_';
			}
			fname[pos] = '\0';
			ASTNode *body = parser_block(p);
			ASTNode *fn = arena_alloc(p->arena, sizeof(ASTNode));
			fn->type = NODE_FUNC_DECL;
			fn->line = ttok.line;
			fn->column = (int)ttok.posA;
			fn->module_name = p->cur_module;
			fn->data.func.name = fname;
			Type *vt = arena_alloc(p->arena, sizeof(Type));
			vt->kind = TYPE_VOID;
			fn->data.func.ret_type = vt;
			fn->data.func.body = body;
			fn->data.func.is_test = 1;
			fn->is_pub = 1;
			*tail = fn;
			tail = &fn->next;
		} else if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "trusted") &&
		           lexer_peek(p->lexer).type == TOK_IDENTIFIER) {
			parser_advance(p); // 'trusted'
			if (strcmp(p->cur.text, "module") != 0) {
				parser_report_error(p, "Expected 'module' after 'trusted'");
				continue;
			}
			parser_advance(p); // 'module'
			char *tmod = p->cur.text;
			parser_consume(p, TOK_IDENTIFIER, "Expected module name after 'trusted module'");
			parser_consume(p, TOK_LBRACE, "Expected '{' after trusted module name");
			const char *saved_mod = p->cur_module;
			p->cur_module = tmod;
			while (!p->had_error && p->cur.type != TOK_RBRACE && p->cur.type != TOK_EOF) {
				if (p->cur.type == TOK_PUB) parser_advance(p);
				if (p->cur.type != TOK_EXTERN && p->cur.type != TOK_ATTRIBUTE) {
					parser_report_error(p, "trusted module may contain only extern fn declarations");
					break;
				}
				int e_no_abort = 0, e_total = 0, e_noalloc = 0, e_fallible = 0;
				int tm_in_attr_list = 0;
				while (!p->had_error && parser_next_attr(p, &tm_in_attr_list)) {
					if (!strcmp(p->cur.text, "no_abort")) { e_no_abort = 1; parser_advance(p); }
					else if (!strcmp(p->cur.text, "total")) { e_total = 1; parser_advance(p); }
					else if (!strcmp(p->cur.text, "noalloc")) { e_noalloc = 1; parser_advance(p); }
					else if (!strcmp(p->cur.text, "fallible_alloc")) { e_fallible = 1; parser_advance(p); }
					else { parser_report_error(p, "unsupported attribute in trusted module"); break; }
				}
				Token dtok = p->cur;
				parser_consume(p, TOK_EXTERN, "Expected 'extern'");
				if (p->cur.type == TOK_STRING_LIT) {
					if (strcmp(p->cur.text, "c") != 0) {
						parser_report_error(p, "extern supports only the \"c\" ABI");
						break;
					}
					parser_advance(p);
				}
				parser_consume(p, TOK_FN, "Expected 'fn' after extern");
				Type *rt = NULL;
				if (parser_is_type_token(p->cur.type)) {
					Token nx = lexer_peek(p->lexer);
					if (nx.type == TOK_IDENTIFIER || nx.type == TOK_STAR || nx.type == TOK_LANGLE ||
					    p->cur.type == TOK_LBRACKET)
						rt = parser_type(p);
				}
				char *fn_nm = p->cur.text;
				parser_consume(p, TOK_IDENTIFIER, "Expected extern function name");
				parser_consume(p, TOK_LPAREN, "Expected '('");
				ASTNode *ah = NULL, **at = &ah;
				while (!p->had_error && p->cur.type != TOK_RPAREN && p->cur.type != TOK_EOF) {
					Type *aty = parser_type(p);
					char *anm = p->cur.text;
					parser_consume(p, TOK_IDENTIFIER, "Expected parameter name");
					ASTNode *an = arena_alloc(p->arena, sizeof(*an));
					an->type = NODE_VAR_DECL;
					an->data.var_decl.name = anm;
					an->data_type = aty;
					*at = an; at = &an->next;
					if (p->cur.type == TOK_COMMA) parser_advance(p);
					else break;
				}
				parser_consume(p, TOK_RPAREN, "Expected ')'");
				if (!rt && p->cur.type == TOK_ARROW) { parser_advance(p); rt = parser_type(p); }
				char *er = NULL, *ee = NULL, *eok = NULL, *eerr = NULL;
				while (!p->had_error && p->cur.type == TOK_IDENTIFIER &&
				       (!strcmp(p->cur.text, "requires") || !strcmp(p->cur.text, "ensures") ||
				        !strcmp(p->cur.text, "ok") || !strcmp(p->cur.text, "err"))) {
					const char *kw = p->cur.text;
					parser_advance(p);
					if (!strcmp(kw, "requires")) er = (char *)parser_conjoin_expr(p->arena, er, parser_capture_bare_clause(p, 1, is_fn_clause_kw_prog));
					else if (!strcmp(kw, "ensures")) ee = (char *)parser_conjoin_expr(p->arena, ee, parser_capture_bare_clause(p, 1, is_fn_clause_kw_prog));
					else if (p->cur.type == TOK_FAT_ARROW) {
						int is_ok = !strcmp(kw, "ok");
						parser_advance(p);
						char *raw = parser_capture_bare_clause(p, 1, is_fn_clause_kw_prog);
						if (is_ok) eok = (char *)parser_conjoin_expr(p->arena, eok, raw);
						else eerr = (char *)parser_conjoin_expr(p->arena, eerr, raw);
					}
				}
				parser_consume(p, TOK_SEMICOLON, "Expected ';' after trusted extern fn");
				ASTNode *en = arena_alloc(p->arena, sizeof(*en));
				en->type = NODE_EXTERN_FN;
				en->line = dtok.line;
				en->column = (int)dtok.posA;
				en->module_name = tmod;
				en->data.extern_fn.name = fn_nm;
				en->data.extern_fn.ret_type = rt;
				en->data.extern_fn.args = ah;
				en->data.extern_fn.is_trusted = 1;
				en->data.extern_fn.is_no_abort = e_no_abort;
				en->data.extern_fn.is_total = e_total;
				en->data.extern_fn.is_noalloc = e_noalloc;
				en->data.extern_fn.is_fallible_alloc = e_fallible;
				en->data.extern_fn.requires_expr = er;
				en->data.extern_fn.ensures_expr = ee;
				en->data.extern_fn.ensures_ok_expr = eok;
				en->data.extern_fn.ensures_err_expr = eerr;
				*tail = en; tail = &en->next;
				if (PARSER_GROW(p, fn_sigs, p->fn_sig_count + 1) && rt) {
					int np2 = 0;
					for (ASTNode *a2 = ah; a2; a2 = a2->next) np2++;
					p->fn_sigs[p->fn_sig_count] = (ParserSignature){ fn_nm, rt, ah, en, np2 };
					p->fn_sig_count++;
				}
			}
			parser_consume(p, TOK_RBRACE, "Expected '}' after trusted module");
			p->cur_module = saved_mod;
		} else {
			int is_global_decl = p->cur.type == TOK_CONST ||
				p->cur.type == TOK_ORBIT || p->cur.type == TOK_AUTO ||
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
	if (!p->had_error) parser_validate_generic_functions(p);
	if (!p->had_error) parser_materialize_program(p,prog);
	if (!p->had_error) parser_flush_pending_lambdas(p);
	if (!p->had_error) parser_validate_interfaces(p);
	prog->uses_torch = p->uses_torch;
	p->prog_tail = NULL;
	return prog;
}
