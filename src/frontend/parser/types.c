#include "internal.h"

static int parser_type_is_signed_k(Type *t);

int parser_parse_simd_type_name(const char *name, TypeKind *elem_out, long *lanes_out,
                                int *is_native_out, int *is_mask_out) {
	if (!name || !name[0]) return 0;
	if (!strncmp(name, "mask", 4) && name[4] != '\0') {
		if (!strcmp(name + 4, "N")) {
			if (elem_out) *elem_out = TYPE_BOOL;
			if (lanes_out) *lanes_out = 0;
			if (is_native_out) *is_native_out = 1;
			if (is_mask_out) *is_mask_out = 1;
			return 1;
		}
		char *end = NULL;
		long l = strtol(name + 4, &end, 10);
		if (end && *end == '\0' && (l == 2 || l == 4 || l == 8 || l == 16 || l == 32 || l == 64)) {
			if (elem_out) *elem_out = TYPE_BOOL;
			if (lanes_out) *lanes_out = l;
			if (is_native_out) *is_native_out = 0;
			if (is_mask_out) *is_mask_out = 1;
			return 1;
		}
		return 0;
	}
	TypeKind ek = TYPE_VOID;
	const char *rest = NULL;
	if (!strncmp(name, "i8x", 3))       { ek = TYPE_I8;  rest = name + 3; }
	else if (!strncmp(name, "u8x", 3))  { ek = TYPE_U8;  rest = name + 3; }
	else if (!strncmp(name, "i16x", 4)) { ek = TYPE_I16; rest = name + 4; }
	else if (!strncmp(name, "u16x", 4)) { ek = TYPE_U16; rest = name + 4; }
	else if (!strncmp(name, "i32x", 4)) { ek = TYPE_I32; rest = name + 4; }
	else if (!strncmp(name, "u32x", 4)) { ek = TYPE_U32; rest = name + 4; }
	else if (!strncmp(name, "i64x", 4)) { ek = TYPE_I64; rest = name + 4; }
	else if (!strncmp(name, "u64x", 4)) { ek = TYPE_U64; rest = name + 4; }
	else if (!strncmp(name, "i128x", 5)) { ek = TYPE_I128; rest = name + 5; }
	else if (!strncmp(name, "u128x", 5)) { ek = TYPE_U128; rest = name + 5; }
	else if (!strncmp(name, "f32x", 4)) { ek = TYPE_F32; rest = name + 4; }
	else if (!strncmp(name, "f64x", 4)) { ek = TYPE_F64; rest = name + 4; }
	else return 0;
	if (!strcmp(rest, "N")) {
		if (elem_out) *elem_out = ek;
		if (lanes_out) *lanes_out = 0;
		if (is_native_out) *is_native_out = 1;
		if (is_mask_out) *is_mask_out = 0;
		return 1;
	}
	char *end = NULL;
	long l = strtol(rest, &end, 10);
	if (end && *end == '\0' && (l == 2 || l == 4 || l == 8 || l == 16 || l == 32 || l == 64)) {
		if (elem_out) *elem_out = ek;
		if (lanes_out) *lanes_out = l;
		if (is_native_out) *is_native_out = 0;
		if (is_mask_out) *is_mask_out = 0;
		return 1;
	}
	return 0;
}

Type *parser_simd_make_type(Parser *p, TypeKind elem, long lanes, int is_native, int is_mask) {
	Type *t = arena_alloc(p->arena, sizeof(Type));
	if (is_mask) {
		t->kind = TYPE_SIMD_MASK;
		t->array_len = lanes;
		t->is_native_simd = is_native;
		return t;
	}
	Type *et = arena_alloc(p->arena, sizeof(Type));
	et->kind = elem;
	et->is_signed = (elem == TYPE_I8 || elem == TYPE_I16 || elem == TYPE_I32 ||
	                 elem == TYPE_I64 || elem == TYPE_I128 || elem == TYPE_F32 || elem == TYPE_F64);
	t->kind = TYPE_SIMD;
	t->inner = et;
	t->array_len = lanes;
	t->is_native_simd = is_native;
	t->is_signed = et->is_signed;
	return t;
}



void parser_consume_type_end(Parser *p) {
	// A closing generic delimiter may share a lexer token with the next
	// delimiter or assignment: owner<ref<T>> and owner<T>=own(...).
	if (p->cur.type == TOK_SHR || p->cur.type == TOK_REQ) {
		p->cur.type = p->cur.type == TOK_SHR ? TOK_RANGLE : TOK_ASSIGN;
		p->cur.text = p->cur.type == TOK_RANGLE ? ">" : "=";
		p->cur.posA++;
		return;
	}
	parser_consume(p, TOK_RANGLE, "Expected '>' after generic element type");
}

static Type *parser_type_inner(Parser *p);

Type *parser_type(Parser *p) {
	if (p->recursion_depth >= 128) {
		parser_report_error_code(p, STILL_E_ARITY, "type nesting depth limit (128) exceeded");
		return arena_alloc(p->arena, sizeof(Type));
	}
	p->recursion_depth++;
	Type *t = parser_type_inner(p);
	p->recursion_depth--;
	return t;
}

static Type *parser_type_inner(Parser *p) {
    const char *import_module = parser_import_reference(p, &p->cur, p->lexer, 1);
	Type *t = arena_alloc(p->arena, sizeof(Type));
	/* Silent-read default: reject explicit `read` type qualifier; keep `mut`
	 * strictly for non-view mutable borrows (`mut []T`, `mut ref<T>`). */
	int view_access = 0;
	if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "read")) {
		Token nx = lexer_peek(p->lexer);
		if (nx.type == TOK_LBRACKET || nx.type == TOK_STR ||
		    (nx.type == TOK_IDENTIFIER && (!strcmp(nx.text, "ref") || !strcmp(nx.text, "stride")))) {
			parser_report_error_code(p, STILL_E_TYPE,
				"immutable read-only is now the silent default; remove the 'read' keyword");
			return t;
		}
	}
	if (p->cur.type == TOK_MUT) {
		Token nx = lexer_peek(p->lexer);
		if (nx.type == TOK_LBRACKET || nx.type == TOK_STR ||
		    (nx.type == TOK_IDENTIFIER && (!strcmp(nx.text, "ref") || !strcmp(nx.text, "stride")))) {
			view_access = 2;
			parser_advance(p);
		}
	}
	int cb_has_effects = 0;
	unsigned cb_effect_mask = 0;
	if (p->cur.type == TOK_ATTRIBUTE && !strcmp(p->cur.text, "effects")) {
		parser_advance(p);
		char *raw = parser_capture_attr_expr(p);
		const char *bad = NULL; size_t bad_len = 0;
		cb_effect_mask = parser_parse_effects_mask_ex(raw, &bad, &bad_len);
		if (bad) {
			parser_report_error_code(p, STILL_E_TYPE,
				"unknown effect '%.*s' in `@effects(...)`", (int)bad_len, bad);
			return t;
		}
		cb_has_effects = 1;
		p->lexer->in_attr_header = 0;
		p->lexer->attr_after_item = 0;
		p->lexer->expect_attr_name = 0;
	}
	TokenType tok = p->cur.type;
	if (tok == TOK_IDENTIFIER && !strcmp(p->cur.text, "secret") &&
	    lexer_peek(p->lexer).type == TOK_LANGLE) {
		parser_advance(p);
		parser_advance(p);
		t = parser_type(p);
		t->is_secret = 1;
		parser_consume_type_end(p);
		return t;
	}
    if (tok == TOK_IDENTIFIER && !strcmp(p->cur.text,"callback") && lexer_peek(p->lexer).type == TOK_LANGLE) {
        t->kind = TYPE_CALLBACK;
        t->has_effect_bound = cb_has_effects;
        t->effect_bound = cb_effect_mask;
        parser_advance(p);
        parser_advance(p);
        t->inner = parser_type(p);
        Type *arguments[16];
        while (!p->had_error && p->cur.type == TOK_COMMA) {
            parser_advance(p);
            if (t->argument_count == 16) {
                parser_report_error_code(p,STILL_E_ARITY,"callback types support up to sixteen parameters");
                return t;
            }
            arguments[t->argument_count++] = parser_type(p);
        }
        if (t->argument_count) {
            t->arguments = arena_alloc(p->arena,t->argument_count * sizeof(*t->arguments));
            memcpy(t->arguments,arguments,t->argument_count * sizeof(*t->arguments));
        }
        parser_consume_type_end(p);
        goto handle_type_postfix;
    }
    if (tok == TOK_IDENTIFIER && !strcmp(p->cur.text,"box_lambda") && lexer_peek(p->lexer).type == TOK_LANGLE) {
        t = parser_parse_box_lambda_type(p, cb_has_effects, cb_effect_mask);
        goto handle_type_postfix;
    }
	if (cb_has_effects) {
		parser_report_error_code(p, STILL_E_TYPE, "@effects(...) on a type is only supported on callback<...> or box_lambda<...>");
		return t;
	}
	if (tok==TOK_IDENTIFIER && (!strcmp(p->cur.text,"option") || !strcmp(p->cur.text,"result") || !strcmp(p->cur.text,"seq")) &&
	    lexer_peek(p->lexer).type==TOK_LANGLE) {
		t->kind=!strcmp(p->cur.text,"option") ? TYPE_OPTION : (!strcmp(p->cur.text,"seq") ? TYPE_SEQ : TYPE_RESULT);
		parser_advance(p); parser_advance(p);
		t->inner=parser_type(p);
		if (t->kind==TYPE_RESULT) { parser_consume(p,TOK_COMMA,"result requires success and error types"); t->error=parser_type(p); }
		parser_consume_type_end(p);
		return t;
	}
    if (tok == TOK_IDENTIFIER && (!strcmp(p->cur.text, "dyn") || !strcmp(p->cur.text, "view")) &&
        lexer_peek(p->lexer).type == TOK_LANGLE) {
        t->kind = !strcmp(p->cur.text, "dyn") ? TYPE_INTERFACE_BOX : TYPE_INTERFACE_VIEW;
        parser_advance(p);
        parser_advance(p);
        t->name = p->cur.text;
        parser_consume(p, TOK_IDENTIFIER, "Expected name in dynamic interface type");
        if (p->cur.type == TOK_COMMA) {
            Type *arguments[16];
            do {
                parser_advance(p);
                if (t->argument_count == 16) {
                    parser_report_error_code(p,STILL_E_ARITY,"dynamic interfaces support up to 16 associated types");
                    return t;
                }
                arguments[t->argument_count++] = parser_type(p);
            } while (!p->had_error && p->cur.type == TOK_COMMA);
            t->arguments = arena_alloc(p->arena,t->argument_count * sizeof(*t->arguments));
            memcpy(t->arguments,arguments,t->argument_count * sizeof(*t->arguments));
        }
        parser_consume_type_end(p);
        parser_note_interface_type(p,t);
        goto handle_type_postfix;
    }

    if (tok == TOK_IDENTIFIER && !strcmp(p->cur.text, "resource")) {
        t->kind = TYPE_RESOURCE;
        parser_advance(p);
        goto handle_type_postfix;
    }

	if (tok == TOK_IDENTIFIER && strcmp(p->cur.text, "arena") == 0) {
		parser_advance(p);
		t->kind = TYPE_ARENA;
		return t;
	}
	if (tok == TOK_IDENTIFIER && !strcmp(p->cur.text, "tensor")) {
		return parser_tensor_type(p);
	}
	if (tok == TOK_IDENTIFIER && !strcmp(p->cur.text, "range") &&
	    lexer_peek(p->lexer).type != TOK_LANGLE) {
		parser_advance(p);
		t = parser_get_or_create_range_type(p);
		goto handle_type_postfix;
	}
	if (tok==TOK_IDENTIFIER && !strcmp(p->cur.text,"handle")) { parser_advance(p); t->kind=TYPE_HANDLE; return t; }
	if (tok == TOK_IDENTIFIER && !strcmp(p->cur.text, "vec") && lexer_peek(p->lexer).type == TOK_LANGLE) {
		t->kind = TYPE_VEC;
		parser_advance(p);
		parser_advance(p);
		t->inner = parser_type(p);
		parser_consume_type_end(p);
		goto handle_type_postfix;
	}
	if (tok == TOK_IDENTIFIER && !strcmp(p->cur.text, "stride") && lexer_peek(p->lexer).type == TOK_LANGLE) {
		t->kind = TYPE_STRIDE;
		t->origin_access = view_access;
		parser_advance(p);
		parser_advance(p);
		t->inner = parser_type(p);
		parser_consume_type_end(p);
		goto handle_type_postfix;
	}
	if (tok == TOK_IDENTIFIER && !strcmp(p->cur.text, "memory_order") &&
	    lexer_peek(p->lexer).type != TOK_LANGLE) {
		parser_advance(p);
		t->kind = TYPE_ENUM;
		t->name = "memory_order";
		return t;
	}
	if (tok == TOK_IDENTIFIER && !strcmp(p->cur.text, "atomic") &&
	    lexer_peek(p->lexer).type == TOK_LANGLE) {
		t->kind = TYPE_ATOMIC;
		parser_advance(p);
		parser_advance(p);
		t->inner = parser_type(p);
		parser_consume_type_end(p);
		goto handle_type_postfix;
	}
	if (tok == TOK_IDENTIFIER && !strcmp(p->cur.text, "mutex") &&
	    lexer_peek(p->lexer).type == TOK_LANGLE) {
		int is_mu = 1;
		parser_advance(p);
		parser_advance(p);
		Type *inner = parser_type(p);
		parser_consume_type_end(p);
		Type *args1[1] = { inner };
		char *sname = parser_instance_name(p, is_mu ? "wky_mutex" : "wky_atomic", args1, 1);
		int exists = 0;
		for (int i = 0; i < p->struct_name_count; ++i)
			if (!strcmp(p->struct_names[i], sname)) { exists = 1; break; }
		if (!exists) {
			ASTNode *st = arena_alloc(p->arena, sizeof(*st));
			st->type = NODE_STRUCT_DECL;
			st->data.struct_decl.name = sname;
			st->data.struct_decl.is_unique = is_mu;
			st->data.struct_decl.is_complete = 1;
			st->is_pub = 1;
			st->module_name = p->cur_module;
			ASTNode *f_head = NULL, **f_tail = &f_head;
			if (is_mu) {
				ASTNode *mf = arena_alloc(p->arena, sizeof(*mf));
				mf->type = NODE_VAR_DECL;
				mf->data.var_decl.name = "mu";
				Type *vt = arena_alloc(p->arena, sizeof(*vt));
				vt->kind = TYPE_VOID;
				Type *pt = arena_alloc(p->arena, sizeof(*pt));
				pt->kind = TYPE_PTR;
				pt->inner = vt;
				mf->data_type = pt;
				mf->module_name = "@builtin";
				*f_tail = mf; f_tail = &mf->next;
			}
			ASTNode *df = arena_alloc(p->arena, sizeof(*df));
			df->type = NODE_VAR_DECL;
			df->data.var_decl.name = is_mu ? "data" : "val";
			df->data_type = inner;
			df->is_pub = !is_mu;
			df->module_name = is_mu ? "@builtin" : p->cur_module;
			*f_tail = df;
			st->data.struct_decl.fields = f_head;
			if (PARSER_STRUCTS(p)) {
				p->struct_names[p->struct_name_count] = sname;
				p->struct_nodes[p->struct_name_count] = st;
				p->struct_name_count++;
			}
			if (p->prog_tail && *p->prog_tail) {
				**p->prog_tail = st;
				*p->prog_tail = &st->next;
			}
		}
		t->kind = TYPE_STRUCT;
		t->name = sname;
		goto handle_type_postfix;
	}
	if (tok == TOK_IDENTIFIER &&
	    (!strcmp(p->cur.text, "heap") ||
	     !strcmp(p->cur.text, "shared") || !strcmp(p->cur.text, "atomic_shared") ||
	     !strcmp(p->cur.text, "frozen")) &&
	    lexer_peek(p->lexer).type == TOK_LANGLE) {
		t->kind = !strcmp(p->cur.text, "heap") ? TYPE_HEAP :
		          !strcmp(p->cur.text, "shared") ? TYPE_SHARED :
		          TYPE_ATOMIC_SHARED;
		parser_advance(p);
		parser_advance(p);
		t->inner = parser_type(p);
		parser_consume_type_end(p);
		return t;
	}
	if (tok == TOK_IDENTIFIER &&
		(!strcmp(p->cur.text, "owner") || !strcmp(p->cur.text, "ref")) &&
		lexer_peek(p->lexer).type == TOK_LANGLE) {
		t->kind = !strcmp(p->cur.text, "owner") ? TYPE_OWNER : TYPE_REF;
		t->origin_access = (t->kind == TYPE_REF) ? view_access : 0;
		parser_advance(p);
		parser_advance(p);
		t->inner = parser_type(p);
		parser_consume_type_end(p);
		return t;
	}

	// Prefix array syntax: [N]T. Empty brackets make a slice []T -- a
	// ptr+len view, no ownership.
    if (tok == TOK_IDENTIFIER && !strcmp(p->cur.text, "simd") &&
        lexer_peek(p->lexer).type == TOK_LANGLE) {
        parser_advance(p);
        parser_advance(p);
        Type *element = parser_type(p);
        parser_consume(p, TOK_COMMA, "Expected ',' before SIMD lane count");
        ValueExpr *lanes = parser_value_expression(p);
        parser_consume_type_end(p);
        t->kind = TYPE_SIMD;
        t->inner = element;
        t->value_expr = lanes;
        return parser_specialize_type(p, t);
    }

	if (tok == TOK_LBRACKET) {
		parser_advance(p);
		if (p->cur.type == TOK_RBRACKET) {
			parser_advance(p);
			Type *elem = parser_type(p);
			t->kind = TYPE_SLICE;
			t->origin_access = view_access;
			t->inner = elem;
			return t;
		}
		ValueExpr *length = parser_value_expression(p);
		long len = parser_value_size(p, length);
		parser_consume(p, TOK_RBRACKET, "Expected ']' after array length");
		Type *elem = parser_type(p);
		t->kind = TYPE_ARRAY;
		t->inner = elem;
		t->array_len = len;
		if (length && length->kind != VALUE_LITERAL) {
            uint64_t concrete;
            if (!parser_value_evaluate(p, length, &concrete)) {
                if (p->reading_interface || (p->type_parameter_count && !p->type_bindings)) t->value_expr = length;
                else parser_report_error_code(p, STILL_E_TYPE, "array length must be a resolved compile-time value");
            }
        }
		return t;
	}

	if (tok == TOK_U32)
		t->kind = TYPE_U32;
	else if (tok == TOK_I32)
		t->kind = TYPE_I32;
	else if (tok == TOK_F16)
		t->kind = TYPE_F16;
	else if (tok == TOK_BF16)
		t->kind = TYPE_BF16;
	else if (tok == TOK_F32)
		t->kind = TYPE_F32;
	else if (tok == TOK_VOID)
		t->kind = TYPE_VOID;
	else if (tok == TOK_BOOL)
		t->kind = TYPE_BOOL;
	else if (tok == TOK_CHAR)
		t->kind = TYPE_CHAR;
	else if (tok == TOK_I8)
		t->kind = TYPE_I8;
	else if (tok == TOK_U8)
		t->kind = TYPE_U8;
	else if (tok == TOK_I16)
		t->kind = TYPE_I16;
	else if (tok == TOK_U16)
		t->kind = TYPE_U16;
	else if (tok == TOK_I64)
		t->kind = TYPE_I64;
	else if (tok == TOK_U64)
		t->kind = TYPE_U64;
	else if (tok == TOK_I128)
		t->kind = TYPE_I128;
	else if (tok == TOK_U128)
		t->kind = TYPE_U128;
	else if (tok == TOK_F64)
		t->kind = TYPE_F64;
	else if (tok == TOK_IDENTIFIER && !strcmp(p->cur.text, "math_int")) {
		t->kind = TYPE_I64;
		t->is_math_int = 1;
	}
	else if (tok == TOK_STR) {
		// `str` is a builtin: a fat {ptr,len} view over UTF-8 bytes
		// (IDEAS 3) -- same layout as []u8. `.len`/`.data`, content
		// comparison, concat and indexing are primitives on the view.
		// Falls through to the shared postfix handling below, so
		// `str*` (ptr-to-view) also works.
		Type *ch = arena_alloc(p->arena, sizeof(Type));
		ch->kind = TYPE_U8;
		ch->inner = NULL;
		t->kind = TYPE_SLICE;
		t->origin_access = view_access;
		t->inner = ch;
		t->is_text = 1;
	} else if (tok == TOK_IDENTIFIER && strcmp(p->cur.text, "chan") == 0 &&
			   lexer_peek(p->lexer).type == TOK_LANGLE) {
		// chan<T>: a buffered channel over T (IDEAS 3). Cooperative
		// single-thread semantics: blocking ops yield via drop{}.
		parser_advance(p); // 'chan'
		parser_advance(p); // '<'
		Type *elem = parser_type(p);
		parser_consume_type_end(p);
		t->kind = TYPE_CHAN;
		t->inner = elem;
		return t;
	} else if (tok == TOK_LPAREN) {
		parser_advance(p); // eat '('
		if (p->cur.type == TOK_RPAREN) {
			parser_advance(p);
			t->kind = TYPE_VOID;
			goto handle_type_postfix;
		}
		Type *tuple_elems[16];
		int elem_count = 0;
		while (!p->had_error && p->cur.type != TOK_RPAREN && p->cur.type != TOK_EOF) {
			if (elem_count == 16) { parser_report_error_code(p,STILL_E_ARITY,"tuple types support up to 16 elements"); break; }
			tuple_elems[elem_count++] = parser_type(p);
			if (p->cur.type == TOK_COMMA) {
				parser_advance(p);
			} else {
				break;
			}
		}
		parser_consume(p, TOK_RPAREN, "Expected ')' after tuple type");
		Type *tup = parser_get_or_create_tuple_type(p, tuple_elems, elem_count);
		*t = *tup;
		goto handle_type_postfix;
	} else if (tok == TOK_IDENTIFIER) {
		char *sname = p->cur.text;
        int parameter = import_module ? -1 : parser_type_parameter_index(p, sname);
        if (!import_module && parameter < 0 && !p->had_error)
            parser_check_unqualified_import(p, sname);
        if (lexer_peek(p->lexer).type == TOK_LANGLE) {
			parser_advance(p); // 'Pair'
			Type *concretes[8];
			int concrete_count = parser_generic_arguments(p, concretes, "generic structs support up to 8 type arguments");
            *t = *parser_apply_type(p, sname, concretes, concrete_count);
            goto handle_type_postfix;
        } else if (parameter >= 0) {
            if (p->value_parameters & (1u << parameter))
                parser_report_error_code(p, STILL_E_TYPE, "value parameter '%s' used as a type", sname);
            if (p->type_bindings)
                *t = *p->type_bindings[parameter];
            else
                *t = (Type){.kind = TYPE_STRUCT, .name = sname};
		} else if (parser_is_enum_name(p, sname)) {
			t->kind = TYPE_ENUM;
			t->name = sname;
		} else if (parser_is_model_name(p, sname)) {
			t->kind = TYPE_NN_MODULE;
			t->name = sname;
		} else {
			TypeKind simd_ek;
			long simd_lanes = 0;
			int simd_native = 0, simd_mask = 0;
			if (parser_parse_simd_type_name(sname, &simd_ek, &simd_lanes, &simd_native, &simd_mask)) {
				*t = *parser_simd_make_type(p, simd_ek, simd_lanes, simd_native, simd_mask);
			} else {
				t->kind = TYPE_STRUCT;
				t->name = sname;
				for (int ai = p->alias_count - 1; ai >= 0; --ai)
					if (!strcmp(p->aliases[ai].name, sname)) { *t = *p->aliases[ai].type; break; }
			}
		}
	} else {
		parser_report_error(p, "Expected type");
		return t;
	}
	parser_advance(p);
handle_type_postfix:
    while (p->cur.type == TOK_COLON && lexer_peek(p->lexer).type == TOK_COLON) {
        parser_advance(p);
        parser_advance(p);
        char *member = p->cur.text;
        parser_consume(p, TOK_IDENTIFIER, "Expected associated type name");
        Type *projected = parser_associated_type(p, t, member);
        t = arena_alloc(p->arena, sizeof(*t));
        *t = *projected;
    }
	// Postfix [N]: fixed-size array type, e.g. [4]i32 or [16]User*
	if (p->cur.type == TOK_LBRACKET) {
		parser_advance(p);
		ValueExpr *length = parser_value_expression(p);
		long len = parser_value_size(p, length);
		parser_consume(p, TOK_RBRACKET, "Expected ']' after array length");
		Type *arr = arena_alloc(p->arena, sizeof(Type));
		arr->kind = TYPE_ARRAY;
		arr->inner = t;
		arr->array_len = len;
		if (length && length->kind != VALUE_LITERAL) {
            uint64_t concrete;
            if (!parser_value_evaluate(p, length, &concrete)) {
                if (p->reading_interface || (p->type_parameter_count && !p->type_bindings)) arr->value_expr = length;
                else parser_report_error_code(p, STILL_E_TYPE, "array length must be a resolved compile-time value");
            }
        }
		t = arr;
	}
	TokenType cur_t = p->cur.type;
	while (cur_t == TOK_STAR || cur_t == TOK_AMP) {
		parser_advance(p);
		if (cur_t == TOK_STAR) {
			Type *ptr = arena_alloc(p->arena, sizeof(Type));
			ptr->kind = TYPE_PTR;
			ptr->inner = t;
			t = ptr;
		} else {
			Type *amp = arena_alloc(p->arena, sizeof(Type));
			amp->kind = TYPE_AMP;
			amp->inner = t;
			t = amp;
		}
		cur_t = p->cur.type;
	}
	return t;
}

static int parser_type_is_signed_k(Type *t) {
	if (!t)
		return 0;
	switch (t->kind) {
	case TYPE_I8: case TYPE_I16: case TYPE_I32: case TYPE_I64: case TYPE_I128:
		return 1;
	default:
		return 0;
	}
}

// Shared singleton for expression-level bool results (comparisons, logical
// ops). Values are i1 in IR, so a `let f = a < b;` declares an i1 local --
// no zext to u32, no trunc on use.
Type *parser_bool_result_type(Parser *p) {
	if (!p->bool_type) {
		p->bool_type = arena_alloc(p->arena, sizeof(Type));
		p->bool_type->kind = TYPE_BOOL;
	}
	return p->bool_type;
}

// Integer promotion at the AST level: pick the type both sides coerce to
// without loss -- the wider width; signed wins when widths tie. NULL types
// pass through so untyped operands keep today's i32-default behavior.
Type *parser_unify_types(Parser *p, Type *a, Type *b) {
	if (!a)
		return b;
	if (!b)
		return a;
	int a_int = (a->kind >= TYPE_I8 && a->kind <= TYPE_U128) ||
				a->kind == TYPE_CHAR || a->kind == TYPE_BOOL;
	int b_int = (b->kind >= TYPE_I8 && b->kind <= TYPE_U128) ||
				b->kind == TYPE_CHAR || b->kind == TYPE_BOOL;
	if (a_int && b_int) {
		static const int rank[] = {
			[TYPE_I8] = 1, [TYPE_U8] = 1, [TYPE_CHAR] = 1,
			[TYPE_I16] = 2, [TYPE_U16] = 2,
			[TYPE_I32] = 3, [TYPE_U32] = 3,
			[TYPE_I64] = 4, [TYPE_U64] = 4,
			[TYPE_I128] = 5, [TYPE_U128] = 5,
			[TYPE_BOOL] = 0,
		};
		int ra = rank[a->kind];
		int rb = rank[b->kind];
		if (ra != rb)
			return ra > rb ? a : b;
		return parser_type_is_signed_k(a) ? a : b;
	}
	// Mixed FP widths: the result is the wider precision (f16+bf16 meet
	// at f32, f32+f64 -> f64) -- mirrors the runtime promotion in
	// codegen's binop path so parse-time and IR-time types agree.
	int a_fp = (a->kind >= TYPE_F16 && a->kind <= TYPE_F64);
	int b_fp = (b->kind >= TYPE_F16 && b->kind <= TYPE_F64);
	if (a_fp && b_fp) {
		static const int fp_rank[] = {
			[TYPE_F16] = 1, [TYPE_BF16] = 1, [TYPE_F32] = 2, [TYPE_F64] = 3};
		return fp_rank[a->kind] >= fp_rank[b->kind] ? a : b;
	}
	// Int mixed with FP: usual arithmetic conversions promote the int to
	// the FP side (`2 * 1.5f32` is 3.0f32), same rule as C.
	if (a_int && b_fp)
		return b;
	if (b_int && a_fp)
		return a;
	return a->kind == b->kind ? a : NULL;
}
