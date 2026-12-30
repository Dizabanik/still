#include "internal.h"

static void parser_slice_pattern(Parser *p, ASTNode *arm, Type *type) {
	parser_advance(p);
	arm->data.match_arm.is_slice_pattern = 1;
	ASTNode **tail = &arm->data.match_arm.bindings;
	while (!p->had_error && p->cur.type != TOK_RBRACKET && p->cur.type != TOK_EOF) {
		int rest = p->cur.type == TOK_DOTDOT;
		if (rest) {
			parser_advance(p);
			parser_consume(p, TOK_DOT, "Expected '...' before the remaining slice");
			if (arm->data.match_arm.slice_has_rest) {
				parser_report_error_code(p, STILL_E_TYPE, "slice pattern can bind only one remainder");
				return;
			}
			arm->data.match_arm.slice_has_rest = 1;
		} else if (++arm->data.match_arm.slice_fixed_count > 128) {
			parser_report_error_code(p, STILL_E_ARITY, "slice pattern supports up to 128 fixed elements");
			return;
		}
		ASTNode *binding = arena_alloc(p->arena, sizeof(*binding));
		binding->type = NODE_VAR_DECL;
		binding->line = p->cur.line;
		binding->data.var_decl.name = p->cur.text;
		binding->data_type = type->inner;
		if (rest) {
			Type *slice = arena_alloc(p->arena, sizeof(*slice));
			slice->kind = TYPE_SLICE;
			slice->inner = type->inner;
			binding->data_type = slice;
			binding->data.var_decl.is_slice_pattern_rest = 1;
		}
		parser_consume(p, TOK_IDENTIFIER, "Expected binding name or '_' in slice pattern");
		*tail = binding;
		tail = &binding->next;
		if (p->cur.type != TOK_COMMA) break;
		parser_advance(p);
	}
	parser_consume(p, TOK_RBRACKET, "Expected ']' after slice pattern");
}

ASTNode *parser_match(Parser *p) {
	parser_advance(p); // eat `match`
	ASTNode *target = parser_expr(p);
	parser_consume(p, TOK_LBRACE, "Expected '{' after match target");
	Type *target_type=parser_deduce_node_type(p,target);

	ASTNode *arms_head = NULL;
	ASTNode **arms_tail = &arms_head;
	Type *inferred_arm_type = NULL;

	while (!p->had_error && p->cur.type != TOK_RBRACE && p->cur.type != TOK_EOF) {
		ASTNode *arm = arena_alloc(p->arena, sizeof(ASTNode));
		arm->type = NODE_MATCH_ARM;
		arm->line = p->cur.line;

		if (p->cur.type == TOK_ELSE ||
			(p->cur.type == TOK_IDENTIFIER && strcmp(p->cur.text, "_") == 0)) {
			arm->data.match_arm.is_else = 1;
			parser_advance(p);
		} else if (p->cur.type == TOK_LBRACKET) {
			if (!target_type || (target_type->kind != TYPE_ARRAY && target_type->kind != TYPE_SLICE)) {
				parser_report_error_code(p, STILL_E_TYPE, "slice pattern requires a contiguous array or slice");
				return NULL;
			}
			parser_slice_pattern(p, arm, target_type);
		} else {
			const char *module = parser_import_reference(p, &p->cur, p->lexer, 1);
			if (!module && p->cur.type == TOK_IDENTIFIER && lexer_peek(p->lexer).type == TOK_DOT)
				parser_check_unqualified_import(p, p->cur.text);
			char *vname = p->cur.text;
			parser_consume(p, TOK_IDENTIFIER, "Expected variant name in pattern");
			char *ename = NULL;
			if (p->cur.type == TOK_LANGLE && parser_is_generic_enum_name(p, vname)) {
				Type *concretes[8];
				int concrete_count = parser_generic_arguments(p, concretes, "generic enums support up to 8 type arguments");
				Type *inst = parser_apply_type(p, vname, concretes, concrete_count);
				ename = inst->name;
				parser_consume(p, TOK_DOT, "Expected '.' after generic enum name in pattern");
				vname = p->cur.text;
				parser_consume(p, TOK_IDENTIFIER, "Expected variant name after '.'");
			} else if (p->cur.type == TOK_DOT) {
				ename = vname;
				if (target_type && target_type->kind == TYPE_ENUM && target_type->name) {
					size_t elen = strlen(ename);
					if (!strncmp(target_type->name, ename, elen) &&
					    target_type->name[elen] == '$' && target_type->name[elen + 1] == '$')
						ename = target_type->name;
				}
				parser_advance(p); // eat '.'
				vname = p->cur.text;
				parser_consume(p, TOK_IDENTIFIER, "Expected variant name after '.'");
			} else {
				ename = target_type && target_type->kind==TYPE_ENUM ? target_type->name :
					(char *)parser_find_enum_name_by_variant(p, vname);
			}
			arm->data.match_arm.enum_name = ename;
			arm->data.match_arm.variant_name = vname;

			EnumVariant *ev = parser_find_enum_variant_in_parser(p, ename, vname);
			EnumVariant builtin={0};
			if (target_type && (target_type->kind==TYPE_OPTION || target_type->kind==TYPE_RESULT)) {
				int success=!strcmp(vname,target_type->kind==TYPE_OPTION ? "some" : "ok");
				int failure=!strcmp(vname,target_type->kind==TYPE_OPTION ? "none" : "err");
				if (success || failure) {
					Type *payload=success ? target_type->inner : target_type->error;
					builtin.payload_count=payload && payload->kind!=TYPE_VOID;
					builtin.payload_types[0]=payload;
					ev=&builtin;
					if (!ename) arm->data.match_arm.enum_name=NULL;
				}
			}

			if (p->cur.type == TOK_LPAREN) {
				parser_advance(p); // eat '('
				ASTNode *bhead = NULL;
				ASTNode **btail = &bhead;
				int bi = 0;
				while (!p->had_error && p->cur.type != TOK_RPAREN && p->cur.type != TOK_EOF) {
					char *bname = p->cur.text;
					parser_consume(p, TOK_IDENTIFIER, "Expected identifier in pattern");
					ASTNode *bdecl = arena_alloc(p->arena, sizeof(ASTNode));
					bdecl->type = NODE_VAR_DECL;
					bdecl->data.var_decl.name = bname;
					if (ev && bi < ev->payload_count) {
						bdecl->data_type = ev->payload_types[bi];
					} else {
						Type *it = arena_alloc(p->arena, sizeof(Type));
						it->kind = TYPE_I64;
						bdecl->data_type = it;
					}
					*btail = bdecl;
					btail = &bdecl->next;
					bi++;
					if (p->cur.type == TOK_COMMA)
						parser_advance(p);
					else
						break;
				}
				parser_consume(p, TOK_RPAREN, "Expected ')' after pattern bindings");
				arm->data.match_arm.bindings = bhead;
			}
		}

		parser_consume(p, TOK_FAT_ARROW, "Expected '=>' after pattern");

		// Register pattern bindings into parser decls for scope resolution in arm body
		int saved_decls = p->decl_count;
		for (ASTNode *b = arm->data.match_arm.bindings; b; b = b->next) {
			if (arm->data.match_arm.is_slice_pattern && !strcmp(b->data.var_decl.name, "_")) continue;
			if (PARSER_GROW(p, decls, p->decl_count + 1)) {
				p->decls[p->decl_count].name = b->data.var_decl.name;
				p->decls[p->decl_count].node = b;
				p->decl_count++;
			}
		}

		ASTNode *body = NULL;
		if (p->cur.type == TOK_LBRACE) {
			int saved_vb = p->in_value_block;
			p->in_value_block = 1;
			body = parser_block(p);
			p->in_value_block = saved_vb;
		} else {
			body = parser_expr(p);
		}
		p->decl_count = saved_decls; // unbind arm pattern variables

		arm->data.match_arm.body = body;
		Type *bt = body ? parser_deduce_node_type(p, body) : NULL;
		if (bt) {
			inferred_arm_type = parser_unify_types(p, inferred_arm_type, bt);
		}

		*arms_tail = arm;
		arms_tail = &arm->next;

		if (p->cur.type == TOK_COMMA)
			parser_advance(p);
	}
	parser_consume(p, TOK_RBRACE, "Expected '}' after match arms");

	ASTNode *mnode = arena_alloc(p->arena, sizeof(ASTNode));
	mnode->type = NODE_MATCH;
	mnode->data.match_stmt.target = target;
	mnode->data.match_stmt.arms = arms_head;
	mnode->data_type = inferred_arm_type;
	return mnode;
}
