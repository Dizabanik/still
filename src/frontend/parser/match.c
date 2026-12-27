#include "internal.h"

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
		} else {
			const char *module = parser_import_reference(p, &p->cur, p->lexer, 1);
			if (!module && p->cur.type == TOK_IDENTIFIER && lexer_peek(p->lexer).type == TOK_DOT)
				parser_check_unqualified_import(p, p->cur.text);
			char *vname = p->cur.text;
			parser_consume(p, TOK_IDENTIFIER, "Expected variant name in pattern");
			char *ename = NULL;
			if (p->cur.type == TOK_DOT) {
				ename = vname;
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
			if (PARSER_GROW(p, decls, p->decl_count + 1)) {
				p->decls[p->decl_count].name = b->data.var_decl.name;
				p->decls[p->decl_count].node = b;
				p->decl_count++;
			}
		}

		ASTNode *body = NULL;
		if (p->cur.type == TOK_LBRACE) {
			body = parser_block(p);
		} else {
			body = parser_expr(p);
		}
		p->decl_count = saved_decls; // unbind arm pattern variables

		arm->data.match_arm.body = body;
		if (body && body->data_type) {
			inferred_arm_type = parser_unify_types(p,inferred_arm_type,body->data_type);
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
