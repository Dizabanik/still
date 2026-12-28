#include "internal.h"

Type *parser_torch_make_type(Parser *p, TypeKind kind, const char *name) {
    Type *t = arena_alloc(p->arena, sizeof(Type));
    t->kind = kind;
    if (name) t->name = arena_strdup(p->arena, name);
    return t;
}

int parser_is_torch_alias(Parser *p, const char *name, const char **full_out) {
    if (!name) return 0;
    for (int i = 0; i < p->torch_alias_count; ++i) {
        if (!strcmp(p->torch_aliases[i].alias, name)) {
            if (full_out) *full_out = p->torch_aliases[i].full_path;
            return 1;
        }
    }
    return 0;
}

int parser_is_model_name(Parser *p, const char *name) {
    if (!name) return 0;
    for (int i = 0; i < p->model_count; ++i) {
        if (!strcmp(p->model_names[i], name)) return 1;
    }
    return 0;
}

ASTNode *parser_find_model_decl(Parser *p, const char *name) {
    if (!p || !p->program || !name) return NULL;
    for (ASTNode *n = p->program->next; n; n = n->next) {
        if (n->type == NODE_MODEL_DECL && n->data.model_decl.name &&
            !strcmp(n->data.model_decl.name, name))
            return n;
    }
    return NULL;
}

ASTNode *parser_model_find_field(Parser *p, const char *model_name, const char *field_name) {
    const char *cur = model_name;
    int guard = 0;
    while (cur && guard++ < 16) {
        ASTNode *md = parser_find_model_decl(p, cur);
        if (!md) return NULL;
        for (ASTNode *f = md->data.model_decl.fields; f; f = f->next) {
            if (f->data.var_decl.name && !strcmp(f->data.var_decl.name, field_name))
                return f;
        }
        cur = md->data.model_decl.base_name;
    }
    return NULL;
}

int parser_model_has_method(Parser *p, const char *model_name, const char *method_name, const char **owner_out) {
    const char *cur = model_name;
    int guard = 0;
    while (cur && guard++ < 16) {
        if (!strcmp(cur, "__builtin__")) return 0;
        ASTNode *md = parser_find_model_decl(p, cur);
        if (!md) return 0;
        char *mm = parser_qualified_name(p, cur, "__", method_name);
        if (parser_fn_sig_known(p, mm)) {
            if (owner_out) *owner_out = cur;
            return 1;
        }
        cur = md->data.model_decl.base_name;
    }
    return 0;
}

ASTNode *parser_torch_import(Parser *p) {
    int line = p->cur.line;
    char full[256];
    full[0] = '\0';
    char *last_seg = NULL;
    char *first_seg = p->cur.text;
    parser_consume(p, TOK_IDENTIFIER, "Lib name or quoted path");
    snprintf(full, sizeof(full), "%s", first_seg ? first_seg : "");
    last_seg = first_seg;
    while (p->cur.type == TOK_DOT) {
        parser_advance(p);
        char *seg = p->cur.text;
        parser_consume(p, TOK_IDENTIFIER, "Expected module segment after '.'");
        size_t fl = strlen(full);
        snprintf(full + fl, sizeof(full) - fl, ".%s", seg ? seg : "");
        last_seg = seg;
    }
    char *alias = last_seg;
    if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "as")) {
        parser_advance(p);
        alias = p->cur.text;
        parser_consume(p, TOK_IDENTIFIER, "Expected alias name after 'as'");
    }
    if (first_seg && strcmp(first_seg, "torch") && strcmp(full, "stdc")) {
        parser_report_error_code(p, STILL_E_PARSE, "unknown module '%s'", full);
        return NULL;
    }
    parser_consume(p, TOK_SEMICOLON, ";");
    ASTNode *imp = arena_alloc(p->arena, sizeof(ASTNode));
    imp->type = NODE_IMPORT;
    imp->line = line;
    imp->data.import.lib_name = arena_strdup(p->arena, full);
    imp->data.import.import_alias = alias ? arena_strdup(p->arena, alias) : NULL;
    if (first_seg && !strcmp(first_seg, "torch")) {
        p->uses_torch = 1;
        int updated = 0;
        for (int i = 0; i < p->torch_alias_count; ++i) {
            if (!strcmp(p->torch_aliases[i].alias, alias)) {
                p->torch_aliases[i].full_path = imp->data.import.lib_name;
                updated = 1;
                break;
            }
        }
        if (!updated && p->torch_alias_count < 32) {
            p->torch_aliases[p->torch_alias_count].alias = imp->data.import.import_alias;
            p->torch_aliases[p->torch_alias_count].full_path = imp->data.import.lib_name;
            p->torch_alias_count++;
        }
    }
    return imp;
}

static const char *parse_torch_default_val(Parser *p) {
    if (p->cur.type == TOK_STRING_LIT || p->cur.type == TOK_IDENTIFIER) {
        char *v = arena_strdup(p->arena, p->cur.text);
        parser_advance(p);
        return v;
    }
    if (p->cur.type >= TOK_BOOL && p->cur.type <= TOK_F64) {
        char *v = arena_strdup(p->arena, p->cur.text);
        parser_advance(p);
        return v;
    }
    parser_report_error_code(p, STILL_E_TYPE, "Expected device or dtype name in 'default' statement");
    return NULL;
}

ASTNode *parser_torch_default(Parser *p) {
    int line = p->cur.line;
    parser_consume(p, TOK_DEFAULT, "Expected 'default'");
    ASTNode *n = arena_alloc(p->arena, sizeof(ASTNode));
    n->type = NODE_TORCH_DEFAULT;
    n->line = line;
    p->uses_torch = 1;
    for (;;) {
        if (p->cur.type != TOK_IDENTIFIER) {
            parser_report_error_code(p, STILL_E_PARSE, "Expected 'device' or 'dtype' in default statement");
            break;
        }
        const char *key = p->cur.text;
        parser_advance(p);
        parser_consume(p, TOK_ASSIGN, "Expected '=' after default key");
        const char *val = parse_torch_default_val(p);
        if (!strcmp(key, "device")) {
            n->data.torch_default.device = val;
        } else if (!strcmp(key, "dtype")) {
            n->data.torch_default.dtype = val;
        } else {
            parser_report_error_code(p, STILL_E_TYPE, "Unknown default option '%s' (expected 'device' or 'dtype')", key);
            break;
        }
        if (p->cur.type == TOK_COMMA) {
            parser_advance(p);
            continue;
        }
        break;
    }
    parser_consume(p, TOK_SEMICOLON, "Expected ';' after default statement");
    return n;
}

int parser_is_tensor_type_decl(Parser *p) {
    if (p->cur.type != TOK_IDENTIFIER || strcmp(p->cur.text, "tensor") != 0)
        return 0;
    Token nx = lexer_peek(p->lexer);
    if (nx.type == TOK_IDENTIFIER || nx.type == TOK_STAR || nx.type == TOK_AMP)
        return 1;
    if (nx.type != TOK_LBRACKET)
        return 0;
    Lexer look = *p->lexer;
    lexer_next(&look); /* '[' */
    Token t = lexer_next(&look);
    while (t.type != TOK_EOF && t.type != TOK_RBRACKET) {
        if (t.type != TOK_INT_LIT && t.type != TOK_IDENTIFIER &&
            t.type != TOK_COMMA && t.type != TOK_STAR && t.type != TOK_QUESTION)
            return 0;
        t = lexer_next(&look);
    }
    if (t.type != TOK_RBRACKET)
        return 0;
    Token after = lexer_next(&look);
    return after.type == TOK_IDENTIFIER || after.type == TOK_STAR || after.type == TOK_AMP;
}

Type *parser_tensor_type(Parser *p) {
    p->uses_torch = 1;
    Type *t = parser_torch_make_type(p, TYPE_TENSOR, NULL);
    parser_advance(p); /* consume 'tensor' */
    if (p->cur.type == TOK_LBRACKET) {
        parser_advance(p); /* consume '[' */
        if (p->cur.type != TOK_RBRACKET) {
            t->has_tensor_shape = 1;
            int rank = 0;
            while (!p->had_error && p->cur.type != TOK_RBRACKET && p->cur.type != TOK_EOF) {
                if (rank >= 8) {
                    parser_report_error_code(p, STILL_E_ARITY, "tensor shapes support up to 8 dimensions");
                    break;
                }
                if (p->cur.type == TOK_INT_LIT) {
                    long long d = atoll(p->cur.text);
                    if (d < 0) {
                        parser_report_error_code(p, STILL_E_TYPE, "tensor dimension must be non-negative");
                        d = 0;
                    }
                    t->shape_dims[rank] = (int64_t)d;
                    t->shape_syms[rank] = NULL;
                    parser_advance(p);
                } else if (p->cur.type == TOK_STAR || p->cur.type == TOK_QUESTION) {
                    t->shape_dims[rank] = -1;
                    t->shape_syms[rank] = NULL;
                    parser_advance(p);
                } else if (p->cur.type == TOK_IDENTIFIER) {
                    t->shape_dims[rank] = -1;
                    t->shape_syms[rank] = arena_strdup(p->arena, p->cur.text);
                    parser_advance(p);
                } else {
                    parser_report_error_code(p, STILL_E_TYPE, "Expected dimension size or symbol in tensor[...]");
                    break;
                }
                rank++;
                if (p->cur.type == TOK_COMMA) parser_advance(p);
                else break;
            }
            t->shape_rank = rank;
            if (rank == 1 && t->shape_syms[0]) {
                ASTNode *bound = parser_find_decl(p, t->shape_syms[0]);
                if (bound && (bound->type == NODE_VAR_DECL || bound->type == NODE_CONST_DECL)) {
                    t->shape_tuple_var = t->shape_syms[0];
                    t->shape_rank = 0;
                }
            }
        }
        parser_consume(p, TOK_RBRACKET, "Expected ']' after tensor shape");
    }
    return t;
}

static char *capture_ein_spec(Parser *p) {
    if (p->cur.type != TOK_LBRACKET) {
        parser_report_error_code(p, STILL_E_PARSE, "Expected '[' for ein axis specification");
        return NULL;
    }
    char buf[256];
    size_t len = 0;
    parser_advance(p); /* eat '[' */
    while (!p->had_error && p->cur.type != TOK_RBRACKET && p->cur.type != TOK_EOF) {
        const char *tx = p->cur.text ? p->cur.text : "";
        size_t tl = strlen(tx);
        if (len + tl + 1 >= sizeof(buf)) {
            parser_report_error_code(p, STILL_E_PARSE, "ein axis specification too long");
            return NULL;
        }
        memcpy(buf + len, tx, tl);
        len += tl;
        parser_advance(p);
    }
    buf[len] = '\0';
    parser_consume(p, TOK_RBRACKET, "Expected ']' after ein axis specification");
    return arena_strdup(p->arena, buf);
}

static ASTNode *parse_ein_operand_base(Parser *p) {
    ASTNode *expr = parser_primary(p);
    while (p->cur.type == TOK_DOT || p->cur.type == TOK_LPAREN || p->cur.type == TOK_LBRACKET) {
        if (p->cur.type == TOK_LBRACKET) {
            /* If another `[...]` immediately follows this `[...]`, treat this one as tensor indexing. */
            Lexer look = *p->lexer;
            int depth = 1;
            Token t = lexer_next(&look);
            while (depth > 0 && t.type != TOK_EOF) {
                if (t.type == TOK_LBRACKET) depth++;
                else if (t.type == TOK_RBRACKET) depth--;
                if (depth > 0) t = lexer_next(&look);
            }
            if (t.type == TOK_RBRACKET && lexer_next(&look).type == TOK_LBRACKET) {
                parser_advance(p); /* '[' */
                ASTNode *idx_e = parser_expr(p);
                parser_consume(p, TOK_RBRACKET, "Expected ']' after index");
                ASTNode *ix = arena_alloc(p->arena, sizeof(ASTNode));
                ix->type = NODE_INDEX;
                ix->line = p->prev.line;
                ix->data.index.object = expr;
                ix->data.index.index = idx_e;
                ix->data_type = parser_torch_make_type(p, TYPE_TENSOR, NULL);
                expr = ix;
                continue;
            }
            break;
        }
        if (p->cur.type == TOK_DOT) {
            parser_advance(p);
            ASTNode *mem = arena_alloc(p->arena, sizeof(ASTNode));
            mem->type = NODE_MEMBER_ACCESS;
            mem->line = p->prev.line;
            mem->data.member_access.object = expr;
            mem->data.member_access.member = p->cur.text;
            parser_consume(p, TOK_IDENTIFIER, "Expected member name in ein operand");
            expr = mem;
        } else {
            parser_advance(p);
            ASTNode *head = NULL, **tail = &head;
            while (!p->had_error && p->cur.type != TOK_RPAREN && p->cur.type != TOK_EOF) {
                ASTNode *arg = parser_expr(p);
                *tail = arg;
                if (arg) tail = &(*tail)->next;
                if (p->cur.type == TOK_COMMA) parser_advance(p);
                else break;
            }
            parser_consume(p, TOK_RPAREN, "Expected ')' in ein operand");
            ASTNode *call = arena_alloc(p->arena, sizeof(ASTNode));
            call->type = NODE_CALL;
            call->line = p->prev.line;
            call->data.call.callee = expr;
            call->data.call.args = head;
            call->data_type = parser_torch_make_type(p, TYPE_TENSOR, NULL);
            expr = call;
        }
    }
    return expr;
}

ASTNode *parser_ein_stmt(Parser *p) {
    int line = p->cur.line;
    p->uses_torch = 1;
    parser_advance(p); /* consume contextual 'ein' */
    char *lhs_name = p->cur.text;
    parser_consume(p, TOK_IDENTIFIER, "Expected output tensor name after 'ein'");
    char *lhs_spec = capture_ein_spec(p);
    parser_consume(p, TOK_ASSIGN, "Expected '=' in ein statement");
    ASTNode *rhs1 = parse_ein_operand_base(p);
    char *rhs1_spec = capture_ein_spec(p);
    ASTNode *rhs2 = NULL;
    char *rhs2_spec = NULL;
    if (p->cur.type == TOK_STAR) {
        parser_advance(p);
        rhs2 = parse_ein_operand_base(p);
        rhs2_spec = capture_ein_spec(p);
    }
    parser_consume(p, TOK_SEMICOLON, "Expected ';' after ein statement");

    ASTNode *existing = parser_find_decl(p, lhs_name);
    ASTNode *n = arena_alloc(p->arena, sizeof(ASTNode));
    n->type = NODE_EIN;
    n->line = line;
    n->data.ein_stmt.lhs_name = arena_strdup(p->arena, lhs_name);
    n->data.ein_stmt.lhs_spec = lhs_spec;
    n->data.ein_stmt.rhs1 = rhs1;
    n->data.ein_stmt.rhs1_spec = rhs1_spec;
    n->data.ein_stmt.rhs2 = rhs2;
    n->data.ein_stmt.rhs2_spec = rhs2_spec;
    n->data.ein_stmt.is_assign = existing ? 1 : 0;

    if (!existing) {
        ASTNode *decl = arena_alloc(p->arena, sizeof(ASTNode));
        decl->type = NODE_VAR_DECL;
        decl->line = line;
        decl->data.var_decl.name = n->data.ein_stmt.lhs_name;
        decl->data_type = parser_torch_make_type(p, TYPE_TENSOR, NULL);
        if (PARSER_GROW(p, decls, p->decl_count + 1)) {
            p->decls[p->decl_count].name = n->data.ein_stmt.lhs_name;
            p->decls[p->decl_count++].node = decl;
        }
    }
    return n;
}

ASTNode *parser_step_block_body(Parser *p) {
    int saved_decls = p->decl_count;
    parser_consume(p, TOK_LBRACE, "Expected '{'");
    ASTNode *block = arena_alloc(p->arena, sizeof(ASTNode));
    block->type = NODE_BLOCK;
    ASTNode **tail = &block->data.block.stmts;
    while (!p->had_error && p->cur.type != TOK_RBRACE && p->cur.type != TOK_EOF) {
        if (parser_is_c_style_declaration(p) || p->cur.type == TOK_AUTO ||
            p->cur.type == TOK_CONST || p->cur.type == TOK_RETURN ||
            p->cur.type == TOK_IF || p->cur.type == TOK_WHILE ||
            p->cur.type == TOK_FOR || p->cur.type == TOK_DEFAULT ||
            (p->cur.type == TOK_IDENTIFIER &&
             (!strcmp(p->cur.text, "ein") || !strcmp(p->cur.text, "infer")))) {
            *tail = parser_statement(p);
        } else {
            ASTNode *e = parser_expr(p);
            if (p->cur.type == TOK_RBRACE) {
                *tail = e;
            } else {
                *tail = parser_expr_stmt_tail(p, e, 1);
            }
        }
        while (*tail) tail = &(*tail)->next;
    }
    parser_consume(p, TOK_RBRACE, "Expected '}'");
    p->decl_count = saved_decls;
    return block;
}

ASTNode *parser_infer_stmt(Parser *p) {
    int line = p->cur.line;
    p->uses_torch = 1;
    parser_advance(p); /* consume contextual 'infer' */
    parser_consume(p, TOK_LPAREN, "Expected '(' after 'infer'");
    ASTNode *mhead = NULL, **mtail = &mhead;
    while (!p->had_error && p->cur.type != TOK_RPAREN && p->cur.type != TOK_EOF) {
        ASTNode *mexpr = parser_expr(p);
        *mtail = mexpr;
        if (mexpr) mtail = &(*mtail)->next;
        if (p->cur.type == TOK_COMMA) parser_advance(p);
        else break;
    }
    parser_consume(p, TOK_RPAREN, "Expected ')' after infer model list");
    ASTNode *body = parser_block(p);
    ASTNode *n = arena_alloc(p->arena, sizeof(ASTNode));
    n->type = NODE_INFER;
    n->line = line;
    n->data.infer_stmt.models = mhead;
    n->data.infer_stmt.body = body;
    return n;
}

ASTNode *parser_hook_stmt(Parser *p) {
    int line = p->cur.line;
    p->uses_torch = 1;
    parser_advance(p); /* consume contextual 'hook' */
    int hkind = 0;
    if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "before")) hkind = 0;
    else if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "after")) hkind = 1;
    else if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "grad")) hkind = 2;
    else {
        parser_report_error_code(p, STILL_E_PARSE, "Expected 'before', 'after', or 'grad' after 'hook'");
        return NULL;
    }
    parser_advance(p);

    /* Parse target expression (postfix chain without consuming trailing `(` param list!). */
    ASTNode *target = parser_primary(p);
    int is_wildcard = 0;
    while (!p->had_error) {
        if (p->cur.type == TOK_DOT) {
            parser_advance(p);
            ASTNode *mem = arena_alloc(p->arena, sizeof(ASTNode));
            mem->type = NODE_MEMBER_ACCESS;
            mem->line = p->prev.line;
            mem->data.member_access.object = target;
            mem->data.member_access.member = arena_strdup(p->arena, p->cur.text);
            if (parser_is_ident_like(p->cur.type)) parser_advance(p);
            else parser_consume(p, TOK_IDENTIFIER, "Expected member name in hook target");
            target = mem;
        } else if (p->cur.type == TOK_LBRACKET) {
            Lexer la = *p->lexer;
            Token t1 = lexer_next(&la);
            Token t2 = lexer_next(&la);
            if (t1.type == TOK_STAR && t2.type == TOK_RBRACKET) {
                parser_advance(p); /* '[' */
                parser_advance(p); /* '*' */
                parser_advance(p); /* ']' */
                is_wildcard = 1;
                break;
            }
            parser_advance(p); /* '[' */
            ASTNode *idx_e = parser_expr(p);
            parser_consume(p, TOK_RBRACKET, "Expected ']' in hook target");
            ASTNode *ix = arena_alloc(p->arena, sizeof(ASTNode));
            ix->type = NODE_INDEX;
            ix->line = p->prev.line;
            ix->data.index.object = target;
            ix->data.index.index = idx_e;
            target = ix;
        } else {
            break;
        }
    }

    ASTNode *n = arena_alloc(p->arena, sizeof(ASTNode));
    n->type = NODE_HOOK_STMT;
    n->line = line;
    n->data.hook_stmt.hook_kind = hkind;
    n->data.hook_stmt.target = target;
    n->data.hook_stmt.is_wildcard = is_wildcard;

    parser_consume(p, TOK_LPAREN, "Expected '(' for hook parameter list");
    int pc = 0;
    while (!p->had_error && p->cur.type != TOK_RPAREN && p->cur.type != TOK_EOF) {
        if (pc >= 3) {
            parser_report_error_code(p, STILL_E_ARITY, "hook accepts at most 3 parameters");
            break;
        }
        n->data.hook_stmt.params[pc++] = arena_strdup(p->arena, p->cur.text);
        parser_consume(p, TOK_IDENTIFIER, "Expected hook parameter name");
        if (p->cur.type == TOK_COMMA) parser_advance(p);
        else break;
    }
    n->data.hook_stmt.param_count = pc;
    parser_consume(p, TOK_RPAREN, "Expected ')' after hook parameters");

    int expected_min = is_wildcard ? 2 : 1;
    if (pc < expected_min)
        parser_report_error_code(p, STILL_E_ARITY, "hook has too few parameters");

    int saved_decls = p->decl_count;
    for (int i = 0; i < pc; ++i) {
        ASTNode *pd = arena_alloc(p->arena, sizeof(ASTNode));
        pd->type = NODE_VAR_DECL;
        pd->line = line;
        pd->data.var_decl.name = n->data.hook_stmt.params[i];
        if (is_wildcard && i == 0) {
            pd->data_type = arena_alloc(p->arena, sizeof(Type));
            pd->data_type->kind = TYPE_I64;
        } else {
            pd->data_type = parser_torch_make_type(p, TYPE_TENSOR, NULL);
        }
        if (PARSER_GROW(p, decls, p->decl_count + 1))
            p->decls[p->decl_count++] = (ParserDeclaration){ pd->data.var_decl.name, pd };
    }
    n->data.hook_stmt.body = parser_block(p);
    p->decl_count = saved_decls;
    return n;
}

static ASTNode *parse_model_method(Parser *p, char *model_name, int is_pub, int is_override) {
    int line = p->cur.line;
    int is_kernel = 0;
    int in_attr_list = 0;
    while (!p->had_error && parser_next_attr(p, &in_attr_list)) {
        if (!strcmp(p->cur.text, "kernel")) { is_kernel = 1; parser_advance(p); }
        else { parser_report_error_code(p, STILL_E_TYPE, "unsupported attribute '@%s' on model method", p->cur.text); return NULL; }
    }
    if (p->cur.type == TOK_PUB) { is_pub = 1; parser_advance(p); }
    if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "override")) { is_override = 1; parser_advance(p); }
    if (p->cur.type == TOK_FN) parser_advance(p);

    Type *ret_type = NULL;
    if (parser_is_tensor_type_decl(p)) {
        ret_type = parser_tensor_type(p);
    } else if (parser_is_type_token(p->cur.type)) {
        Token nx = lexer_peek(p->lexer);
        if (nx.type == TOK_IDENTIFIER || nx.type == TOK_STAR || nx.type == TOK_AMP ||
            p->cur.type == TOK_LBRACKET ||
            (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "tensor") && nx.type == TOK_LBRACKET)) {
            ret_type = parser_type(p);
        }
    }

    char *mname = p->cur.text;
    parser_consume(p, TOK_IDENTIFIER, "Expected method name in model body");
    parser_consume(p, TOK_LPAREN, "Expected '(' after model method name");

    ASTNode *args_head = NULL, **args_tail = &args_head;
    while (!p->had_error && p->cur.type != TOK_RPAREN && p->cur.type != TOK_EOF) {
        Type *aty = NULL;
        if (parser_is_tensor_type_decl(p)) {
            aty = parser_tensor_type(p);
        } else if (parser_is_type_token(p->cur.type)) {
            Token nx = lexer_peek(p->lexer);
            if (nx.type == TOK_IDENTIFIER || nx.type == TOK_STAR || nx.type == TOK_AMP ||
                p->cur.type == TOK_LBRACKET) {
                aty = parser_type(p);
            }
        }
        char *aname = p->cur.text;
        parser_consume(p, TOK_IDENTIFIER, "Expected parameter name in model method");
        ASTNode *dexpr = NULL;
        if (p->cur.type == TOK_ASSIGN) {
            parser_advance(p);
            dexpr = parser_expr(p);
        }
        if (!aty) aty = parser_torch_make_type(p, TYPE_TENSOR, NULL);
        ASTNode *arg = arena_alloc(p->arena, sizeof(ASTNode));
        arg->type = NODE_VAR_DECL;
        arg->line = p->prev.line;
        arg->data.var_decl.name = arena_strdup(p->arena, aname);
        arg->data.var_decl.default_expr = dexpr;
        arg->data_type = aty;
        *args_tail = arg;
        args_tail = &arg->next;
        if (p->cur.type == TOK_COMMA) parser_advance(p);
        else break;
    }
    parser_consume(p, TOK_RPAREN, "Expected ')' after model method parameters");
    if (!ret_type) ret_type = parser_torch_make_type(p, TYPE_TENSOR, NULL);

    ASTNode *self_arg = arena_alloc(p->arena, sizeof(ASTNode));
    self_arg->type = NODE_VAR_DECL;
    self_arg->line = line;
    self_arg->data.var_decl.name = arena_strdup(p->arena, "self");
    self_arg->data_type = parser_torch_make_type(p, TYPE_NN_MODULE, model_name);
    self_arg->next = args_head;
    args_head = self_arg;

    char *mangled = parser_qualified_name(p, model_name, "__", mname);
    ASTNode *fn = arena_alloc(p->arena, sizeof(ASTNode));
    fn->type = NODE_FUNC_DECL;
    fn->line = line;
    fn->is_pub = is_pub;
    fn->module_name = p->cur_module;
    fn->data.func.name = mangled;
    fn->data.func.ret_type = ret_type;
    fn->data.func.args = args_head;
    fn->data.func.is_kernel = is_kernel;
    fn->data.func.is_override = is_override;
    fn->data.func.has_receiver = 1;

    int np = 0;
    for (ASTNode *a = args_head; a; a = a->next) np++;
    if (PARSER_GROW(p, fn_sigs, p->fn_sig_count + 1)) {
        p->fn_sigs[p->fn_sig_count] = (ParserSignature){ mangled, ret_type, args_head, fn, np };
        p->fn_sig_count++;
    }

    if (p->declarations_only) {
        parser_defer_body(p, fn);
    } else {
        int saved = p->decl_count;
        for (ASTNode *a = args_head; a; a = a->next) {
            if (PARSER_GROW(p, decls, p->decl_count + 1)) {
                p->decls[p->decl_count].name = a->data.var_decl.name;
                p->decls[p->decl_count++].node = a;
            }
        }
        fn->data.func.body = parser_block(p);
        p->decl_count = saved;
    }
    return fn;
}

void parser_model_decl(Parser *p, ASTNode ***tail, int is_pub) {
    int line = p->cur.line;
    p->uses_torch = 1;
    parser_advance(p); /* consume contextual 'model' */
    char *mname = p->cur.text;
    parser_consume(p, TOK_IDENTIFIER, "Expected model name after 'model'");
    mname = arena_strdup(p->arena, mname);

    ASTNode *params_head = NULL, **params_tail = &params_head;
    int param_count = 0;
    if (p->cur.type == TOK_LPAREN) {
        parser_advance(p);
        while (!p->had_error && p->cur.type != TOK_RPAREN && p->cur.type != TOK_EOF) {
            Type *pty = parser_type(p);
            char *pname = p->cur.text;
            parser_consume(p, TOK_IDENTIFIER, "Expected model parameter name");
            ASTNode *dexpr = NULL;
            if (p->cur.type == TOK_ASSIGN) {
                parser_advance(p);
                dexpr = parser_expr(p);
            }
            ASTNode *param = arena_alloc(p->arena, sizeof(ASTNode));
            param->type = NODE_VAR_DECL;
            param->line = p->prev.line;
            param->data.var_decl.name = arena_strdup(p->arena, pname);
            param->data.var_decl.default_expr = dexpr;
            param->data_type = pty;
            *params_tail = param;
            params_tail = &param->next;
            param_count++;
            if (p->cur.type == TOK_COMMA) parser_advance(p);
            else break;
        }
        parser_consume(p, TOK_RPAREN, "Expected ')' after model parameters");
    }

    char *base_name = NULL;
    ASTNode *base_args = NULL;
    int base_is_builtin = 0;
    char *base_builtin_alias = NULL;
    char *base_builtin_fn = NULL;
    if (p->cur.type == TOK_COLON) {
        parser_advance(p);
        char *b0 = arena_strdup(p->arena, p->cur.text);
        parser_consume(p, TOK_IDENTIFIER, "Expected base model name after ':'");
        if (p->cur.type == TOK_DOT) {
            parser_advance(p);
            base_is_builtin = 1;
            base_builtin_alias = b0;
            base_builtin_fn = arena_strdup(p->arena, p->cur.text);
            parser_consume(p, TOK_IDENTIFIER, "Expected module name after '.' in base model");
            base_name = arena_strdup(p->arena, "__builtin__");
        } else {
            base_name = b0;
        }
        if (p->cur.type == TOK_LPAREN) {
            parser_advance(p);
            ASTNode **btail = &base_args;
            while (!p->had_error && p->cur.type != TOK_RPAREN && p->cur.type != TOK_EOF) {
                ASTNode *arg = NULL;
                if ((parser_is_ident_like(p->cur.type) || p->cur.type == TOK_BATCH) &&
                    lexer_peek(p->lexer).type == TOK_COLON) {
                    char *label = arena_strdup(p->arena, p->cur.text);
                    parser_advance(p);
                    parser_advance(p);
                    arg = parser_expr(p);
                    if (arg) { arg->has_arg_label = 1; arg->arg_label = label; }
                } else {
                    arg = parser_expr(p);
                }
                *btail = arg;
                if (arg) btail = &(*btail)->next;
                if (p->cur.type == TOK_COMMA) parser_advance(p);
                else break;
            }
            parser_consume(p, TOK_RPAREN, "Expected ')' after base model arguments");
        }
    }

    if (PARSER_GROW(p, model_names, p->model_count + 1)) {
        p->model_names[p->model_count++] = mname;
    }

    Type *mod_type = parser_torch_make_type(p, TYPE_NN_MODULE, mname);
    char *ctor_name = parser_qualified_name(p, mname, "__", "new");
    ASTNode *ctor_sig = arena_alloc(p->arena, sizeof(ASTNode));
    ctor_sig->type = NODE_FUNC_DECL;
    ctor_sig->line = line;
    ctor_sig->data.func.name = ctor_name;
    ctor_sig->data.func.ret_type = mod_type;
    ctor_sig->data.func.args = params_head;
    if (PARSER_GROW(p, fn_sigs, p->fn_sig_count + 1)) {
        p->fn_sigs[p->fn_sig_count] = (ParserSignature){ ctor_name, mod_type, params_head, ctor_sig, param_count };
        p->fn_sig_count++;
    }

    int saved_decls = p->decl_count;
    for (ASTNode *pr = params_head; pr; pr = pr->next) {
        if (PARSER_GROW(p, decls, p->decl_count + 1)) {
            p->decls[p->decl_count].name = pr->data.var_decl.name;
            p->decls[p->decl_count++].node = pr;
        }
    }
    if (base_name && !base_is_builtin) {
        ASTNode *bd = parser_find_model_decl(p, base_name);
        if (bd) {
            for (ASTNode *bf = bd->data.model_decl.fields; bf; bf = bf->next) {
                if (PARSER_GROW(p, decls, p->decl_count + 1))
                    p->decls[p->decl_count++] = (ParserDeclaration){ bf->data.var_decl.name, bf };
            }
        }
    }

    parser_consume(p, TOK_LBRACE, "Expected '{' to open model body");
    ASTNode *fields_head = NULL, **fields_tail = &fields_head;
    ASTNode *methods_head = NULL, **methods_tail = &methods_head;
    while (!p->had_error && p->cur.type != TOK_RBRACE && p->cur.type != TOK_EOF) {
        int m_pub = is_pub;
        int is_override = 0;
        if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "override")) {
            is_override = 1;
            parser_advance(p);
        }
        int fkind = 0;
        if (p->cur.type == TOK_IDENTIFIER &&
            (!strcmp(p->cur.text, "param") || !strcmp(p->cur.text, "buffer") || !strcmp(p->cur.text, "cache"))) {
            Lexer la = *p->lexer;
            Token n1 = lexer_next(&la);
            Token n2 = lexer_next(&la);
            if (parser_is_ident_like(n1.type) && n2.type == TOK_ASSIGN) {
                fkind = !strcmp(p->cur.text, "param") ? 1 : (!strcmp(p->cur.text, "buffer") ? 2 : 3);
                parser_advance(p);
            }
        }
        if (fkind || (parser_is_ident_like(p->cur.type) && lexer_peek(p->lexer).type == TOK_ASSIGN)) {
            char *fname = arena_strdup(p->arena, p->cur.text);
            int fline = p->cur.line;
            parser_advance(p);
            parser_advance(p); /* '=' */
            ASTNode *init = NULL;
            Type *elem_type = NULL;
            /* Check `blocks = [for i in lo..hi: expr];` */
            if (!fkind && p->cur.type == TOK_LBRACKET && lexer_peek(p->lexer).type == TOK_FOR) {
                fkind = 5;
                parser_advance(p); /* '[' */
                parser_advance(p); /* 'for' */
                char *ivar = arena_strdup(p->arena, p->cur.text);
                parser_consume(p, TOK_IDENTIFIER, "Expected comprehension loop variable");
                parser_consume(p, TOK_IN, "Expected 'in' in model list comprehension");
                ASTNode *lo_e = NULL, *hi_e = NULL;
                ASTNode *rng = parser_expr(p);
                if (rng && rng->type == NODE_RANGE) {
                    lo_e = rng->data.range.left;
                    hi_e = rng->data.range.right;
                } else {
                    parser_report_error_code(p, STILL_E_PARSE, "Expected range 'lo..hi' in model list comprehension");
                }
                parser_consume(p, TOK_COLON, "Expected ':' in model list comprehension");
                int comp_decls = p->decl_count;
                ASTNode *ivd = arena_alloc(p->arena, sizeof(ASTNode));
                ivd->type = NODE_VAR_DECL;
                ivd->data.var_decl.name = ivar;
                ivd->data_type = arena_alloc(p->arena, sizeof(Type));
                ivd->data_type->kind = TYPE_I64;
                if (PARSER_GROW(p, decls, p->decl_count + 1))
                    p->decls[p->decl_count++] = (ParserDeclaration){ ivar, ivd };
                ASTNode *elem_e = parser_expr(p);
                elem_type = elem_e ? parser_deduce_node_type(p, elem_e) : NULL;
                p->decl_count = comp_decls;
                parser_consume(p, TOK_RBRACKET, "Expected ']' after model list comprehension");
                init = arena_alloc(p->arena, sizeof(ASTNode));
                init->type = NODE_MODEL_LIST_COMP;
                init->line = fline;
                init->data.model_list_comp.var_name = ivar;
                init->data.model_list_comp.lo_expr = lo_e;
                init->data.model_list_comp.hi_expr = hi_e;
                init->data.model_list_comp.elem_expr = elem_e;
            } else if (!fkind && p->cur.type == TOK_LBRACE) {
                /* ModuleDict: `heads = { cls: nn.Linear(...), box: nn.Linear(...) };` */
                fkind = 6;
                parser_advance(p); /* '{' */
                init = arena_alloc(p->arena, sizeof(ASTNode));
                init->type = NODE_STRUCT_LITERAL;
                init->line = fline;
                StructInitItem **itail = &init->data.struct_lit.items;
                while (!p->had_error && p->cur.type != TOK_RBRACE && p->cur.type != TOK_EOF) {
                    char *kname = arena_strdup(p->arena, p->cur.text);
                    if (parser_is_ident_like(p->cur.type)) parser_advance(p);
                    else parser_consume(p, TOK_IDENTIFIER, "Expected key name in model dict");
                    parser_consume(p, TOK_COLON, "Expected ':' after model dict key");
                    ASTNode *val_e = parser_expr(p);
                    StructInitItem *it = arena_alloc(p->arena, sizeof(*it));
                    it->field_name = kname;
                    it->value = val_e;
                    *itail = it;
                    itail = &it->next;
                    if (p->cur.type == TOK_COMMA) parser_advance(p);
                    else break;
                }
                parser_consume(p, TOK_RBRACE, "Expected '}' after model dict");
            } else {
                init = parser_expr(p);
                if (!fkind && init && init->type == NODE_STRUCT_LITERAL) fkind = 4; /* Sequential list `[a, b, c]` */
            }
            parser_consume(p, TOK_SEMICOLON, "Expected ';' after model field initializer");
            Type *ft = (fkind >= 1 && fkind <= 3) ? parser_torch_make_type(p, TYPE_TENSOR, NULL)
                     : (fkind >= 4) ? parser_torch_make_type(p, TYPE_NN_MODULE, NULL)
                     : (init ? parser_deduce_node_type(p, init) : NULL);
            if (!ft) ft = parser_torch_make_type(p, TYPE_NN_MODULE, NULL);
            ASTNode *f = arena_alloc(p->arena, sizeof(ASTNode));
            f->type = NODE_VAR_DECL;
            f->line = fline;
            f->data.var_decl.name = fname;
            f->data.var_decl.init = init;
            f->data.var_decl.model_field_kind = fkind;
            f->data.var_decl.is_override = is_override;
            f->data.var_decl.model_elem_type = elem_type;
            f->data_type = ft;
            *fields_tail = f;
            fields_tail = &f->next;
            if (PARSER_GROW(p, decls, p->decl_count + 1)) {
                p->decls[p->decl_count].name = fname;
                p->decls[p->decl_count++].node = f;
            }
        } else {
            ASTNode *m = parse_model_method(p, mname, m_pub, is_override);
            if (m) {
                *methods_tail = m;
                methods_tail = &m->next;
            }
        }
    }
    parser_consume(p, TOK_RBRACE, "Expected '}' to close model body");
    p->decl_count = saved_decls;

    ASTNode *decl = arena_alloc(p->arena, sizeof(ASTNode));
    decl->type = NODE_MODEL_DECL;
    decl->line = line;
    decl->is_pub = is_pub;
    decl->module_name = p->cur_module;
    decl->data.model_decl.name = mname;
    decl->data.model_decl.params = params_head;
    decl->data.model_decl.fields = fields_head;
    decl->data.model_decl.methods = methods_head;
    decl->data.model_decl.base_name = base_name;
    decl->data.model_decl.base_args = base_args;
    decl->data.model_decl.base_is_builtin = base_is_builtin;
    decl->data.model_decl.base_builtin_alias = base_builtin_alias;
    decl->data.model_decl.base_builtin_fn = base_builtin_fn;
    **tail = decl;
    *tail = &decl->next;
}
