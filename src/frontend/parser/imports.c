#include "internal.h"
#include "still/driver.h"

static int same_name(const char *left, const char *right) {
    return left && right && !strcmp(left, right);
}

static const char *declaration_name(const ASTNode *node) {
    switch (node->type) {
    case NODE_FUNC_DECL: return node->data.func.name;
    case NODE_EXTERN_FN: return node->data.extern_fn.name;
    case NODE_STRUCT_DECL: return node->data.struct_decl.name;
    case NODE_ENUM_DECL: return node->data.enum_decl.name;
    case NODE_CONST_DECL:
    case NODE_VAR_DECL: return node->data.var_decl.name;
    case NODE_ALIAS: return node->data.alias.name;
    default: return NULL;
    }
}

static int module_exports(Parser *p, const char *module, const char *name) {
    for (ASTNode *node = p->program->next; node; node = node->next) {
        if (node->is_pub && same_name(node->module_name, module) &&
            same_name(declaration_name(node), name)) return 1;
    }
    for (int i = 0; i < p->generic_struct_count; ++i) {
        ASTNode *node = p->generic_structs[i].node;
        if (node->is_pub && same_name(node->module_name, module) &&
            same_name(node->data.struct_decl.name, name)) return 1;
    }
    for (int i = 0; i < p->generic_enum_count; ++i) {
        ASTNode *node = p->generic_enums[i].node;
        if (node && node->is_pub && same_name(node->module_name, module) &&
            same_name(node->data.enum_decl.name, name)) return 1;
    }
    for (int i = 0; i < p->generic_function_count; ++i) {
        ASTNode *node = p->generic_functions[i];
        if (node->is_pub && same_name(node->module_name, module) &&
            same_name(node->data.func.name, name)) return 1;
    }
    return 0;
}

static char *parse_alias(Parser *p) {
    if (!parser_keyword(p, "as")) return NULL;
    parser_advance(p);
    char *alias = p->cur.text;
    parser_consume(p, TOK_IDENTIFIER, "Expected identifier after 'as'");
    return alias;
}

static void bind_import(Parser *p, const char *owner, const char *module,
                        const char *member, const char *alias) {
    const char *local = alias ? alias : (member ? member : module);
    for (int i = 0; i < p->imports_count; ++i) {
        ParserImport *old = &p->imports[i];
        if (!same_name(owner, old->owner) || !same_name(local, old->local)) continue;
        if (!strcmp(old->module, module) && ((!old->member && !member) || same_name(old->member, member)))
            return;
        parser_report_error_code(p, STILL_E_SCOPE, "conflicting import binding '%s'", local);
        return;
    }
    if (!PARSER_GROW(p, imports, p->imports_count + 1)) return;
    p->imports[p->imports_count++] = (ParserImport){
        .owner = owner, .module = module, .local = local, .member = member,
        .opens_module = !member && !alias
    };
}

void parser_bind_file_import(Parser *p, const char *owner, const char *path) {
    bind_import(p, owner, path, NULL, NULL);
}

void parser_module_import(Parser *p, int selective) {
    const char *owner = p->cur_module;
    const char *module = p->cur.text;
    if (!parser_is_ident_like(p->cur.type)) {
        parser_report_error(p, "Expected module name");
        return;
    }
    parser_advance(p);
    while (p->cur.type == TOK_DOT && !p->had_error) {
        parser_advance(p);
        if (!parser_is_ident_like(p->cur.type)) {
            parser_report_error(p, "Expected module segment after '.'");
            return;
        }
        module = parser_qualified_name(p, module, ".", p->cur.text);
        parser_advance(p);
    }
    if (!driver_is_builtin_module(module)) {
        parser_report_error_code(p, STILL_E_SCOPE, "unknown module '%s'", module);
        return;
    }
    if (selective) {
        parser_consume(p, TOK_IMPORT, "Expected 'import' after module name");
        do {
            if (!parser_is_ident_like(p->cur.type)) {
                parser_report_error(p, "Expected a public member to import");
                return;
            }
            const char *member = p->cur.text;
            if (!module_exports(p, module, member)) {
                parser_report_error_code(p, STILL_E_SCOPE, "module '%s' has no public member '%s'",
                                         module, member);
                return;
            }
            parser_advance(p);
            char *alias = parse_alias(p);
            bind_import(p, owner, module, member, alias);
            if (p->cur.type != TOK_COMMA || p->had_error) break;
            parser_advance(p);
        } while (!p->had_error);
    } else {
        char *alias = parse_alias(p);
        bind_import(p, owner, module, NULL, alias);
    }
    parser_consume(p, TOK_SEMICOLON, "Expected ';' after import");
}

/* Probe a qualified name without consuming ordinary field accesses. */
static int match_qualifier(Token token, Lexer *look, const char *qualified) {
    for (const char *segment = qualified; ; ) {
        const char *dot = strchr(segment, '.');
        size_t length = dot ? (size_t)(dot - segment) : strlen(segment);
        if (!parser_is_ident_like(token.type) || strlen(token.text) != length ||
            strncmp(token.text, segment, length)) return 0;
        if (lexer_next(look).type != TOK_DOT) return 0;
        if (!dot) return 1;
        token = lexer_next(look);
        segment = dot + 1;
    }
}

const char *parser_import_reference(Parser *p, Token *token, Lexer *lexer, int report) {
    if (!parser_is_ident_like(token->type) || !p->imports_count) return NULL;
    for (int i = 0; i < p->imports_count; ++i) {
        const ParserImport *binding = &p->imports[i];
        if (!same_name(binding->owner, p->cur_module)) continue;
        if (binding->member) {
            if (strcmp(binding->local, token->text)) continue;
            token->text = (char *)binding->member;
            token->type = TOK_IDENTIFIER;
            return binding->module;
        }
        Lexer look = *lexer;
        if (!match_qualifier(*token, &look, binding->local)) continue;
        Token member = lexer_next(&look);
        int builtin = 0;
        if (parser_is_ident_like(member.type) && !strcmp(binding->module, "std.vec")) {
            if (!strcmp(member.text, "new")) { member.text = "vec_new"; builtin = 1; }
            else if (!strcmp(member.text, "with_capacity")) { member.text = "vec_with_capacity"; builtin = 1; }
        }
        if (parser_is_ident_like(member.type) && !builtin &&
            !module_exports(p, binding->module, member.text)) {
            const char *prefix = !strcmp(binding->module, "std.algo") ? "std_algo" :
                                 !strcmp(binding->module, "std.vec") ? "std_vec" : NULL;
            if (prefix) {
                char *candidate = parser_qualified_name(p, prefix, "_", member.text);
                if (module_exports(p, binding->module, candidate)) member.text = candidate;
            }
        }
        if (binding->opens_module && member.type == TOK_IDENTIFIER &&
            ((!strcmp(binding->module, "std.process") &&
              (!strcmp(member.text, "arg_at") || !strcmp(member.text, "arg_count") ||
               !strcmp(member.text, "exit"))) ||
             (!strcmp(binding->module, "std.io") &&
              (!strcmp(member.text, "puts") || !strcmp(member.text, "eputs")))))
            return NULL;
        if (!builtin && (!parser_is_ident_like(member.type) ||
                         !module_exports(p, binding->module, member.text))) {
            if (report)
                parser_report_error_code(p, STILL_E_SCOPE, "module '%s' has no public member '%s'",
                                         binding->module, member.text ? member.text : "");
            return NULL;
        }
        token->text = member.text;
        token->type = TOK_IDENTIFIER;
        *lexer = look;
        return builtin ? NULL : binding->module;
    }
    return NULL;
}

static int reaches_open_module(Parser *p, const char *owner, const char *target,
                               unsigned char *seen) {
    if (same_name(owner, target)) return 1;
    for (int i = 0; i < p->imports_count; ++i) {
        const ParserImport *binding = &p->imports[i];
        if (seen[i] || !binding->opens_module || !same_name(owner, binding->owner)) continue;
        seen[i] = 1;
        if (reaches_open_module(p, binding->module, target, seen)) return 1;
    }
    return 0;
}

void parser_check_unqualified_import(Parser *p, const char *name) {
    const char *restricted = NULL;
    for (int i = 0; i < p->imports_count; ++i) {
        const ParserImport *binding = &p->imports[i];
        if (binding->module[0] == '/' || !module_exports(p, binding->module, name)) continue;
        unsigned char *seen = calloc((size_t)p->imports_count, 1);
        if (!seen) {
            parser_report_error(p, "out of memory resolving import");
            return;
        }
        int visible = reaches_open_module(p, p->cur_module, binding->module, seen);
        free(seen);
        if (visible) return;
        restricted = binding->module;
    }
    if (!restricted) return;
    for (ASTNode *node = p->program->next; node; node = node->next)
        if (same_name(node->module_name, p->cur_module) && same_name(declaration_name(node), name))
            return;
    for (int i = 0; i < p->generic_function_count; ++i) {
        ASTNode *function = p->generic_functions[i];
        if (same_name(function->module_name, p->cur_module) &&
            same_name(function->data.func.name, name)) return;
    }
    parser_report_error_code(p, STILL_E_SCOPE, "'%s' needs a qualified or selective import from '%s'",
                             name, restricted);
}
