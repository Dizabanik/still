#include "internal.h"

/* Parse declaration headers once, then bodies with every signature available.
 * Generic impl bodies are parsed with their concrete type bindings. */
void *parser_save_input(Parser *p) {
    ParserBody *input = arena_alloc(p->arena, sizeof(*input));
    input->lexer = *p->lexer;
    input->current = p->cur;
    input->previous = p->prev;
    input->module = p->cur_module;
    return input;
}

void parser_defer_body(Parser *p, ASTNode *function) {
    ParserBody *body = parser_save_input(p);
    body->parameters = p->type_parameters;
    body->concretes = p->type_bindings;
    body->parameter_count = p->type_parameter_count;
    body->generic_struct = p->generic_self;
    body->instance_struct = p->concrete_self;
    function->data.func.body_tokens = body;
    if (function->data.func.is_spec_fn && p->cur.type == TOK_ASSIGN) {
        parser_advance(p);
        const char *src = p->lexer->src;
        size_t len = p->lexer->len;
        size_t start = p->cur.pos;
        size_t end = start;
        int pd = 0, bd = 0;
        while (!p->had_error && p->cur.type != TOK_EOF) {
            if (p->cur.type == TOK_SEMICOLON && pd == 0 && bd == 0) {
                end = p->cur.pos;
                break;
            }
            if (p->cur.type == TOK_LPAREN) pd++;
            else if (p->cur.type == TOK_RPAREN && pd > 0) pd--;
            else if (p->cur.type == TOK_LBRACKET) bd++;
            else if (p->cur.type == TOK_RBRACKET && bd > 0) bd--;
            parser_advance(p);
        }
        if (end >= start && end <= len) {
            while (start < end && (src[start] == ' ' || src[start] == '\t' || src[start] == '\r' || src[start] == '\n')) start++;
            while (end > start && (src[end - 1] == ' ' || src[end - 1] == '\t' || src[end - 1] == '\r' || src[end - 1] == '\n')) end--;
            char *raw = arena_alloc(p->arena, (end - start) + 1);
            if (end > start) memcpy(raw, src + start, end - start);
            raw[end - start] = '\0';
            function->data.func.spec_body_expr = raw;
        }
        parser_consume(p, TOK_SEMICOLON, "Expected ';' after expression-body spec fn");
        return;
    }
    if (p->cur.type!=TOK_LBRACE) { parser_report_error(p,"Expected '{' before function body"); return; }
    unsigned depth=0;
    do {
        if (p->cur.type==TOK_LBRACE) ++depth;
        else if (p->cur.type==TOK_RBRACE) --depth;
        parser_advance(p);
    } while (depth && !p->had_error && p->cur.type!=TOK_EOF);
    if (depth && !p->had_error) parser_report_error(p,"Expected '}' to close function body");
}

typedef struct {
    Lexer *lexer;
    Token current, previous;
    const char *module, *generic_self;
    char *concrete_self;
    char **parameters;
    Type **bindings;
    int count, decl_count;
} ReplayState;

static ReplayState begin_replay(Parser *p, ParserBody *input, Lexer *lexer) {
    ReplayState saved = {p->lexer, p->cur, p->prev, p->cur_module, p->generic_self,
        p->concrete_self, p->type_parameters, p->type_bindings, p->type_parameter_count, p->decl_count};
    *lexer = input->lexer;
    p->lexer = lexer;
    p->cur = input->current;
    p->prev = input->previous;
    p->cur_module = input->module;
    return saved;
}

static void end_replay(Parser *p, ReplayState saved) {
    p->lexer = saved.lexer;
    p->cur = saved.current;
    p->prev = saved.previous;
    p->cur_module = saved.module;
    p->generic_self = saved.generic_self;
    p->concrete_self = saved.concrete_self;
    p->type_parameters = saved.parameters;
    p->type_bindings = saved.bindings;
    p->type_parameter_count = saved.count;
    p->decl_count = saved.decl_count;
}

void parser_read_impl_members(Parser *p, char *name, ASTNode ***tail) {
    parser_consume(p, TOK_LBRACE, "Expected '{' for impl");
    while (!p->had_error && p->cur.type != TOK_RBRACE && p->cur.type != TOK_EOF) {
        int is_pub = p->cur.type == TOK_PUB;
        if (is_pub) parser_advance(p);
        if (p->cur.type == TOK_ALIAS) {
            parser_advance(p);
            ASTNode *binding = arena_alloc(p->arena, sizeof(*binding));
            binding->type = NODE_ALIAS;
            binding->data.alias.name = p->cur.text;
            parser_consume(p, TOK_IDENTIFIER, "Expected associated type name");
            if (!p->reading_interface) {
                parser_consume(p, TOK_ASSIGN, "Expected '=' after associated type name");
                binding->data_type = parser_type(p);
            }
            parser_consume(p, TOK_SEMICOLON, "Expected ';' after associated type");
            **tail = binding;
            *tail = &binding->next;
        } else if (p->cur.type == TOK_CONST && !p->reading_interface)
            parser_const_decl(p, tail, name, is_pub);
        else
            parser_function(p, tail, name, is_pub);
    }
    parser_consume(p, TOK_RBRACE, "Expected '}' after impl members");
}

void parser_replay_impl(Parser *p, ASTNode *template, const char *generic_name, char *instance, Type **arguments) {
    Lexer lexer;
    ReplayState saved = begin_replay(p, template->data.impl.member_tokens, &lexer);
    int declaration_pass = p->declarations_only;
    p->declarations_only = 1;
    p->generic_self = generic_name;
    p->concrete_self = instance;
    p->type_parameters = template->data.impl.type_params;
    p->type_bindings = arguments;
    p->type_parameter_count = template->data.impl.type_param_count;

    ASTNode *block = arena_alloc(p->arena, sizeof(*block));
    *block = *template;
    block->data.impl.struct_name = instance;
    block->data.impl.methods = NULL;
    block->data.impl.type_param_count = 0;
    ASTNode **tail = &block->data.impl.methods;
    ASTNode *previous_impl = p->active_impl;
    p->active_impl = block;
    parser_read_impl_members(p, instance, &tail);
    p->active_impl = previous_impl;
    **p->prog_tail = block;
    *p->prog_tail = &block->next;
    parser_impl_contract(p, block);

    p->declarations_only = declaration_pass;
    end_replay(p, saved);
}

ASTNode *parser_instantiate_function(Parser *p, ASTNode *function, Type **bindings) {
    ParserBody *original = function->data.func.body_tokens;
    Lexer lexer;
    ReplayState saved = begin_replay(p, original, &lexer);
    int parameters = function->data.func.type_param_count;
    Type **arguments = arena_alloc(p->arena, parameters * sizeof(*arguments));
    memcpy(arguments, bindings, parameters * sizeof(*arguments));
    p->type_parameters = function->data.func.type_params;
    p->type_bindings = arguments;
    p->type_parameter_count = parameters;
    p->generic_self = NULL;
    p->concrete_self = NULL;

    ASTNode *instance = arena_alloc(p->arena, sizeof(*instance));
    *instance = *function;
    instance->next = NULL;
    instance->is_pub = function->is_pub;
    instance->data.func.name = parser_instance_name(p, function->data.func.name, arguments, parameters);
    instance->data.func.type_param_count = 0;
    instance->data.func.ret_type = parser_specialize_type(p, function->data.func.ret_type);
    instance->data.func.args = NULL;
    ASTNode **tail = &instance->data.func.args;
    int count = 0;
    for (ASTNode *arg = function->data.func.args; arg && !p->had_error; arg = arg->next) {
        ASTNode *copy = arena_alloc(p->arena, sizeof(*copy));
        *copy = *arg;
        copy->next = NULL;
        copy->data_type = parser_specialize_type(p, arg->data_type);
        *tail = copy;
        tail = &copy->next;
        ++count;
    }
    ParserBody *body = arena_alloc(p->arena, sizeof(*body));
    *body = *original;
    body->concretes = arguments;
    instance->data.func.body_tokens = body;
    PARSER_GROW(p, function_instances, p->function_instance_count + 1);
    p->function_instances[p->function_instance_count++] = (ParserFunctionInstance){function, instance, arguments};
    PARSER_GROW(p, fn_sigs, p->fn_sig_count + 1);
    p->fn_sigs[p->fn_sig_count++] = (ParserSignature){instance->data.func.name, instance->data.func.ret_type,
        instance->data.func.args, instance, count};
    **p->prog_tail = instance;
    *p->prog_tail = &instance->next;
    end_replay(p, saved);
    return instance;
}

ASTNode *parser_read_field_default(Parser *p, void *saved_input) {
    Lexer lexer;
    ReplayState saved = begin_replay(p, saved_input, &lexer);
    ASTNode *value = parser_expr(p);
    end_replay(p, saved);
    return value;
}

void parser_materialize_body(Parser *p, ASTNode *function) {
    ParserBody *body = function->data.func.body_tokens;
    if (function->data.func.body || !body || p->had_error) return;
    Lexer lexer;
    ReplayState saved = begin_replay(p, body, &lexer);
    p->type_parameters = body->parameters;
    p->type_bindings = body->concretes;
    p->type_parameter_count = body->parameter_count;
    p->generic_self = body->generic_struct;
    p->concrete_self = body->instance_struct;
    for (ASTNode *arg = function->data.func.args; arg; arg = arg->next) {
        PARSER_GROW(p, decls, p->decl_count + 1);
        p->decls[p->decl_count++] = (ParserDeclaration){arg->data.var_decl.name, arg};
    }
    if (function->data.func.spec_body_expr) return;
    function->data.func.body = parser_block(p);
    end_replay(p, saved);
}

void parser_materialize_program(Parser *p, ASTNode *program) {
    for (ASTNode *node = program->next; node && !p->had_error; node = node->next) {
        if (node->type == NODE_STRUCT_DECL) parser_require_lifecycle(p, node->data.struct_decl.name);
        else if (node->type == NODE_FUNC_DECL) parser_materialize_body(p, node);
        else if (node->type == NODE_IMPL_BLOCK) {
            for (ASTNode *method = node->data.impl.methods; method && !p->had_error; method = method->next)
                if (method->type == NODE_FUNC_DECL) parser_materialize_body(p, method);
        } else if (node->type == NODE_MODEL_DECL) {
            int saved = p->decl_count;
            int has_training = 0;
            for (ASTNode *pr = node->data.model_decl.params; pr; pr = pr->next) {
                if (pr->data.var_decl.name && !strcmp(pr->data.var_decl.name, "training")) has_training = 1;
                PARSER_GROW(p, decls, p->decl_count + 1);
                p->decls[p->decl_count++] = (ParserDeclaration){pr->data.var_decl.name, pr};
            }
            /* Inherit fields from base model chain (derived fields override in order). */
            ASTNode *chain[16];
            int chain_n = 0;
            const char *cur_base = node->data.model_decl.base_name;
            while (cur_base && chain_n < 16) {
                ASTNode *bd = parser_find_model_decl(p, cur_base);
                if (!bd) break;
                chain[chain_n++] = bd;
                cur_base = bd->data.model_decl.base_name;
            }
            for (int ci = chain_n - 1; ci >= 0; --ci) {
                for (ASTNode *f = chain[ci]->data.model_decl.fields; f; f = f->next) {
                    if (f->data.var_decl.name && !strcmp(f->data.var_decl.name, "training")) has_training = 1;
                    PARSER_GROW(p, decls, p->decl_count + 1);
                    p->decls[p->decl_count++] = (ParserDeclaration){f->data.var_decl.name, f};
                }
            }
            for (ASTNode *f = node->data.model_decl.fields; f; f = f->next) {
                if (f->data.var_decl.name && !strcmp(f->data.var_decl.name, "training")) has_training = 1;
                PARSER_GROW(p, decls, p->decl_count + 1);
                p->decls[p->decl_count++] = (ParserDeclaration){f->data.var_decl.name, f};
            }
            if (node->data.model_decl.base_name) {
                ASTNode *sup = arena_alloc(p->arena, sizeof(*sup));
                sup->type = NODE_VAR_DECL;
                sup->line = node->line;
                sup->data.var_decl.name = arena_strdup(p->arena, "super");
                sup->data_type = parser_torch_make_type(
                    p, TYPE_NN_MODULE,
                    node->data.model_decl.base_is_builtin ? "__builtin__" : node->data.model_decl.base_name);
                PARSER_GROW(p, decls, p->decl_count + 1);
                p->decls[p->decl_count++] = (ParserDeclaration){sup->data.var_decl.name, sup};
            }
            if (!has_training) {
                ASTNode *tr = arena_alloc(p->arena, sizeof(*tr));
                tr->type = NODE_VAR_DECL;
                tr->line = node->line;
                tr->data.var_decl.name = arena_strdup(p->arena, "training");
                tr->data_type = arena_alloc(p->arena, sizeof(Type));
                tr->data_type->kind = TYPE_BOOL;
                PARSER_GROW(p, decls, p->decl_count + 1);
                p->decls[p->decl_count++] = (ParserDeclaration){tr->data.var_decl.name, tr};
            }
            for (ASTNode *method = node->data.model_decl.methods; method && !p->had_error; method = method->next)
                if (method->type == NODE_FUNC_DECL) parser_materialize_body(p, method);
            p->decl_count = saved;
        }
    }
}
