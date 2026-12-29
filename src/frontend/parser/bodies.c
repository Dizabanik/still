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
    body->value_parameters = p->value_parameters;
    body->generic_struct = p->generic_self;
    body->instance_struct = p->concrete_self;
    function->data.func.body_tokens = body;
    if (function->data.func.is_math_fn && p->cur.type == TOK_ASSIGN) {
        int pd = 0, bd = 0, cd = 0;
        while (!p->had_error && p->cur.type != TOK_EOF) {
            if (p->cur.type == TOK_SEMICOLON && pd == 0 && bd == 0 && cd == 0) {
                parser_advance(p);
                return;
            }
            if (p->cur.type == TOK_LPAREN) pd++;
            else if (p->cur.type == TOK_RPAREN && pd > 0) pd--;
            else if (p->cur.type == TOK_LBRACKET) bd++;
            else if (p->cur.type == TOK_RBRACKET && bd > 0) bd--;
            else if (p->cur.type == TOK_LBRACE) cd++;
            else if (p->cur.type == TOK_RBRACE && cd > 0) cd--;
            parser_advance(p);
        }
        if (!p->had_error) parser_report_error(p, "Expected ';' after expression-body math fn");
        return;
    }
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
    unsigned value_parameters, specialization_depth;
} ReplayState;

static ReplayState begin_replay(Parser *p, ParserBody *input, Lexer *lexer) {
    ReplayState saved = {p->lexer, p->cur, p->prev, p->cur_module, p->generic_self,
        p->concrete_self, p->type_parameters, p->type_bindings, p->type_parameter_count, p->decl_count, p->value_parameters, p->specialization_depth};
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
    p->value_parameters = saved.value_parameters;
    p->specialization_depth = saved.specialization_depth;
}

void parser_read_impl_members(Parser *p, char *name, ASTNode ***tail) {
    parser_consume(p, TOK_LBRACE, "Expected '{' for impl");
    while (!p->had_error && p->cur.type != TOK_RBRACE && p->cur.type != TOK_EOF) {
        int is_pub = p->cur.type == TOK_PUB;
        if (is_pub) parser_advance(p);
        if (p->reading_interface && p->cur.type == TOK_CONST) {
            parser_advance(p);
            Type *type = parser_type(p);
            if (type->kind != TYPE_U64 || type->refinement_name)
                parser_report_error_code(p, STILL_E_TYPE, "interface constants must have type u64");
            ASTNode *member = arena_alloc(p->arena, sizeof(*member));
            member->type = NODE_CONST_DECL;
            member->data_type = type;
            member->data.var_decl.name = p->cur.text;
            member->data.var_decl.is_const = 1;
            parser_consume(p, TOK_IDENTIFIER, "Expected interface constant name");
            parser_consume(p, TOK_SEMICOLON, "Expected ';' after interface constant");
            **tail = member;
            *tail = &member->next;
        } else if (p->cur.type == TOK_ALIAS) {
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
    p->value_parameters = template->data.impl.value_parameters;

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
    p->value_parameters = function->data.func.value_parameters;
    p->generic_self = NULL;
    p->concrete_self = NULL;

    ASTNode *instance = arena_alloc(p->arena, sizeof(*instance));
    *instance = *function;
    instance->next = NULL;
    instance->is_pub = function->is_pub;
    instance->data.func.name = parser_instance_name(p, function->data.func.name, arguments, parameters);
    instance->data.func.type_param_count = 0;
    if (!parser_check_value_constraints(p, function->data.func.value_constraints, instance->data.func.name)) {
        end_replay(p, saved);
        return NULL;
    }
    instance->data.func.requires_expr = parser_specialize_contract(p, function->data.func.requires_expr);
    instance->data.func.ensures_expr = parser_specialize_contract(p, function->data.func.ensures_expr);
    instance->data.func.ensures_ok_expr = parser_specialize_contract(p, function->data.func.ensures_ok_expr);
    instance->data.func.ensures_err_expr = parser_specialize_contract(p, function->data.func.ensures_err_expr);
    instance->data.func.decreases_expr = parser_specialize_contract(p, function->data.func.decreases_expr);
    instance->data.func.spec_body_expr = parser_specialize_contract(p, function->data.func.spec_body_expr);
    instance->data.func.ret_type = parser_specialize_type(p, function->data.func.ret_type);
    instance->data.func.args = NULL;
    ASTNode **tail = &instance->data.func.args;
    int count = 0;
    int orig_idx = 0;
    uint32_t erased_mask = 0u;
    ParserBody *body = arena_alloc(p->arena, sizeof(*body));
    *body = *original;
    body->concretes = arguments;
    body->specialization_depth = p->specialization_depth;
    body->fn_subst_count = 0;
    body->lambda_subst_count = 0;
    Type *wrapped_fn_types[8] = {0};
    int has_wrapped_fn_type = 0;
    for (ASTNode *arg = function->data.func.args; arg && !p->had_error; arg = arg->next, ++orig_idx) {
        Type *spec_ty = parser_specialize_type(p, arg->data_type);
        int fn_prewrapped = 0;
        if (spec_ty && spec_ty->kind == TYPE_CALLBACK && spec_ty->name &&
            arg->data_type && arg->data_type->kind == TYPE_STRUCT && arg->data_type->name &&
            parser_type_parameter_index(p, arg->data_type->name) >= 0) {
            int tp_idx = parser_type_parameter_index(p, arg->data_type->name);
            int req_kind = -1;
            int has_eff = 0;
            unsigned eff_mask = 0;
            for (TypeRequirement *rq = function->data.func.requirements; rq; rq = rq->next) {
                if (rq->is_lambda_bound && rq->parameter == tp_idx) {
                    if (rq->lambda_kind > req_kind) req_kind = rq->lambda_kind;
                    if (rq->lambda_has_effects) {
                        if (!has_eff) { has_eff = 1; eff_mask = rq->lambda_effect_mask; }
                        else eff_mask &= rq->lambda_effect_mask;
                    }
                }
            }
            if (req_kind == 2 || has_eff) {
                int wline = arg->line ? arg->line : function->line;
                ASTNode *fn_lsd = parser_make_fn_lambda_wrapper(p, spec_ty->name, req_kind,
                                                                has_eff, eff_mask, wline);
                if (!fn_lsd) {
                    end_replay(p, saved);
                    return NULL;
                }
                Type *wst = arena_alloc(p->arena, sizeof(*wst));
                memset(wst, 0, sizeof(*wst));
                wst->kind = TYPE_STRUCT;
                wst->name = fn_lsd->data.struct_decl.name;
                spec_ty = wst;
                if (tp_idx < 8) {
                    wrapped_fn_types[tp_idx] = wst;
                    has_wrapped_fn_type = 1;
                }
                fn_prewrapped = 1;
            } else {
                if (orig_idx < 32) erased_mask |= (1u << orig_idx);
                if (body->fn_subst_count < 8) {
                    body->fn_substs[body->fn_subst_count].param_name = arg->data.var_decl.name;
                    body->fn_substs[body->fn_subst_count].target_fn_name = spec_ty->name;
                    body->fn_subst_count++;
                }
                continue;
            }
        }
        ASTNode *copy = arena_alloc(p->arena, sizeof(*copy));
        *copy = *arg;
        copy->next = NULL;
        copy->data_type = spec_ty;
        if (spec_ty && spec_ty->kind == TYPE_STRUCT && spec_ty->name &&
            arg->data_type && arg->data_type->kind == TYPE_STRUCT && arg->data_type->name) {
            int tp_idx = parser_type_parameter_index(p, arg->data_type->name);
            ASTNode *lsd = tp_idx >= 0 ? parser_lambda_struct_decl(p, spec_ty->name) : NULL;
            if (lsd) {
                int req_kind = -1;
                int has_eff = 0;
                unsigned eff_mask = 0;
                for (TypeRequirement *rq = function->data.func.requirements; rq; rq = rq->next) {
                    if (rq->is_lambda_bound && rq->parameter == tp_idx) {
                        if (rq->lambda_kind > req_kind) req_kind = rq->lambda_kind;
                        if (rq->lambda_has_effects) {
                            if (!has_eff) { has_eff = 1; eff_mask = rq->lambda_effect_mask; }
                            else eff_mask &= rq->lambda_effect_mask;
                        }
                    }
                }
                if (req_kind >= 0) {
                    int actual_kind = lsd->data.struct_decl.lambda_kind;
                    if (fn_prewrapped || (req_kind == 2 && actual_kind < 2) || has_eff) {
                        const char *wrap = fn_prewrapped
                            ? lsd->data.struct_decl.lambda_call_fn
                            : parser_make_lambda_bound_wrapper(p, lsd, req_kind, has_eff, eff_mask);
                        copy->data.var_decl.access_mode = (req_kind == 2) ? 3 : ((req_kind == 1) ? 2 : 0);
                        if (body->lambda_subst_count < 8 && wrap) {
                            body->lambda_substs[body->lambda_subst_count].param_name = arg->data.var_decl.name;
                            body->lambda_substs[body->lambda_subst_count].struct_name = spec_ty->name;
                            body->lambda_substs[body->lambda_subst_count].call_fn = wrap;
                            body->lambda_substs[body->lambda_subst_count].req_kind = req_kind;
                            body->lambda_substs[body->lambda_subst_count].actual_kind = actual_kind;
                            body->lambda_subst_count++;
                        }
                    } else if (req_kind == 1 && lsd->data.struct_decl.fields != NULL) {
                        copy->data.var_decl.access_mode = 2;
                    } else if (req_kind == 2 &&
                               (lsd->data.struct_decl.fields != NULL || actual_kind == 2)) {
                        copy->data.var_decl.access_mode = 3;
                    }
                }
            }
        }
        *tail = copy;
        tail = &copy->next;
        ++count;
    }
    if (has_wrapped_fn_type && function->data.func.ret_type) {
        Type *ret_args[8] = {0};
        for (int i = 0; i < parameters && i < 8; ++i)
            ret_args[i] = wrapped_fn_types[i] ? wrapped_fn_types[i] : arguments[i];
        instance->data.func.ret_type = parser_clone_and_subst_type(
            p->arena, function->data.func.ret_type, parameters,
            function->data.func.type_params, ret_args, NULL, NULL);
    }
    instance->data.func.body_tokens = body;
    PARSER_GROW(p, function_instances, p->function_instance_count + 1);
    p->function_instances[p->function_instance_count++] =
        (ParserFunctionInstance){function, instance, arguments, erased_mask};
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

static void rewrite_fn_substs_ast(ASTNode *n, ParserBody *body,
                                  const char **shadowed, int shadow_count) {
    if (!n || !body || body->fn_subst_count <= 0) return;
    switch (n->type) {
    case NODE_VAR_REF: {
        const char *nm = n->data.var_ref.name;
        if (!nm) return;
        for (int i = 0; i < shadow_count; ++i)
            if (shadowed[i] && !strcmp(shadowed[i], nm)) return;
        for (int i = 0; i < body->fn_subst_count; ++i) {
            if (body->fn_substs[i].param_name && !strcmp(body->fn_substs[i].param_name, nm)) {
                n->data.var_ref.name = (char *)body->fn_substs[i].target_fn_name;
                return;
            }
        }
        return;
    }
    case NODE_BLOCK: {
        int sc = shadow_count;
        for (ASTNode *s = n->data.block.stmts; s; s = s->next) {
            rewrite_fn_substs_ast(s, body, shadowed, sc);
            if ((s->type == NODE_VAR_DECL || s->type == NODE_CONST_DECL) &&
                s->data.var_decl.name && sc < 64) {
                shadowed[sc++] = s->data.var_decl.name;
            }
        }
        return;
    }
    case NODE_VAR_DECL: case NODE_CONST_DECL:
        rewrite_fn_substs_ast(n->data.var_decl.init, body, shadowed, shadow_count);
        return;
    case NODE_ASSIGN:
        rewrite_fn_substs_ast(n->data.assign.target, body, shadowed, shadow_count);
        rewrite_fn_substs_ast(n->data.assign.value, body, shadowed, shadow_count);
        return;
    case NODE_RETURN:
        rewrite_fn_substs_ast(n->data.ret_stmt.expr, body, shadowed, shadow_count);
        return;
    case NODE_BINARY_OP:
        rewrite_fn_substs_ast(n->data.bin_op.left, body, shadowed, shadow_count);
        rewrite_fn_substs_ast(n->data.bin_op.right, body, shadowed, shadow_count);
        return;
    case NODE_TERNARY:
        rewrite_fn_substs_ast(n->data.ternary.cond, body, shadowed, shadow_count);
        rewrite_fn_substs_ast(n->data.ternary.then_expr, body, shadowed, shadow_count);
        rewrite_fn_substs_ast(n->data.ternary.else_expr, body, shadowed, shadow_count);
        return;
    case NODE_ELSE_UNWRAP:
        rewrite_fn_substs_ast(n->data.else_unwrap.expr, body, shadowed, shadow_count);
        if (n->data.else_unwrap.has_binding && n->data.else_unwrap.bind_name && shadow_count < 64) {
            shadowed[shadow_count] = n->data.else_unwrap.bind_name;
            rewrite_fn_substs_ast(n->data.else_unwrap.else_body, body, shadowed, shadow_count + 1);
        } else {
            rewrite_fn_substs_ast(n->data.else_unwrap.else_body, body, shadowed, shadow_count);
        }
        return;
    case NODE_CALL:
        rewrite_fn_substs_ast(n->data.call.callee, body, shadowed, shadow_count);
        for (ASTNode *a = n->data.call.args; a; a = a->next)
            rewrite_fn_substs_ast(a, body, shadowed, shadow_count);
        return;
    case NODE_MEMBER_ACCESS:
        rewrite_fn_substs_ast(n->data.member_access.object, body, shadowed, shadow_count);
        return;
    case NODE_INDEX:
        rewrite_fn_substs_ast(n->data.index.object, body, shadowed, shadow_count);
        rewrite_fn_substs_ast(n->data.index.index, body, shadowed, shadow_count);
        return;
    case NODE_IF:
        rewrite_fn_substs_ast(n->data.if_stmt.cond, body, shadowed, shadow_count);
        rewrite_fn_substs_ast(n->data.if_stmt.then_block, body, shadowed, shadow_count);
        rewrite_fn_substs_ast(n->data.if_stmt.else_block, body, shadowed, shadow_count);
        return;
    case NODE_WHILE:
        rewrite_fn_substs_ast(n->data.while_stmt.cond, body, shadowed, shadow_count);
        rewrite_fn_substs_ast(n->data.while_stmt.body, body, shadowed, shadow_count);
        return;
    case NODE_FOR: {
        int sc = shadow_count;
        rewrite_fn_substs_ast(n->data.for_stmt.init, body, shadowed, sc);
        if (n->data.for_stmt.init && n->data.for_stmt.init->type == NODE_VAR_DECL &&
            n->data.for_stmt.init->data.var_decl.name && sc < 64)
            shadowed[sc++] = n->data.for_stmt.init->data.var_decl.name;
        rewrite_fn_substs_ast(n->data.for_stmt.cond, body, shadowed, sc);
        rewrite_fn_substs_ast(n->data.for_stmt.step, body, shadowed, sc);
        rewrite_fn_substs_ast(n->data.for_stmt.body, body, shadowed, sc);
        return;
    }
    case NODE_MATCH:
        rewrite_fn_substs_ast(n->data.match_stmt.target, body, shadowed, shadow_count);
        for (ASTNode *a = n->data.match_stmt.arms; a; a = a->next)
            rewrite_fn_substs_ast(a, body, shadowed, shadow_count);
        return;
    case NODE_MATCH_ARM: {
        int sc = shadow_count;
        for (ASTNode *b = n->data.match_arm.bindings; b; b = b->next)
            if (b->data.var_decl.name && sc < 64) shadowed[sc++] = b->data.var_decl.name;
        rewrite_fn_substs_ast(n->data.match_arm.body, body, shadowed, sc);
        return;
    }
    case NODE_DEFER:
        rewrite_fn_substs_ast(n->data.defer.stmt, body, shadowed, shadow_count);
        return;
    case NODE_ERRDEFER:
        rewrite_fn_substs_ast(n->data.errdefer.stmt, body, shadowed, shadow_count);
        return;
    case NODE_AMP: case NODE_DEREF:
        rewrite_fn_substs_ast(n->data.deref.expr, body, shadowed, shadow_count);
        return;
    case NODE_CAST:
        rewrite_fn_substs_ast(n->data.cast.val, body, shadowed, shadow_count);
        return;
    case NODE_UNCHECKED_BLOCK: case NODE_UNSAFE_BLOCK:
        rewrite_fn_substs_ast(n->data.block.stmts, body, shadowed, shadow_count);
        return;
    case NODE_SLICE_INDEX:
        rewrite_fn_substs_ast(n->data.slice_index.object, body, shadowed, shadow_count);
        rewrite_fn_substs_ast(n->data.slice_index.start, body, shadowed, shadow_count);
        rewrite_fn_substs_ast(n->data.slice_index.end, body, shadowed, shadow_count);
        rewrite_fn_substs_ast(n->data.slice_index.step, body, shadowed, shadow_count);
        rewrite_fn_substs_ast(n->data.slice_index.range_value, body, shadowed, shadow_count);
        return;
    case NODE_RANGE:
        rewrite_fn_substs_ast(n->data.range.left, body, shadowed, shadow_count);
        rewrite_fn_substs_ast(n->data.range.right, body, shadowed, shadow_count);
        rewrite_fn_substs_ast(n->data.range.step, body, shadowed, shadow_count);
        return;
    case NODE_BATCH: {
        int sc = shadow_count;
        rewrite_fn_substs_ast(n->data.batch.collection, body, shadowed, sc);
        rewrite_fn_substs_ast(n->data.batch.second_collection, body, shadowed, sc);
        if (n->data.batch.parameter && n->data.batch.parameter->data.var_decl.name && sc < 64)
            shadowed[sc++] = n->data.batch.parameter->data.var_decl.name;
        rewrite_fn_substs_ast(n->data.batch.body, body, shadowed, sc);
        return;
    }
    case NODE_FOR_SIMD: {
        int sc = shadow_count;
        rewrite_fn_substs_ast(n->data.for_simd.src_expr, body, shadowed, sc);
        if (n->data.for_simd.chunk_name && sc < 64) shadowed[sc++] = n->data.for_simd.chunk_name;
        if (n->data.for_simd.live_name && sc < 64) shadowed[sc++] = n->data.for_simd.live_name;
        rewrite_fn_substs_ast(n->data.for_simd.body, body, shadowed, sc);
        return;
    }
    case NODE_WITH_MUT: {
        int sc = shadow_count;
        rewrite_fn_substs_ast(n->data.with_mut.expr, body, shadowed, sc);
        if (n->data.with_mut.name && sc < 64) shadowed[sc++] = n->data.with_mut.name;
        rewrite_fn_substs_ast(n->data.with_mut.body, body, shadowed, sc);
        return;
    }
    case NODE_TASKS:
        rewrite_fn_substs_ast(n->data.tasks.body, body, shadowed, shadow_count);
        return;
    case NODE_GO:
        rewrite_fn_substs_ast(n->data.go_stmt.call, body, shadowed, shadow_count);
        return;
    case NODE_LOCK: {
        int sc = shadow_count;
        rewrite_fn_substs_ast(n->data.lock_stmt.mutex_a, body, shadowed, sc);
        rewrite_fn_substs_ast(n->data.lock_stmt.mutex_b, body, shadowed, sc);
        if (n->data.lock_stmt.bind_a && sc < 64) shadowed[sc++] = n->data.lock_stmt.bind_a;
        if (n->data.lock_stmt.bind_b && sc < 64) shadowed[sc++] = n->data.lock_stmt.bind_b;
        rewrite_fn_substs_ast(n->data.lock_stmt.when_cond, body, shadowed, sc);
        rewrite_fn_substs_ast(n->data.lock_stmt.body, body, shadowed, sc);
        return;
    }
    case NODE_SWITCH:
        rewrite_fn_substs_ast(n->data.switch_stmt.value, body, shadowed, shadow_count);
        for (ASTNode *cs = n->data.switch_stmt.cases; cs; cs = cs->next)
            rewrite_fn_substs_ast(cs, body, shadowed, shadow_count);
        return;
    case NODE_CASE:
        rewrite_fn_substs_ast(n->data.case_stmt.expr, body, shadowed, shadow_count);
        rewrite_fn_substs_ast(n->data.case_stmt.body, body, shadowed, shadow_count);
        return;
    case NODE_STRUCT_LITERAL:
        rewrite_fn_substs_ast(n->data.struct_lit.repeat_count, body, shadowed, shadow_count);
        for (StructInitItem *it = n->data.struct_lit.items; it; it = it->next) {
            rewrite_fn_substs_ast(it->value, body, shadowed, shadow_count);
            rewrite_fn_substs_ast(it->spread_from, body, shadowed, shadow_count);
        }
        return;
    case NODE_SLICE_SPLIT:
        rewrite_fn_substs_ast(n->data.slice_split.object, body, shadowed, shadow_count);
        rewrite_fn_substs_ast(n->data.slice_split.index, body, shadowed, shadow_count);
        rewrite_fn_substs_ast(n->data.slice_split.left, body, shadowed, shadow_count);
        rewrite_fn_substs_ast(n->data.slice_split.right, body, shadowed, shadow_count);
        return;
    case NODE_LAMBDA:
        for (LambdaCapture *c = n->data.lambda.captures; c; c = c->next)
            rewrite_fn_substs_ast(c->init_expr, body, shadowed, shadow_count);
        rewrite_fn_substs_ast(n->data.lambda.body, body, shadowed, shadow_count);
        return;
    default:
        return;
    }
}

void parser_materialize_body(Parser *p, ASTNode *function) {
    ParserBody *body = function->data.func.body_tokens;
    if (function->data.func.body || !body || p->had_error) return;
    Lexer lexer;
    ReplayState saved = begin_replay(p, body, &lexer);
    p->type_parameters = body->parameters;
    p->type_bindings = body->concretes;
    p->type_parameter_count = body->parameter_count;
    p->value_parameters = body->value_parameters;
    p->specialization_depth = body->specialization_depth;
    p->generic_self = body->generic_struct;
    p->concrete_self = body->instance_struct;
    int saved_decls = p->decl_count;
    int prev_fn_floor = p->fn_decl_floor;
    p->fn_decl_floor = saved_decls;
    for (ASTNode *arg = function->data.func.args; arg; arg = arg->next) {
        PARSER_GROW(p, decls, p->decl_count + 1);
        p->decls[p->decl_count++] = (ParserDeclaration){arg->data.var_decl.name, arg};
    }
    for (int i = 0; i < body->fn_subst_count; ++i) {
        ASTNode *target_decl = parser_find_decl(p, body->fn_substs[i].target_fn_name);
        if (target_decl) {
            PARSER_GROW(p, decls, p->decl_count + 1);
            p->decls[p->decl_count++] = (ParserDeclaration){(char *)body->fn_substs[i].param_name, target_decl};
        }
    }
    ParserLambdaSubst *prev_lsubsts = p->active_lambda_substs;
    int prev_lsubst_cnt = p->active_lambda_subst_count;
    p->active_lambda_substs = body->lambda_subst_count ? body->lambda_substs : NULL;
    p->active_lambda_subst_count = body->lambda_subst_count;
    if (function->data.func.is_math_fn && p->cur.type == TOK_ASSIGN) {
        parser_advance(p);
        int saved_vb = p->in_value_block;
        p->in_value_block = 1;
        ASTNode *expr = parser_expr(p);
        p->in_value_block = saved_vb;
        parser_consume(p, TOK_SEMICOLON, "Expected ';' after expression-body math fn");
        ASTNode *ret_n = arena_alloc(p->arena, sizeof(*ret_n));
        ret_n->type = NODE_RETURN;
        ret_n->line = function->line;
        ret_n->data.ret_stmt.expr = expr;
        ASTNode *blk = arena_alloc(p->arena, sizeof(*blk));
        blk->type = NODE_BLOCK;
        blk->line = function->line;
        blk->data.block.stmts = ret_n;
        function->data.func.body = blk;
    } else if (function->data.func.is_math_fn) {
        int saved_vb = p->in_value_block;
        p->in_value_block = 1;
        function->data.func.body = parser_block(p);
        p->in_value_block = saved_vb;
    } else if (!function->data.func.spec_body_expr) function->data.func.body = parser_block(p);
    p->active_lambda_substs = prev_lsubsts;
    p->active_lambda_subst_count = prev_lsubst_cnt;
    if (function->data.func.body && body->fn_subst_count > 0) {
        const char *shadowed[64];
        rewrite_fn_substs_ast(function->data.func.body, body, shadowed, 0);
    }
    p->decl_count = saved_decls;
    p->fn_decl_floor = prev_fn_floor;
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

static int symbolic_scalar(const Type *type) {
    return type && !type->is_secret && !type->refinement_name &&
        (type->kind == TYPE_BOOL || (type->kind >= TYPE_I8 && type->kind <= TYPE_U64)) &&
        !type->is_math_int && !type->borrowed;
}

/* Within this subset replacing a u64 constant with a u64 argument leaves
 * the runtime expression and its checked conversions unchanged. */
static int symbolic_return_body(const ParserBody *body, const ASTNode *parameters) {
    if (!body || body->current.type != TOK_LBRACE) return 0;
    Lexer look = body->lexer;
    if (lexer_next(&look).type != TOK_RETURN) return 0;
    for (Token token = lexer_next(&look); token.type != TOK_SEMICOLON; token = lexer_next(&look)) {
        switch (token.type) {
        case TOK_IDENTIFIER: {
            const ASTNode *param = parameters;
            while (param && strcmp(param->data.var_decl.name, token.text)) param = param->next;
            if (!param || lexer_peek(&look).type == TOK_LPAREN) return 0;
            break;
        }
        case TOK_INT_LIT: case TOK_TRUE: case TOK_FALSE:
        case TOK_PLUS: case TOK_MINUS: case TOK_STAR: case TOK_SLASH: case TOK_PERCENT:
        case TOK_ISEQ: case TOK_NOTEQ: case TOK_LANGLE: case TOK_RANGLE: case TOK_LEQ: case TOK_REQ:
        case TOK_ANDAND: case TOK_OROR: case TOK_BANG:
        case TOK_LPAREN: case TOK_RPAREN:
            break;
        default:
            return 0;
        }
    }
    return lexer_next(&look).type == TOK_RBRACE;
}

ASTNode *parser_generic_proof_function(Parser *p, const ASTNode *function) {
    int count = function->data.func.type_param_count;
    if (function->data.func.value_parameters != ((1u << count) - 1) ||
        !symbolic_scalar(function->data.func.ret_type) || function->data.func.is_draft ||
        function->data.func.is_unsafe || function->data.func.is_spec_fn ||
        function->data.func.is_proof_fn || function->data.func.has_explicit_from ||
        function->data.func.holds_dep_count || function->data.func.decreases_expr) return NULL;
    ASTNode *proof = arena_alloc(p->arena, sizeof(*proof));
    *proof = *function;
    proof->next = NULL;
    proof->data.func.is_total = 1;
    proof->data.func.is_no_abort = 1;
    proof->data.func.type_param_count = 0;
    proof->data.func.value_parameters = 0;
    ASTNode **tail = &proof->data.func.args;
    for (const ASTNode *arg = function->data.func.args; arg; arg = arg->next) {
        if (!symbolic_scalar(arg->data_type) || arg->data.var_decl.access_mode) return NULL;
        ASTNode *copy = arena_alloc(p->arena, sizeof(*copy));
        *copy = *arg;
        copy->next = NULL;
        *tail = copy;
        tail = &copy->next;
    }
    for (int i = 0; i < count; ++i) {
        ASTNode *arg = arena_alloc(p->arena, sizeof(*arg));
        Type *u64 = arena_alloc(p->arena, sizeof(*u64));
        u64->kind = TYPE_U64;
        arg->type = NODE_VAR_DECL;
        arg->line = function->line;
        arg->data_type = u64;
        arg->data.var_decl.name = function->data.func.type_params[i];
        *tail = arg;
        tail = &arg->next;
    }
    for (const ValueConstraint *c = function->data.func.value_constraints; c; c = c->next) {
        if (!c->right || c->left->kind > VALUE_PARAMETER || c->right->kind > VALUE_PARAMETER)
            return NULL;
        const char *expr = parser_qualified_name(p, c->left->key, " ",
            parser_qualified_name(p, c->operator, " ", c->right->key));
        proof->data.func.requires_expr = parser_conjoin_expr(p->arena, proof->data.func.requires_expr, expr);
    }
    const ParserBody *source = function->data.func.body_tokens;
    if (!symbolic_return_body(source, proof->data.func.args)) return NULL;
    ParserBody *body = arena_alloc(p->arena, sizeof(*body));
    *body = *source;
    body->parameter_count = 0;
    body->value_parameters = 0;
    proof->data.func.body_tokens = body;
    parser_materialize_body(p, proof);
    return p->had_error ? NULL : proof;
}
