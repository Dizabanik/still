#include "internal.h"

int parser_keyword(Parser *p, const char *word) {
    return p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, word);
}

static int has_requirement(TypeRequirement *list, int parameter, const char *name) {
    for (; list; list = list->next)
        if (list->parameter == parameter && !strcmp(list->interface_name, name)) return 1;
    return 0;
}

TypeRequirement *parser_type_requirements(Parser *p, char **parameters, int count, ValueConstraint **values) {
    if (!parser_keyword(p, "where")) return NULL;
    parser_advance(p);
    TypeRequirement *requirements = NULL;
    unsigned value_constraint_count = 0;
    do {
        if (p->cur.type == TOK_COMMA) parser_advance(p);
        if (values && lexer_peek(p->lexer).type != TOK_COLON) {
            if (++value_constraint_count > 128) {
                parser_report_error_code(p, STILL_E_ARITY, "generic declarations support up to 128 value constraints");
                break;
            }
            ValueConstraint *constraint = parser_value_constraint(p);
            if (p->had_error) break;
            *values = constraint;
            values = &constraint->next;
            continue;
        }
        const char *name = p->cur.text;
        parser_consume(p, TOK_IDENTIFIER, "Expected constrained type parameter");
        parser_consume(p, TOK_COLON, "Expected ':' after constrained type parameter");
        int parameter = 0;
        while (parameter < count && strcmp(parameters[parameter], name)) ++parameter;
        if (parameter == count || parser_is_value_parameter(p, name)) {
            parser_report_error_code(p, STILL_E_TYPE, "unknown constraint parameter '%s'", name);
            break;
        }
        do {
            if (p->cur.type == TOK_PLUS) parser_advance(p);
            int l_has_eff = 0;
            unsigned l_eff = 0;
            if (p->cur.type == TOK_ATTRIBUTE && !strcmp(p->cur.text, "effects")) {
                parser_advance(p);
                char *raw = parser_capture_attr_expr(p);
                const char *bad = NULL; size_t bad_len = 0;
                l_eff = parser_parse_effects_mask_ex(raw, &bad, &bad_len);
                if (bad) {
                    parser_report_error_code(p, STILL_E_TYPE,
                        "unknown effect '%.*s' in `@effects(...)`", (int)bad_len, bad);
                    break;
                }
                l_has_eff = 1;
                p->lexer->in_attr_header = 0;
                p->lexer->attr_after_item = 0;
                p->lexer->expect_attr_name = 0;
            }
            if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "lambda") &&
                lexer_peek(p->lexer).type == TOK_LANGLE) {
                TypeRequirement *requirement = arena_alloc(p->arena, sizeof(*requirement));
                memset(requirement, 0, sizeof(*requirement));
                requirement->parameter = parameter;
                parser_parse_lambda_bound(p, requirement, l_has_eff, l_eff);
                requirement->next = requirements;
                requirements = requirement;
                continue;
            }
            if (l_has_eff) {
                parser_report_error_code(p, STILL_E_TYPE, "@effects(...) constraint is only supported on lambda<...>");
                break;
            }
            if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "Fn") &&
                lexer_peek(p->lexer).type == TOK_LPAREN) {
                parser_advance(p);
                parser_advance(p);
                TypeRequirement *requirement = arena_alloc(p->arena, sizeof(*requirement));
                memset(requirement, 0, sizeof(*requirement));
                requirement->interface_name = "Fn";
                requirement->parameter = parameter;
                requirement->is_fn_bound = 1;
                while (!p->had_error && p->cur.type != TOK_RPAREN && p->cur.type != TOK_EOF) {
                    if (requirement->fn_param_count == 16) {
                        parser_report_error_code(p, STILL_E_ARITY, "Fn(...) bound supports up to 16 parameters");
                        break;
                    }
                    int mode = 0;
                    if (p->cur.type == TOK_MUT) { mode = 2; parser_advance(p); }
                    else if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "take")) { mode = 3; parser_advance(p); }
                    Type *pt = parser_type(p);
                    if (mode == 2 && (pt->kind == TYPE_SLICE || pt->kind == TYPE_REF) && !pt->origin_access)
                        pt->origin_access = 2;
                    requirement->fn_param_modes[requirement->fn_param_count] = mode;
                    requirement->fn_params[requirement->fn_param_count++] = pt;
                    if (p->cur.type == TOK_COMMA) parser_advance(p);
                    else break;
                }
                parser_consume(p, TOK_RPAREN, "Expected ')' after Fn(...) parameter list");
                if (p->cur.type == TOK_ARROW) {
                    parser_advance(p);
                    requirement->fn_ret = parser_type(p);
                } else {
                    Type *vt = arena_alloc(p->arena, sizeof(*vt));
                    vt->kind = TYPE_VOID;
                    requirement->fn_ret = vt;
                }
                requirement->next = requirements;
                requirements = requirement;
                continue;
            }
            const char *interface = p->cur.text;
            parser_consume(p, TOK_IDENTIFIER, "Expected interface constraint");
            if (p->had_error) break;
            if (has_requirement(requirements, parameter, interface)) {
                parser_report_error_code(p, STILL_E_TYPE, "repeated constraint '%s' on '%s'", interface, name);
                break;
            }
            TypeRequirement *requirement = arena_alloc(p->arena, sizeof(*requirement));
            memset(requirement, 0, sizeof(*requirement));
            requirement->interface_name = interface;
            requirement->parameter = parameter;
            requirement->next = requirements;
            requirements = requirement;
        } while (!p->had_error && p->cur.type == TOK_PLUS);
    } while (!p->had_error && p->cur.type == TOK_COMMA);
    return requirements;
}

static ParserInterface *find_interface(Parser *p, const char *name) {
    for (int i = 0; i < p->interface_count; ++i)
        if (!strcmp(p->interfaces[i].name, name)) return &p->interfaces[i];
    return NULL;
}

static ASTNode *associated_member(ASTNode *members, const char *name) {
    for (; members; members = members->next)
        if (members->type == NODE_ALIAS && !strcmp(members->data.alias.name, name)) return members;
    return NULL;
}

static int interface_visible(ParserInterface *interface, const char *module) {
    return interface && (interface->is_pub || !interface->module || !module ||
        !strcmp(interface->module, module));
}

void parser_interface(Parser *p, int is_pub) {
    parser_advance(p);
    char *name = p->cur.text;
    parser_consume(p, TOK_IDENTIFIER, "Expected interface name");
    if (find_interface(p, name)) {
        parser_report_error_code(p, STILL_E_SCOPE, "duplicate interface '%s'", name);
        return;
    }
    ASTNode *members = NULL, **tail = &members;
    p->reading_interface = 1;
    parser_read_impl_members(p, name, &tail);
    p->reading_interface = 0;
    for (ASTNode *member = members; member; member = member->next) {
        if (member->type == NODE_FUNC_DECL && !member->data.func.has_receiver)
            parser_report_error_code(p, STILL_E_TYPE, "interface methods require a self receiver");
        for (ASTNode *prior = members; prior != member; prior = prior->next) {
            if (prior->type != member->type) continue;
            if (member->type == NODE_CONST_DECL &&
                !strcmp(prior->data.var_decl.name, member->data.var_decl.name))
                parser_report_error_code(p, STILL_E_SCOPE, "duplicate associated constant '%s'", member->data.var_decl.name);
            if (member->type == NODE_ALIAS && !strcmp(prior->data.alias.name, member->data.alias.name))
                parser_report_error_code(p, STILL_E_SCOPE, "duplicate associated type '%s'", member->data.alias.name);
            if (member->type != NODE_FUNC_DECL || strcmp(prior->data.func.name, member->data.func.name)) continue;
            ASTNode *a = prior->data.func.args, *b = member->data.func.args;
            while (a && b && wky_types_same(a->data_type, b->data_type)) { a = a->next; b = b->next; }
            if (!a && !b) parser_report_error_code(p, STILL_E_SCOPE, "duplicate interface method signature");
        }
    }
    PARSER_GROW(p, interfaces, p->interface_count + 1);
    p->interfaces[p->interface_count++] = (ParserInterface){name, members, p->cur_module, is_pub};
}

void parser_impl_contract(Parser *p, ASTNode *block) {
    for (ASTNode *method = block->data.impl.methods; method; method = method->next)
        if (method->type == NODE_FUNC_DECL && method->data.func.is_destructor &&
            (block->data.impl.requirements || block->data.impl.is_specialization)) {
            parser_report_error_code(p, STILL_E_TYPE, "destructors must apply to every instance of the struct");
            return;
        }
    if (!block->data.impl.interface_name) {
        for (ASTNode *member = block->data.impl.methods; member; member = member->next)
            if (member->type == NODE_ALIAS)
                parser_report_error_code(p, STILL_E_TYPE, "associated types require an interface impl");
        return;
    }
    if (block->data.impl.type_param_count) return;
    for (int i = 0; i < p->checked_impl_count; ++i) {
        ASTNode *other = p->checked_impls[i];
        if (!strcmp(other->data.impl.interface_name, block->data.impl.interface_name) &&
            !strcmp(other->data.impl.struct_name, block->data.impl.struct_name)) {
            parser_report_error_code(p, STILL_E_SCOPE, "overlapping implementations of '%s' for '%s'",
                block->data.impl.interface_name, block->data.impl.struct_name);
            return;
        }
    }
    PARSER_GROW(p, checked_impls, p->checked_impl_count + 1);
    p->checked_impls[p->checked_impl_count++] = block;
}

int parser_requirements_apply_fn(Parser *p, TypeRequirement *requirements, Type **arguments, ASTNode *function) {
    for (TypeRequirement *required = requirements; required; required = required->next) {
        if (required->is_lambda_bound) {
            if (!parser_lambda_satisfies_bound(p, arguments[required->parameter], required, arguments, function))
                return 0;
            continue;
        }
        if (required->is_fn_bound) {
            Type *actual = arguments[required->parameter];
            if (!actual || actual->kind != TYPE_CALLBACK || !actual->name) return 0;
            if (actual->argument_count != required->fn_param_count) return 0;
            int pc = function ? function->data.func.type_param_count : 0;
            char **ps = function ? function->data.func.type_params : NULL;
            Type *exp_ret = required->fn_ret
                ? parser_clone_and_subst_type(p->arena, required->fn_ret, pc, ps, arguments, NULL, NULL)
                : NULL;
            Type *act_ret = actual->inner;
            if (exp_ret && exp_ret->kind != TYPE_VOID) {
                if (!act_ret || !wky_types_same(exp_ret, act_ret)) return 0;
            } else if (act_ret && act_ret->kind != TYPE_VOID) {
                return 0;
            }
            for (int k = 0; k < required->fn_param_count; ++k) {
                Type *exp_p = parser_clone_and_subst_type(p->arena, required->fn_params[k], pc, ps, arguments, NULL, NULL);
                if (actual->fn_param_modes[k] != required->fn_param_modes[k]) return 0;
                if (!wky_types_same(exp_p, actual->arguments[k])) return 0;
            }
            continue;
        }
        const char *interface = required->interface_name;
        Type *type = arguments[required->parameter];
        if (!type || type->kind != TYPE_STRUCT || !type->name) return 0;
        parser_require_impls(p, type->name);
        int found = 0;
        for (int j = 0; j < p->checked_impl_count; ++j) {
            ASTNode *implementation = p->checked_impls[j];
            if (!strcmp(implementation->data.impl.struct_name, type->name) &&
                !strcmp(implementation->data.impl.interface_name, interface)) {
                found = 1;
                break;
            }
        }
        if (!found) return 0;
    }
    return 1;
}

int parser_requirements_apply(Parser *p, TypeRequirement *requirements, Type **arguments) {
    return parser_requirements_apply_fn(p, requirements, arguments, NULL);
}

Type *parser_associated_type(Parser *p, Type *receiver, const char *member) {
    ASTNode *active = p->active_impl;
    if (active && receiver->kind == TYPE_STRUCT && receiver->name && !receiver->argument_count &&
        !strcmp(active->data.impl.struct_name, receiver->name)) {
        ASTNode *binding = associated_member(active->data.impl.methods, member);
        if (binding) return binding->data_type;
    }
    Type *type = arena_alloc(p->arena, sizeof(*type));
    if (p->reading_interface || (p->type_parameter_count && !p->type_bindings)) {
        type->kind = TYPE_ALIAS;
        type->name = (char *)member;
        type->inner = receiver;
        return type;
    }
    if (!receiver->name || receiver->kind != TYPE_STRUCT) {
        parser_report_error_code(p, STILL_E_TYPE, "associated type '%s' needs a concrete struct", member);
        return type;
    }
    parser_require_impls(p, receiver->name);
    Type *selected = NULL;
    for (int i = 0; i < p->checked_impl_count; ++i) {
        ASTNode *block = p->checked_impls[i];
        if (strcmp(block->data.impl.struct_name, receiver->name) ||
            !interface_visible(find_interface(p, block->data.impl.interface_name), p->cur_module)) continue;
        for (ASTNode *decl = block->data.impl.methods; decl; decl = decl->next) {
            if (decl->type != NODE_ALIAS || strcmp(decl->data.alias.name, member)) continue;
            if (selected) {
                parser_report_error_code(p, STILL_E_TYPE, "ambiguous associated type '%s'", member);
                return type;
            }
            selected = decl->data_type;
        }
    }
    if (!selected) parser_report_error_code(p, STILL_E_TYPE, "no associated type '%s' on '%s'", member, receiver->name);
    return selected ? selected : type;
}

static Type *resolve_requirement(Parser *p, ParserInterface *interface, ASTNode *block, Type *type) {
    if (!type) return NULL;
    if (type->kind == TYPE_ALIAS && type->inner) {
        ASTNode *binding = associated_member(block->data.impl.methods, type->name);
        if (binding && type->inner->name && !strcmp(type->inner->name, interface->name)) return binding->data_type;
    }
    if (type->argument_count) {
        Type *arguments[16];
        for (int i = 0; i < type->argument_count; ++i)
            arguments[i] = resolve_requirement(p, interface, block, type->arguments[i]);
        if (type->kind == TYPE_INTERFACE_BOX || type->kind == TYPE_INTERFACE_VIEW || type->kind == TYPE_CALLBACK) {
            Type *copy = arena_alloc(p->arena,sizeof(*copy));
            *copy = *type;
            copy->inner = resolve_requirement(p,interface,block,type->inner);
            copy->arguments = arena_alloc(p->arena,type->argument_count * sizeof(*copy->arguments));
            memcpy(copy->arguments,arguments,type->argument_count * sizeof(*copy->arguments));
            return copy;
        }
        if (!strcmp(type->name, "$$tuple"))
            return parser_get_or_create_tuple_type(p, arguments, type->argument_count);
        return parser_apply_type(p, type->name, arguments, type->argument_count);
    }
    Type *result = arena_alloc(p->arena, sizeof(*result));
    *result = *type;
    if (type->kind == TYPE_STRUCT && type->name && !strcmp(type->name, interface->name))
        result->name = block->data.impl.struct_name;
    result->inner = resolve_requirement(p, interface, block, type->inner);
    result->error = resolve_requirement(p, interface, block, type->error);
    if (result->value_expr) {
        ASTNode *saved = p->active_impl;
        p->active_impl = block;
        result = parser_specialize_type(p, result);
        p->active_impl = saved;
    }
    return result;
}

static int matches_requirement(Parser *p, ParserInterface *interface, ASTNode *block,
                               ASTNode *required, ASTNode *provided) {
    if (!wky_types_same(resolve_requirement(p, interface, block, required->data.func.ret_type),
        provided->data.func.ret_type)) return 0;
    if (!provided->data.func.has_receiver || provided->data.func.is_drip || provided->data.func.is_destructor) return 0;
    if ((!required->data.func.is_unsafe && provided->data.func.is_unsafe) ||
        (required->data.func.is_pure && !provided->data.func.is_pure) ||
        (required->data.func.is_noalloc && !provided->data.func.is_noalloc) ||
        (required->data.func.is_nocapture && !provided->data.func.is_nocapture)) return 0;
    if (required->data.func.has_explicit_effects && provided->data.func.has_explicit_effects &&
        (provided->data.func.effect_mask & ~required->data.func.effect_mask) != 0) return 0;
    ASTNode *argument = provided->data.func.args;
    for (ASTNode *expect = required->data.func.args; expect; expect = expect->next) {
        if (!argument) return 0;
        Type *expected_type = resolve_requirement(p, interface, block, expect->data_type);
        if (!expected_type || parser_effective_parameter_mode(expect, expected_type) !=
                parser_effective_parameter_mode(argument, argument->data_type) ||
            (!required->data.func.is_unsafe &&
            expected_type->borrowed != argument->data_type->borrowed) ||
            (expect != required->data.func.args && strcmp(expect->data.var_decl.name, argument->data.var_decl.name)) ||
            !wky_types_same(expected_type, argument->data_type)) return 0;
        argument = argument->next;
    }
    return !argument;
}

int parser_requirements_include(TypeRequirement *all, TypeRequirement *required) {
    for (; required; required = required->next)
        if (!has_requirement(all, required->parameter, required->interface_name)) return 0;
    return 1;
}

/* A dynamic table entry can share the concrete method ABI only if Self
 * is confined to self*. */
static int uses_interface_self(Type *type, ParserInterface *interface) {
    if (!type) return 0;
    if (type->kind == TYPE_ALIAS && type->inner)
        return !type->inner->name || strcmp(type->inner->name,interface->name) ||
               !associated_member(interface->members,type->name);
    if (type->kind == TYPE_STRUCT && type->name && !strcmp(type->name,interface->name)) return 1;
    for (int i = 0; i < type->argument_count; ++i)
        if (uses_interface_self(type->arguments[i], interface)) return 1;
    return uses_interface_self(type->inner,interface) || uses_interface_self(type->error,interface);
}

typedef struct ParserInterfaceTypeUse {
    Type *type;
    const char *module;
    struct ParserInterfaceTypeUse *next;
} ParserInterfaceTypeUse;

void parser_note_interface_type(Parser *p, Type *type) {
    for (ParserInterfaceTypeUse *use = p->interface_type_uses; use; use = use->next)
        if (use->module==p->cur_module && wky_types_same(use->type,type)) return;
    ParserInterfaceTypeUse *use = arena_alloc(p->arena,sizeof(*use));
    *use = (ParserInterfaceTypeUse){type,p->cur_module,p->interface_type_uses};
    p->interface_type_uses = use;
}

static ParserInterface *dynamic_interface(Parser *p, const char *name) {
    ParserInterface *interface = find_interface(p, name);
    if (!interface_visible(interface, p->cur_module)) {
        parser_report_error_code(p, STILL_E_TYPE, "unknown or private interface '%s'", name);
        return NULL;
    }
    for (ASTNode *method = interface->members; method; method = method->next) {
        if (method->type == NODE_ALIAS) continue;
        if (method->type != NODE_FUNC_DECL || method->data.func.is_unsafe || method->data.func.is_drip ||
            !method->data.func.args ||
            !method->data.func.args->data_type->borrowed ||
            method->data.func.args->data_type->kind != TYPE_PTR ||
            uses_interface_self(method->data.func.ret_type, interface)) {
            parser_report_error_code(p, STILL_E_TYPE, "dynamic interface '%s' requires safe borrowed self* methods with concrete signatures", name);
            return NULL;
        }
        for (ASTNode *arg = method->data.func.args->next; arg; arg = arg->next)
            if (uses_interface_self(arg->data_type, interface) || arg->data_type->borrowed) {
                parser_report_error_code(p, STILL_E_TYPE, "dynamic interface '%s' requires concrete method parameters", name);
                return NULL;
            }
    }
    return interface;
}

static int dynamic_bindings(Parser *p, ParserInterface *interface, Type *type, ASTNode *block) {
    if (p->had_error) return 0;
    int count = 0;
    for (ASTNode *member = interface->members; member; member = member->next)
        if (member->type == NODE_ALIAS) ++count;
    if (type->argument_count != count) {
        parser_report_error_code(p,STILL_E_TYPE,"dynamic interface '%s' requires %d associated type arguments",
                                 interface->name,count);
        return 0;
    }
    block->data.impl.struct_name = (char *)interface->name;
    ASTNode **tail = &block->data.impl.methods;
    int i = 0;
    for (ASTNode *member = interface->members; member; member = member->next) {
        if (member->type != NODE_ALIAS) continue;
        ASTNode *binding = arena_alloc(p->arena,sizeof(*binding));
        *binding = *member;
        binding->next = NULL;
        binding->data_type = type->arguments[i++];
        *tail = binding;
        tail = &binding->next;
    }
    return 1;
}

static int dynamic_arguments_match(Parser *p, ParserInterface *interface, ASTNode *bindings,
                                   ASTNode *parameters, ASTNode *arguments) {
    ASTNode *positional = arguments;
    for (ASTNode *parameter = parameters; parameter; parameter = parameter->next) {
        ASTNode *argument = NULL;
        for (ASTNode *labelled = arguments; labelled; labelled = labelled->next) {
            if (!labelled->has_arg_label || strcmp(labelled->arg_label,parameter->data.var_decl.name)) continue;
            if (argument) return 0;
            argument = labelled;
        }
        if (!argument) {
            while (positional && positional->has_arg_label) positional = positional->next;
            argument = positional;
            if (positional) positional = positional->next;
        }
        if (!argument || !wky_types_same(parser_deduce_node_type(p,argument),
            resolve_requirement(p,interface,bindings,parameter->data_type))) return 0;
    }
    while (positional && positional->has_arg_label) positional = positional->next;
    if (positional) return 0;
    for (ASTNode *argument = arguments; argument; argument = argument->next) {
        if (!argument->has_arg_label) continue;
        ASTNode *parameter = parameters;
        while (parameter && strcmp(argument->arg_label,parameter->data.var_decl.name)) parameter = parameter->next;
        if (!parameter) return 0;
    }
    return 1;
}

int parser_interface_call(Parser *p, ASTNode *call, ASTNode *callee, ASTNode *args) {
    if (callee->type == NODE_MEMBER_ACCESS) {
        if (!p->interface_count) return 0;
        ASTNode *receiver = callee->data.member_access.object;
        Type *type = parser_deduce_node_type(p, receiver);
        if (!type || (type->kind != TYPE_INTERFACE_BOX && type->kind != TYPE_INTERFACE_VIEW)) return 0;
        ParserInterface *interface = dynamic_interface(p, type->name);
        if (!interface) return 1;
        ASTNode bindings = {0};
        if (!dynamic_bindings(p,interface,type,&bindings)) return 1;
        ASTNode *only = NULL, *match = NULL;
        int index = 0, candidates = 0, matches = 0, only_slot = 0, match_slot = 0;
        for (ASTNode *method = interface->members; method; method = method->next) {
            if (method->type != NODE_FUNC_DECL) continue;
            int slot = index++;
            const char *name = method->data.func.name + strlen(interface->name) + 2;
            if (strcmp(name, callee->data.member_access.member)) continue;
            only = method;
            only_slot = slot;
            ++candidates;
            if (dynamic_arguments_match(p,interface,&bindings,method->data.func.args->next,args)) {
                match = method;
                match_slot = slot;
                ++matches;
            }
        }
        if (candidates == 1 || matches == 1) {
            ASTNode *method = candidates == 1 ? only : match;
            call->data.call.callee = callee;
            call->data.call.args = receiver;
            receiver->next = args;
            ASTNode *signature = arena_alloc(p->arena,sizeof(*signature));
            *signature = *method;
            signature->data.func.ret_type = resolve_requirement(p,interface,&bindings,method->data.func.ret_type);
            signature->data.func.args = NULL;
            ASTNode **tail = &signature->data.func.args;
            for (ASTNode *arg = method->data.func.args; arg; arg = arg->next) {
                ASTNode *copy = arena_alloc(p->arena,sizeof(*copy));
                *copy = *arg;
                copy->next = NULL;
                copy->data_type = resolve_requirement(p,interface,&bindings,arg->data_type);
                *tail = copy;
                tail = &copy->next;
            }
            call->data.call.interface_method = signature;
            call->data.call.interface_method_count = candidates == 1 ? only_slot : match_slot;
            call->data_type = signature->data.func.ret_type;
            return 1;
        }
        if (candidates)
            parser_report_error_code(p, STILL_E_ARGS, "%s dynamic overload of '%s' on interface '%s'",
                matches ? "ambiguous" : "no matching",callee->data.member_access.member,type->name);
        else
            parser_report_error_code(p, STILL_E_MEMBER, "no method '%s' on interface '%s'", callee->data.member_access.member, type->name);
        return 1;
    }
    if (callee->type != NODE_VAR_REF) return 0;
    const char *builtin = callee->data.var_ref.name;
    int borrowed = !strcmp(builtin, "borrow_interface");
    if (!borrowed && strcmp(builtin, "box_interface")) return 0;
    if (!args || !args->next || args->next->next || args->type != NODE_VAR_REF) {
        parser_report_error_code(p, STILL_E_ARITY, "%s expects an interface name and %s", builtin,
                                 borrowed ? "a struct binding, checked reference or owner" : "a struct value");
        return 1;
    }
    if (p->type_parameter_count && !p->type_bindings) return 0;
    ParserInterface *interface = dynamic_interface(p, args->data.var_ref.name);
    if (!interface) return 1;
    Type *type = parser_deduce_node_type(p, args->next);
    if (borrowed && type && (type->kind == TYPE_REF || type->kind == TYPE_OWNER)) {
        type = type->inner;
    } else if (borrowed) {
        ASTNode *origin = args->next;
        int managed_root = 0;
        while (origin && (origin->type == NODE_MEMBER_ACCESS || origin->type == NODE_INDEX)) {
            ASTNode *base = origin->type == NODE_MEMBER_ACCESS ? origin->data.member_access.object : origin->data.index.object;
            Type *base_type = parser_deduce_node_type(p, base);
            if (base_type && (base_type->kind == TYPE_REF || base_type->kind == TYPE_OWNER)) {
                if (origin->type == NODE_MEMBER_ACCESS) {
                    parser_report_error_code(p, STILL_E_TYPE,
                        "borrow_interface requires a mutable struct binding, ref<T>, owner<T>, or subobject thereof");
                    return 1;
                }
                managed_root = 1;
                break;
            }
            if (base_type && (base_type->kind == TYPE_PTR || base_type->kind == TYPE_AMP)) {
                parser_report_error_code(p, STILL_E_TYPE,
                    "borrow_interface cannot borrow through a raw pointer; use a mutable struct binding, ref<T>, or owner<T>");
                return 1;
            }
            if (!base_type || (origin->type == NODE_INDEX ? base_type->kind != TYPE_ARRAY : base_type->kind != TYPE_STRUCT)) {
                parser_report_error_code(p, STILL_E_TYPE,
                    "borrow_interface requires a mutable struct binding, ref<T>, owner<T>, or subobject thereof");
                return 1;
            }
            origin = base;
        }
        if (!managed_root) {
            ASTNode *binding = origin && origin->type == NODE_VAR_REF ? parser_find_decl(p, origin->data.var_ref.name) : NULL;
            if (!type || type->kind != TYPE_STRUCT || !binding || binding->type != NODE_VAR_DECL ||
                binding->data.var_decl.is_const || binding->data.var_decl.is_orbit ||
                (binding->data_type && binding->data_type->kind != TYPE_STRUCT && binding->data_type->kind != TYPE_ARRAY)) {
                parser_report_error_code(p, STILL_E_TYPE,
                    "borrow_interface requires a mutable struct binding, ref<T> or owner<T>");
                return 1;
            }
            binding->data.var_decl.needs_stack_identity = 1;
        }
    }
    if (!type || type->kind != TYPE_STRUCT || !type->name) {
        parser_report_error_code(p, STILL_E_TYPE, "%s requires a concrete struct", builtin);
        return 1;
    }
    parser_require_impls(p, type->name);
    ASTNode *block = NULL;
    for (int i = 0; i < p->checked_impl_count; ++i) {
        ASTNode *conformance = p->checked_impls[i];
        if (!strcmp(conformance->data.impl.struct_name, type->name) &&
            !strcmp(conformance->data.impl.interface_name, interface->name)) {
            block = conformance;
            break;
        }
    }
    if (!block) {
        parser_report_error_code(p, STILL_E_TYPE, "'%s' does not implement '%s'", type->name, interface->name);
        return 1;
    }
    int count = 0, associations = 0;
    for (ASTNode *member = interface->members; member; member = member->next) {
        if (member->type == NODE_FUNC_DECL) ++count;
        else if (member->type == NODE_ALIAS) ++associations;
    }
    ASTNode **methods = arena_alloc(p->arena, sizeof(*methods) * (count ? count : 1));
    int slot = 0;
    for (ASTNode *method = interface->members; method && !p->had_error; method = method->next) {
        if (method->type != NODE_FUNC_DECL) continue;
        const char *name = method->data.func.name + strlen(interface->name) + 2;
        const char *qualified = parser_qualified_name(p, type->name, "__", name);
        for (ASTNode *provided = block->data.impl.methods; provided; provided = provided->next)
            if (provided->type == NODE_FUNC_DECL && !strcmp(provided->data.func.name, qualified) &&
                matches_requirement(p, interface, block, method, provided)) {
                methods[slot] = provided;
                break;
            }
        if (!methods[slot]) parser_report_error_code(p, STILL_E_TYPE, "impl of '%s' requires one matching method '%s'", interface->name, name);
        ++slot;
    }
    call->data.call.callee = callee;
    call->data.call.args = args->next;
    call->data.call.interface_methods = methods;
    call->data.call.interface_method_count = count;
    call->data_type = arena_alloc(p->arena, sizeof(Type));
    *call->data_type = (Type){.kind=borrowed ? TYPE_INTERFACE_VIEW : TYPE_INTERFACE_BOX,.name=interface->name};
    if (associations) {
        call->data_type->arguments = arena_alloc(p->arena,associations * sizeof(Type *));
        for (ASTNode *member = interface->members; member; member = member->next) {
            if (member->type != NODE_ALIAS) continue;
            ASTNode *binding = associated_member(block->data.impl.methods,member->data.alias.name);
            if (!binding) {
                parser_report_error_code(p,STILL_E_TYPE,"missing associated type '%s'",member->data.alias.name);
                return 1;
            }
            call->data_type->arguments[call->data_type->argument_count++] = binding->data_type;
        }
    }
    return 1;
}

void parser_validate_requirements(Parser *p, TypeRequirement *requirements, const char *module) {
    for (TypeRequirement *required = requirements; required; required = required->next) {
        if (required->is_fn_bound || required->is_lambda_bound) continue;
        if (!interface_visible(find_interface(p, required->interface_name), module))
            parser_report_error_code(p, STILL_E_TYPE, "unknown or private interface constraint '%s'", required->interface_name);
    }
}

void parser_validate_interfaces(Parser *p) {
    const char *module = p->cur_module;
    for (ParserInterfaceTypeUse *use = p->interface_type_uses; use && !p->had_error; use = use->next) {
        p->cur_module = use->module;
        ParserInterface *interface = dynamic_interface(p,use->type->name);
        ASTNode bindings = {0};
        if (interface) dynamic_bindings(p,interface,use->type,&bindings);
    }
    p->cur_module = module;
    for (int i = 0; i < p->generic_impl_count && !p->had_error; ++i) {
        ASTNode *block = p->generic_impls[i].node;
        const char *name = block->data.impl.interface_name;
        if (name && !interface_visible(find_interface(p, name), block->module_name))
            parser_report_error_code(p, STILL_E_TYPE, "unknown or private interface '%s'", name);
        parser_validate_requirements(p, block->data.impl.requirements, block->module_name);
        for (int j = 0; name && j < i; ++j) {
            ASTNode *prior = p->generic_impls[j].node;
            if (!prior->data.impl.interface_name || strcmp(name, prior->data.impl.interface_name) ||
                strcmp(block->data.impl.struct_name, prior->data.impl.struct_name)) continue;
            TypeRequirement *a = block->data.impl.requirements, *b = prior->data.impl.requirements;
            if (parser_requirements_include(a, b) && parser_requirements_include(b, a)) parser_report_error_code(p, STILL_E_SCOPE,
                "overlapping implementations of '%s' for '%s'", name, block->data.impl.struct_name);
        }
    }
    for (int i = 0; i < p->checked_impl_count && !p->had_error; ++i) {
        ASTNode *block = p->checked_impls[i];
        ParserInterface *interface = find_interface(p, block->data.impl.interface_name);
        if (!interface_visible(interface, block->module_name)) {
            parser_report_error_code(p, STILL_E_TYPE, "unknown or private interface '%s'", block->data.impl.interface_name);
            break;
        }
        for (ASTNode *member = block->data.impl.methods; member; member = member->next) {
            if (member->type != NODE_ALIAS) continue;
            const char *name = member->data.alias.name;
            if (!associated_member(interface->members, name))
                parser_report_error_code(p, STILL_E_TYPE, "unknown associated type '%s' in interface '%s'", name, interface->name);
            for (ASTNode *prior = block->data.impl.methods; prior != member; prior = prior->next)
                if (prior->type == NODE_ALIAS && !strcmp(prior->data.alias.name, name))
                    parser_report_error_code(p, STILL_E_SCOPE, "duplicate associated type binding '%s'", name);
        }
        for (ASTNode *required = interface->members; required && !p->had_error; required = required->next) {
            if (required->type == NODE_CONST_DECL) {
                const char *name = required->data.var_decl.name;
                const char *qualified = parser_qualified_name(p, block->data.impl.struct_name, "__", name);
                int matches = 0;
                for (ASTNode *member = block->data.impl.methods; member; member = member->next) {
                    if (member->type != NODE_VAR_DECL || !member->data.var_decl.is_const ||
                        strcmp(qualified, member->data.var_decl.name)) continue;
                    ASTNode *init = member->data.var_decl.init;
                    if (member->data_type->kind == TYPE_U64 && init && init->type == NODE_LITERAL &&
                        init->data_type->kind >= TYPE_I8 && init->data_type->kind <= TYPE_U64 &&
                        (init->data_type->kind == TYPE_U64 || init->data.literal.i64_val >= 0))
                        ++matches;
                }
                if (matches != 1)
                    parser_report_error_code(p, STILL_E_TYPE, "impl of '%s' must supply one u64 constant '%s'",
                                             interface->name, name);
                continue;
            }
            if (required->type == NODE_ALIAS) {
                if (!associated_member(block->data.impl.methods, required->data.alias.name))
                    parser_report_error_code(p, STILL_E_TYPE, "missing associated type '%s' for interface '%s'",
                        required->data.alias.name, interface->name);
                continue;
            }
            const char *name = required->data.func.name + strlen(interface->name) + 2;
            const char *qualified = parser_qualified_name(p, block->data.impl.struct_name, "__", name);
            int found = 0;
            ASTNode *matched_method = NULL;
            for (ASTNode *method = block->data.impl.methods; method; method = method->next)
                if (method->type == NODE_FUNC_DECL && !strcmp(method->data.func.name, qualified) &&
                    matches_requirement(p, interface, block, required, method)) {
                    matched_method = method;
                    ++found;
                }
            if (found != 1) {
                parser_report_error_code(p, STILL_E_TYPE, "impl of '%s' requires one matching method '%s'",
                    interface->name, name);
            } else if (required->data.func.has_explicit_effects && matched_method) {
                if (!matched_method->data.func.has_explicit_effects) {
                    matched_method->data.func.has_explicit_effects = 1;
                    matched_method->data.func.effect_mask = required->data.func.effect_mask;
                }
            }
        }
    }
}
