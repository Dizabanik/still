#include "internal.h"

int parser_keyword(Parser *p, const char *word) {
    return p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, word);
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

int parser_impl_applies(Parser *p, ASTNode *block, Type **arguments) {
    for (int i = 0; i < block->data.impl.type_param_count; ++i) {
        const char *interface = block->data.impl.requirements[i];
        if (!interface) continue;
        Type *type = arguments[i];
        if (type->kind != TYPE_STRUCT || !type->name) return 0;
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
    return result;
}

static int matches_requirement(Parser *p, ParserInterface *interface, ASTNode *block,
                               ASTNode *required, ASTNode *provided) {
    if (!wky_types_same(resolve_requirement(p, interface, block, required->data.func.ret_type),
        provided->data.func.ret_type)) return 0;
    if (!provided->data.func.has_receiver || provided->data.func.is_drip) return 0;
    if ((!required->data.func.is_unsafe && provided->data.func.is_unsafe) ||
        (required->data.func.is_pure && !provided->data.func.is_pure) ||
        (required->data.func.is_noalloc && !provided->data.func.is_noalloc) ||
        (required->data.func.is_nocapture && !provided->data.func.is_nocapture)) return 0;
    ASTNode *argument = provided->data.func.args;
    for (ASTNode *expect = required->data.func.args; expect; expect = expect->next) {
        if (!argument || (!required->data.func.is_unsafe &&
            expect->data_type->borrowed != argument->data_type->borrowed) ||
            (expect != required->data.func.args && strcmp(expect->data.var_decl.name, argument->data.var_decl.name)) ||
            !wky_types_same(resolve_requirement(p, interface, block, expect->data_type), argument->data_type)) return 0;
        argument = argument->next;
    }
    return !argument;
}

void parser_validate_interfaces(Parser *p) {
    for (int i = 0; i < p->generic_impl_count && !p->had_error; ++i) {
        ASTNode *block = p->generic_impls[i].node;
        const char *name = block->data.impl.interface_name;
        if (name && !interface_visible(find_interface(p, name), block->module_name))
            parser_report_error_code(p, STILL_E_TYPE, "unknown or private interface '%s'", name);
        for (int j = 0; j < block->data.impl.type_param_count; ++j) {
            const char *requirement = block->data.impl.requirements[j];
            if (requirement && !interface_visible(find_interface(p, requirement), block->module_name))
                parser_report_error_code(p, STILL_E_TYPE, "unknown or private interface constraint '%s'", requirement);
        }
        for (int j = 0; name && j < i; ++j) {
            ASTNode *prior = p->generic_impls[j].node;
            if (!prior->data.impl.interface_name || strcmp(name, prior->data.impl.interface_name) ||
                strcmp(block->data.impl.struct_name, prior->data.impl.struct_name)) continue;
            int same = 1;
            for (int k = 0; k < block->data.impl.type_param_count; ++k) {
                const char *a = block->data.impl.requirements[k], *b = prior->data.impl.requirements[k];
                if (a != b && (!a || !b || strcmp(a, b))) same = 0;
            }
            if (same) parser_report_error_code(p, STILL_E_SCOPE,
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
            if (required->type == NODE_ALIAS) {
                if (!associated_member(block->data.impl.methods, required->data.alias.name))
                    parser_report_error_code(p, STILL_E_TYPE, "missing associated type '%s' for interface '%s'",
                        required->data.alias.name, interface->name);
                continue;
            }
            const char *name = required->data.func.name + strlen(interface->name) + 2;
            const char *qualified = parser_qualified_name(p, block->data.impl.struct_name, "__", name);
            int found = 0;
            for (ASTNode *method = block->data.impl.methods; method; method = method->next)
                if (method->type == NODE_FUNC_DECL && !strcmp(method->data.func.name, qualified) &&
                    matches_requirement(p, interface, block, required, method)) ++found;
            if (found != 1)
                parser_report_error_code(p, STILL_E_TYPE, "impl of '%s' requires one matching method '%s'",
                    interface->name, name);
        }
    }
}
