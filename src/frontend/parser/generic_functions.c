#include "internal.h"

static int infer_value(Parser *p, ASTNode *function, const ValueExpr *expr, uint64_t value,
                       Type **bindings) {
    if (!expr || expr->kind != VALUE_PARAMETER) return 1;
    for (int i = 0; i < function->data.func.type_param_count; ++i) {
        if (strcmp(function->data.func.type_params[i], expr->key)) continue;
        if (!(function->data.func.value_parameters & (1u << i))) return 0;
        if (bindings[i]) return bindings[i]->is_const_param && bindings[i]->const_val == value;
        bindings[i] = arena_alloc(p->arena, sizeof(*bindings[i]));
        *bindings[i] = (Type){.kind = TYPE_U64, .is_const_param = 1, .const_val = value};
        return 1;
    }
    return 0;
}

static int infer_types(Parser *p, ASTNode *function, Type *formal, Type *actual, Type **bindings) {
    if (!formal) return 1;
    if (formal->is_const_param)
        return actual && actual->is_const_param && !actual->value_expr &&
            (formal->value_expr ? infer_value(p, function, formal->value_expr, actual->const_val, bindings)
                                : formal->const_val == actual->const_val);
    if (formal->kind == TYPE_ARRAY || formal->kind == TYPE_SIMD) {
        if (!actual || actual->kind != formal->kind || actual->value_expr) return 0;
        if (formal->value_expr) {
            if (!infer_value(p, function, formal->value_expr, (uint64_t)actual->array_len, bindings)) return 0;
        } else if (formal->array_len != actual->array_len) return 0;
    }
    if (formal->kind == TYPE_STRUCT && formal->name && !formal->argument_count) {
        for (int i = 0; i < function->data.func.type_param_count; ++i) {
            if (strcmp(formal->name, function->data.func.type_params[i])) continue;
            if (!actual || actual->is_const_param || (function->data.func.value_parameters & (1u << i))) return 0;
            if (bindings[i]) return wky_types_same(bindings[i], actual);
            bindings[i] = actual;
            return 1;
        }
    }
    if (formal->kind == TYPE_ALIAS) return 1; // projections constrain types after inference
    if (formal->argument_count) {
        Type **arguments = NULL;
        if (formal->kind == TYPE_INTERFACE_BOX || formal->kind == TYPE_INTERFACE_VIEW) {
            if (actual && formal->kind == actual->kind && !strcmp(formal->name,actual->name) &&
                formal->argument_count == actual->argument_count) arguments = actual->arguments;
        } else if (formal->kind == TYPE_CALLBACK || formal->kind == TYPE_BOX_LAMBDA) {
            if (actual && actual->kind == formal->kind && formal->argument_count == actual->argument_count)
                arguments = actual->arguments;
        } else {
            arguments = parser_type_arguments(p, actual, formal->name, formal->argument_count);
        }
        if (!arguments) return 0;
        for (int i = 0; i < formal->argument_count; ++i)
            if (!infer_types(p, function, formal->arguments[i], arguments[i], bindings)) return 0;
    }
    return infer_types(p, function, formal->inner, actual ? actual->inner : NULL, bindings) &&
        infer_types(p, function, formal->error, actual ? actual->error : NULL, bindings);
}

void parser_specialize_call(Parser *p, ASTNode *call) {
    ASTNode *callee = call->data.call.callee;
    if (!p->generic_function_count || !callee || callee->type != NODE_VAR_REF) return;
    const char *name = callee->data.var_ref.name;
    ASTNode *function = NULL;
    for (int i = 0; i < p->generic_function_count; ++i) {
        ASTNode *candidate = p->generic_functions[i];
        if (!strcmp(candidate->data.func.name, name) &&
            (!callee->data.var_ref.import_module ||
             (candidate->module_name && !strcmp(candidate->module_name, callee->data.var_ref.import_module)))) {
            function = candidate;
            break;
        }
    }
    if (!function) return;
    // Symbolic defaults are read again under concrete bindings, and
    // declaration initializers can omit the body pass entirely.
    if (p->type_parameter_count && !p->type_bindings) return;
    if (p->declarations_only) {
        parser_report_error_code(p, STILL_E_TYPE,
            "call explicitly generic functions from a function body");
        return;
    }
    if (!wky_member_visible(function, p->cur_module)) {
        parser_report_error_code(p, STILL_E_SCOPE, "private generic function '%s'", name);
        return;
    }

    Type *bindings[8] = {0};
    int explicit_count = callee->data.var_ref.generic_argument_count;
    if (explicit_count && explicit_count != function->data.func.type_param_count) {
        parser_report_error_code(p, STILL_E_ARITY, "generic function '%s' expects %d generic arguments",
                                 name, function->data.func.type_param_count);
        return;
    }
    for (int i = 0; i < explicit_count; ++i) {
        Type *argument = callee->data.var_ref.generic_arguments[i];
        if (!!(function->data.func.value_parameters & (1u << i)) != argument->is_const_param ||
            (argument->is_const_param && argument->value_expr)) {
            parser_report_error_code(p, STILL_E_TYPE, "wrong generic argument kind at position %d for '%s'", i + 1, name);
            return;
        }
        bindings[i] = argument;
    }
    ASTNode *position = call->data.call.args;
    int count = 0;
    for (ASTNode *formal = function->data.func.args; formal; formal = formal->next, ++count) {
        ASTNode *argument = NULL;
        for (ASTNode *arg = call->data.call.args; arg; arg = arg->next)
            if (arg->has_arg_label && !strcmp(arg->arg_label, formal->data.var_decl.name)) {
                argument = arg;
                break;
            }
        if (!argument) {
            while (position && position->has_arg_label) position = position->next;
            argument = position;
            if (position) position = position->next;
        }
        if (!argument || !infer_types(p, function, formal->data_type,
                parser_deduce_node_type(p, argument), bindings)) {
            parser_report_error_code(p, STILL_E_TYPE, "cannot infer consistent type arguments for '%s'", name);
            return;
        }
    }
    int supplied = 0;
    for (ASTNode *arg = call->data.call.args; arg; arg = arg->next) ++supplied;
    if (supplied != count) {
        parser_report_error_code(p, STILL_E_ARITY, "generic function '%s' expects %d arguments", name, count);
        return;
    }
    int parameters = function->data.func.type_param_count;
    /* Infer any remaining generic parameters mentioned only in `where F: Fn(...)` or `lambda<...>` bounds. */
    for (int pass = 0; pass < 4; ++pass) {
        int inferred = 0;
        for (TypeRequirement *req = function->data.func.requirements; req; req = req->next) {
            if (req->is_lambda_bound) {
                if (parser_lambda_infer_from_bound(p, function, bindings[req->parameter], req, bindings))
                    inferred = 1;
                continue;
            }
            if (!req->is_fn_bound) continue;
            Type *actual = bindings[req->parameter];
            if (!actual || actual->kind != TYPE_CALLBACK || !actual->name) continue;
            if (actual->argument_count != req->fn_param_count) continue;
            int before = 0;
            for (int i = 0; i < parameters; ++i) if (bindings[i]) before++;
            for (int k = 0; k < req->fn_param_count; ++k)
                (void)infer_types(p, function, req->fn_params[k], actual->arguments[k], bindings);
            if (req->fn_ret && actual->inner)
                (void)infer_types(p, function, req->fn_ret, actual->inner, bindings);
            int after = 0;
            for (int i = 0; i < parameters; ++i) if (bindings[i]) after++;
            if (after > before) inferred = 1;
        }
        if (!inferred) break;
    }
    for (int i = 0; i < parameters; ++i)
        if (!bindings[i]) {
            parser_report_error_code(p, STILL_E_TYPE, "cannot infer generic parameter '%s'", function->data.func.type_params[i]);
            return;
        }

    ASTNode *instance = NULL;
    uint32_t erased_mask = 0u;
    for (int i = 0; i < p->function_instance_count; ++i) {
        ParserFunctionInstance *entry = &p->function_instances[i];
        if (entry->template != function) continue;
        int j = 0;
        while (j < parameters && wky_types_same(entry->arguments[j], bindings[j])) ++j;
        if (j == parameters) {
            instance = entry->function;
            erased_mask = entry->erased_fn_params_mask;
            break;
        }
    }
    if (!instance) {
        if (p->specialization_depth >= 64 || p->function_instance_count >= 4096) {
            parser_report_error_code(p, STILL_E_TYPE, "generic function specialization exceeds the compiler limit");
            return;
        }
        ++p->specialization_depth;
        parser_validate_requirements(p, function->data.func.requirements, function->module_name);
        if (!p->had_error && !parser_requirements_apply_fn(p, function->data.func.requirements, bindings, function)) {
            int has_fn = 0, has_lam = 0;
            for (TypeRequirement *rq = function->data.func.requirements; rq; rq = rq->next) {
                if (rq->is_fn_bound) has_fn = 1;
                if (rq->is_lambda_bound) has_lam = 1;
            }
            parser_report_error_code(p, STILL_E_TYPE,
                                     has_lam ? "type arguments for '%s' do not satisfy its lambda constraints"
                                     : (has_fn ? "type arguments for '%s' do not satisfy its Fn constraints"
                                               : "type arguments for '%s' do not satisfy its interface constraints"),
                                     name);
        }
        if (!p->had_error) instance = parser_instantiate_function(p, function, bindings);
        if (instance && p->function_instance_count > 0)
            erased_mask = p->function_instances[p->function_instance_count - 1].erased_fn_params_mask;
        --p->specialization_depth;
        if (p->had_error || !instance) return;
    }
    if (erased_mask) {
        ASTNode *kept_head = NULL, **kept_tail = &kept_head;
        ASTNode *pos = call->data.call.args;
        int fi = 0;
        for (ASTNode *formal = function->data.func.args; formal; formal = formal->next, ++fi) {
            ASTNode *arg = NULL;
            for (ASTNode *a = call->data.call.args; a; a = a->next)
                if (a->has_arg_label && !strcmp(a->arg_label, formal->data.var_decl.name)) {
                    arg = a;
                    break;
                }
            if (!arg) {
                while (pos && pos->has_arg_label) pos = pos->next;
                arg = pos;
                if (pos) pos = pos->next;
            }
            if (arg && (fi >= 32 || !(erased_mask & (1u << fi)))) {
                ASTNode *ac = arena_alloc(p->arena, sizeof(*ac));
                *ac = *arg;
                ac->next = NULL;
                *kept_tail = ac;
                kept_tail = &ac->next;
            }
        }
        call->data.call.args = kept_head;
    }
    callee->data.var_ref.name = instance->data.func.name;
    call->data_type = instance->data.func.ret_type;
}

void parser_validate_generic_functions(Parser *p) {
    for (int i = 0; i < p->generic_function_count && !p->had_error; ++i) {
        ASTNode *function = p->generic_functions[i];
        const char *name = function->data.func.name;
        if (parser_fn_sig_known(p, name)) {
            parser_report_error_code(p, STILL_E_SCOPE, "explicit generic functions cannot share the name '%s'", name);
            return;
        }
        for (int j = 0; j < i; ++j)
            if (!strcmp(p->generic_functions[j]->data.func.name, name)) {
                parser_report_error_code(p, STILL_E_SCOPE, "duplicate explicitly generic function '%s'", name);
                return;
            }
        parser_validate_requirements(p, function->data.func.requirements, function->module_name);
    }
}
