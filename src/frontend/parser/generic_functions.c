#include "internal.h"

static int infer_types(Parser *p, ASTNode *function, Type *formal, Type *actual, Type **bindings) {
    if (!formal) return 1;
    if (formal->kind == TYPE_STRUCT && formal->name && !formal->argument_count) {
        for (int i = 0; i < function->data.func.type_param_count; ++i) {
            if (strcmp(formal->name, function->data.func.type_params[i])) continue;
            if (!actual) return 0;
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
        } else if (formal->kind == TYPE_CALLBACK) {
            if (actual && actual->kind == TYPE_CALLBACK && formal->argument_count == actual->argument_count)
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
    for (int i = 0; i < parameters; ++i)
        if (!bindings[i]) {
            parser_report_error_code(p, STILL_E_TYPE, "cannot infer type parameter '%s'", function->data.func.type_params[i]);
            return;
        }

    ASTNode *instance = NULL;
    for (int i = 0; i < p->function_instance_count; ++i) {
        ParserFunctionInstance *entry = &p->function_instances[i];
        if (entry->template != function) continue;
        int j = 0;
        while (j < parameters && wky_types_same(entry->arguments[j], bindings[j])) ++j;
        if (j == parameters) { instance = entry->function; break; }
    }
    if (!instance) {
        if (p->specialization_depth >= 64 || p->function_instance_count >= 4096) {
            parser_report_error_code(p, STILL_E_TYPE, "generic function specialization exceeds the compiler limit");
            return;
        }
        ++p->specialization_depth;
        parser_validate_requirements(p, function->data.func.requirements, function->module_name);
        if (!p->had_error && !parser_requirements_apply(p, function->data.func.requirements, bindings))
            parser_report_error_code(p, STILL_E_TYPE, "type arguments for '%s' do not satisfy its interface constraints", name);
        if (!p->had_error) instance = parser_instantiate_function(p, function, bindings);
        --p->specialization_depth;
        if (p->had_error) return;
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
