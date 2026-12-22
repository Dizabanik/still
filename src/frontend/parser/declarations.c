#include "internal.h"

/* Unused templates still have to be valid declarations. Concrete layouts are
 * checked again before LLVM type bodies are created. */
static ASTNode *template_structure(Parser *p, const char *name) {
    for (int i=0; i<p->generic_struct_count; ++i)
        if (!strcmp(p->generic_structs[i].name,name)) return p->generic_structs[i].node;
    for (int i=0; i<p->struct_name_count; ++i)
        if (!strcmp(p->struct_names[i],name)) return p->struct_nodes[i];
    return NULL;
}

static void template_layout(Parser *p, Type *type, ASTNode **path, size_t depth, size_t capacity) {
    if (!type || p->had_error) return;
    if (type->kind==TYPE_ARRAY || type->kind==TYPE_OPTION || type->kind==TYPE_RESULT) {
        template_layout(p,type->inner,path,depth,capacity);
        template_layout(p,type->error,path,depth,capacity);
    } else if (type->kind==TYPE_STRUCT && type->name) {
        if (depth && !type->argument_count) {
            ASTNode *owner = path[depth - 1];
            for (int i = 0; i < owner->data.struct_decl.type_param_count; ++i)
                if (!strcmp(type->name, owner->data.struct_decl.type_params[i])) return;
        }
        if (type->argument_count && !strcmp(type->name, "$$tuple")) {
            for (int i = 0; i < type->argument_count; ++i)
                template_layout(p, type->arguments[i], path, depth, capacity);
            return;
        }
        ASTNode *node=template_structure(p,type->name);
        if (!node) return; // A symbolic parameter or a type checked during specialization.
        for (size_t i=0; i<depth; ++i)
            if (path[i]==node) {
                parser_report_error_code(p,STILL_E_TYPE,"recursive value layout for generic struct '%s' has no finite size",node->data.struct_decl.name);
                return;
            }
        if (depth>=capacity) { parser_report_error_code(p,STILL_E_TYPE,"recursive aggregate layout"); return; }
        path[depth++]=node;
        for (ASTNode *field=node->data.struct_decl.fields; field; field=field->next)
            template_layout(p,field->data_type,path,depth,capacity);
    }
}

static void validate_type_applications(Parser *p, Type *type) {
    if (!type || p->had_error) return;
    if (type->kind == TYPE_STRUCT && type->argument_count && strcmp(type->name, "$$tuple")) {
        ASTNode *structure = template_structure(p, type->name);
        if (!structure || !structure->data.struct_decl.type_param_count) {
            parser_report_error_code(p, STILL_E_TYPE, "unknown generic struct '%s'", type->name);
            return;
        }
        if (structure->data.struct_decl.type_param_count != type->argument_count) {
            parser_report_error_code(p, STILL_E_ARITY, "wrong number of type arguments for '%s'", type->name);
            return;
        }
    }
    for (int i = 0; i < type->argument_count; ++i) validate_type_applications(p, type->arguments[i]);
    validate_type_applications(p, type->inner);
    validate_type_applications(p, type->error);
}

static void unique_parameters(Parser *p, char **names, int count) {
    for (int i=0; i<count; ++i)
        for (int j=0; j<i; ++j)
            if (!strcmp(names[i],names[j]))
                parser_report_error_code(p,STILL_E_SCOPE,"duplicate type parameter '%s'",names[i]);
}

static int same_parameters(Parser *p, ParserGenericImpl *left, ParserGenericImpl *right, ASTNode *a, ASTNode *b) {
    Type symbolic[8]={0}, *renamed[8];
    if (left->type_param_count!=right->type_param_count) return 0;
    for (int i=0; i<left->type_param_count; ++i) {
        symbolic[i]=(Type){.kind=TYPE_STRUCT,.name=left->type_params[i]};
        renamed[i]=&symbolic[i];
    }
    a=a->data.func.args; b=b->data.func.args;
    while (a && b) {
        Type *type=parser_clone_and_subst_type(p->arena,b->data_type,right->type_param_count,
            right->type_params,renamed,NULL,NULL);
        if (!wky_types_same(a->data_type,type)) return 0;
        a=a->next; b=b->next;
    }
    return !a && !b;
}

static int same_opt_str(const char *a, const char *b) {
    if (!a && !b) return 1;
    if (!a || !b) return 0;
    return strcmp(a, b) == 0;
}

static int same_concrete_params(ASTNode *a, ASTNode *b) {
    ASTNode *pa = a->data.func.args;
    ASTNode *pb = b->data.func.args;
    while (pa && pb) {
        if (!wky_types_same(pa->data_type, pb->data_type)) return 0;
        pa = pa->next;
        pb = pb->next;
    }
    return !pa && !pb;
}

void parser_validate_declarations(Parser *p, ASTNode *program) {
    size_t capacity=(size_t)p->struct_name_count+p->generic_struct_count+1;
    ASTNode **path=arena_alloc(p->arena,sizeof(*path)*capacity);
    for (int i=0; i<p->generic_struct_count && !p->had_error; ++i) {
        ASTNode *node=p->generic_structs[i].node;
        const char *name=p->generic_structs[i].name;
        unique_parameters(p,p->generic_structs[i].type_params,p->generic_structs[i].type_param_count);
        for (int j=0; j<i; ++j)
            if (!strcmp(name,p->generic_structs[j].name))
                parser_report_error_code(p,STILL_E_SCOPE,"duplicate generic struct '%s'",name);
        for (int j=0; j<p->struct_name_count; ++j)
            if (!strcmp(name,p->struct_names[j]))
                parser_report_error_code(p,STILL_E_SCOPE,"duplicate type declaration '%s'",name);
        for (ASTNode *field=node->data.struct_decl.fields; field; field=field->next) {
            validate_type_applications(p, field->data_type);
            for (ASTNode *previous=node->data.struct_decl.fields; previous!=field; previous=previous->next)
                if (!strcmp(field->data.var_decl.name,previous->data.var_decl.name))
                    parser_report_error_code(p,STILL_E_SCOPE,"duplicate field '%s' on generic struct '%s'",field->data.var_decl.name,name);
        }
        Type type={.kind=TYPE_STRUCT,.name=(char*)name};
        template_layout(p,&type,path,0,capacity);
    }
    for (int i=0; i<p->generic_impl_count && !p->had_error; ++i) {
        ParserGenericImpl *impl=&p->generic_impls[i];
        unique_parameters(p,impl->type_params,impl->type_param_count);
        ASTNode *structure=template_structure(p,impl->struct_name);
        if (!structure || structure->data.struct_decl.type_param_count!=impl->type_param_count) {
            parser_report_error_code(p,STILL_E_ARITY,"generic impl type parameters must match struct '%s'",impl->struct_name); break;
        }
        for (ASTNode *member = impl->node->data.impl.methods; member; member = member->next) {
            validate_type_applications(p, member->data_type);
            if (member->type == NODE_FUNC_DECL) {
                validate_type_applications(p, member->data.func.ret_type);
                for (ASTNode *arg = member->data.func.args; arg; arg = arg->next)
                    validate_type_applications(p, arg->data_type);
            }
        }
        for (ASTNode *method=impl->node->data.impl.methods; method; method=method->next)
            for (int j=0; j<=i; ++j) {
                ParserGenericImpl *other=&p->generic_impls[j];
                if (strcmp(other->struct_name,impl->struct_name)) continue;
                int conditional = impl->node->data.impl.requirements || other->node->data.impl.requirements;
                if (conditional && j != i) continue; // check overlap on concrete instantiation
                for (ASTNode *previous=other->node->data.impl.methods; previous; previous=previous->next) {
                    if (previous==method) break;
                    int duplicate=method->type==NODE_FUNC_DECL && previous->type==NODE_FUNC_DECL &&
                        !strcmp(method->data.func.name,previous->data.func.name) && same_parameters(p,impl,other,method,previous);
                    duplicate |= method->type==NODE_VAR_DECL && previous->type==NODE_VAR_DECL &&
                        !strcmp(method->data.var_decl.name,previous->data.var_decl.name);
                    if (duplicate) parser_report_error_code(p,STILL_E_SCOPE,"duplicate generic impl member on '%s'",impl->struct_name);
                }
            }
    }

    for (ASTNode *block = program->next; block && !p->had_error; block = block->next) {
        if (block->type != NODE_IMPL_BLOCK) continue;
        const char *name = block->data.impl.struct_name;
        ASTNode *structure = template_structure(p, name);
        if (!structure || structure->data.struct_decl.type_param_count || structure->data.struct_decl.is_opaque) {
            p->had_error = 1;
            still_diag_error_node(STILL_E_TYPE, p->lexer->filename, block,
                "impl target '%s' must name a concrete struct with a definition", name);
        }
    }

    /* Duplicate concrete top-level struct, function, and impl-method definitions.
     * Functions/methods with the same name and DIFFERENT parameter types remain
     * valid overloads (preserving both function overloading and operator overloading). */
    for (ASTNode *cur = program->next; cur && !p->had_error; cur = cur->next) {
        if (cur->type == NODE_STRUCT_DECL && !cur->data.struct_decl.type_param_count &&
            !cur->data.struct_decl.is_opaque) {
            for (ASTNode *prev = program->next; prev && prev != cur; prev = prev->next) {
                if (prev->type == NODE_STRUCT_DECL && !prev->data.struct_decl.type_param_count &&
                    !prev->data.struct_decl.is_opaque &&
                    same_opt_str(prev->module_name, cur->module_name) &&
                    !strcmp(prev->data.struct_decl.name, cur->data.struct_decl.name)) {
                    p->had_error = 1;
                    still_diag_error_node(STILL_E_SCOPE, p->lexer->filename, cur,
                        "duplicate struct declaration '%s'", cur->data.struct_decl.name);
                    break;
                }
            }
        } else if (cur->type == NODE_FUNC_DECL && !cur->data.func.type_param_count) {
            for (ASTNode *prev = program->next; prev && prev != cur; prev = prev->next) {
                if (prev->type == NODE_FUNC_DECL && !prev->data.func.type_param_count &&
                    same_opt_str(prev->module_name, cur->module_name) &&
                    !strcmp(prev->data.func.name, cur->data.func.name) &&
                    same_concrete_params(prev, cur)) {
                    p->had_error = 1;
                    still_diag_error_node(STILL_E_SCOPE, p->lexer->filename, cur,
                        "duplicate function definition '%s' with identical parameter types",
                        cur->data.func.name);
                    break;
                }
            }
        } else if (cur->type == NODE_IMPL_BLOCK && !cur->data.impl.type_param_count) {
            for (ASTNode *m = cur->data.impl.methods; m && !p->had_error; m = m->next) {
                if (m->type != NODE_FUNC_DECL || m->data.func.type_param_count) continue;
                for (ASTNode *ob = program->next; ob && !p->had_error; ob = ob->next) {
                    if (ob->type != NODE_IMPL_BLOCK || ob->data.impl.type_param_count) {
                        if (ob == cur) break;
                        continue;
                    }
                    if (!same_opt_str(ob->module_name, cur->module_name) ||
                        strcmp(ob->data.impl.struct_name, cur->data.impl.struct_name) != 0 ||
                        !same_opt_str(ob->data.impl.interface_name, cur->data.impl.interface_name)) {
                        if (ob == cur) break;
                        continue;
                    }
                    for (ASTNode *pm = ob->data.impl.methods; pm; pm = pm->next) {
                        if (pm == m) break;
                        if (pm->type == NODE_FUNC_DECL && !pm->data.func.type_param_count &&
                            !strcmp(pm->data.func.name, m->data.func.name) &&
                            same_concrete_params(pm, m)) {
                            p->had_error = 1;
                            still_diag_error_node(STILL_E_SCOPE, p->lexer->filename, m,
                                "duplicate method '%s' on '%s' with identical parameter types",
                                m->data.func.name, cur->data.impl.struct_name);
                            break;
                        }
                    }
                    if (ob == cur) break;
                }
            }
        }
    }
}
