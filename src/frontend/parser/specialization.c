#include "internal.h"

void parser_merge_specialization(Parser *p, const char *type_name) {
    // All candidate headers are present before function bodies are parsed.
    // Replace duplicate slots only when one explicitly specializes a
    // declaration with strictly weaker requirements.
    for (ASTNode *candidate = p->program->next; candidate; candidate = candidate->next) {
        if (candidate->type != NODE_IMPL_BLOCK || strcmp(candidate->data.impl.struct_name,type_name) ||
            candidate->data.impl.interface_name) continue;
        for (ASTNode *other = p->program->next; other != candidate; other = other->next) {
            if (other->type != NODE_IMPL_BLOCK || strcmp(other->data.impl.struct_name,type_name) ||
                other->data.impl.interface_name ||
                (!other->data.impl.is_specialization && !candidate->data.impl.is_specialization)) continue;
            TypeRequirement *a = candidate->data.impl.requirements, *b = other->data.impl.requirements;
            int a_includes_b = parser_requirements_include(a,b);
            int b_includes_a = parser_requirements_include(b,a);
            ASTNode *winner = NULL, *loser = NULL;
            if (candidate->data.impl.is_specialization && a_includes_b && !b_includes_a) {
                winner = candidate; loser = other;
            } else if (other->data.impl.is_specialization && b_includes_a && !a_includes_b) {
                winner = other; loser = candidate;
            }
            if (!winner) continue;
            ASTNode **link = &loser->data.impl.methods;
            while (*link) {
                ASTNode *method = *link;
                int replaced = 0;
                if (method->type == NODE_FUNC_DECL && !method->data.func.is_destructor) {
                    for (ASTNode *replacement = winner->data.impl.methods; replacement; replacement = replacement->next) {
                        if (replacement->type != NODE_FUNC_DECL || replacement->data.func.is_destructor ||
                            strcmp(method->data.func.name,replacement->data.func.name)) continue;
                        ASTNode *x = method->data.func.args, *y = replacement->data.func.args;
                        while (x && y && wky_types_same(x->data_type,y->data_type)) { x=x->next; y=y->next; }
                        if (x || y) continue;
                        if (!wky_types_same(method->data.func.ret_type,replacement->data.func.ret_type) ||
                            method->data.func.is_unsafe != replacement->data.func.is_unsafe ||
                            method->data.func.is_pure != replacement->data.func.is_pure ||
                            method->data.func.is_noalloc != replacement->data.func.is_noalloc ||
                            method->data.func.is_nocapture != replacement->data.func.is_nocapture ||
                            method->data.func.is_drip != replacement->data.func.is_drip ||
                            method->data.func.has_receiver != replacement->data.func.has_receiver ||
                            method->is_pub != replacement->is_pub) {
                            parser_report_error_code(p,STILL_E_TYPE,"specialized method must preserve its signature, visibility and effects");
                            return;
                        }
                        x = method->data.func.args; y = replacement->data.func.args;
                        for (; x; x = x->next, y = y->next) {
                            if (strcmp(x->data.var_decl.name,y->data.var_decl.name)) {
                                parser_report_error_code(p,STILL_E_TYPE,"specialized method must preserve parameter labels");
                                return;
                            }
                            if (parser_effective_parameter_mode(x, x->data_type) !=
                                parser_effective_parameter_mode(y, y->data_type)) {
                                parser_report_error_code(p, STILL_E_TYPE, "specialized method must preserve parameter access modes");
                                return;
                            }
                        }
                        replaced = 1;
                        break;
                    }
                }
                if (!replaced) { link = &method->next; continue; }
                *link = method->next;
                for (int i = 0; i < p->fn_sig_count; ++i)
                    if (p->fn_sigs[i].declaration == method) {
                        memmove(&p->fn_sigs[i], &p->fn_sigs[i+1],
                            (p->fn_sig_count-i-1)*sizeof(*p->fn_sigs));
                        --p->fn_sig_count;
                        break;
                    }
            }
        }
    }
}
