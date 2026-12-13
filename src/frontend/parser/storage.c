#include "internal.h"
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int wky_parser_reserve(Parser *p, void **data, int *capacity, int need, size_t element_size) {
    if (need <= *capacity) return 1;
    int next = *capacity ? *capacity : 16;
    while (next < need) {
        if (next > INT_MAX / 2) { fputs("still: too many declarations\n", stderr); exit(1); }
        next *= 2;
    }
    if ((size_t)next > SIZE_MAX / element_size) { fputs("still: declaration size overflow\n", stderr); exit(1); }
    void *grown = arena_alloc(p->arena, (size_t)next * element_size);
    if (*data) memcpy(grown, *data, (size_t)*capacity * element_size);
    *data = grown; *capacity = next;
    return 1;
}

char *parser_qualified_name(Parser *p, const char *left, const char *separator, const char *right) {
    size_t length=strlen(left)+strlen(separator)+strlen(right)+1;
    char *result=arena_alloc(p->arena,length);
    snprintf(result,length,"%s%s%s",left,separator,right);
    return result;
}

ASTNode *parser_associated_constant(Parser *p, const char *name) {
    for (int i=p->associated_constant_count-1; i>=0; --i)
        if (!strcmp(p->associated_constants[i].name,name)) return p->associated_constants[i].node;
    return NULL;
}

void parser_register_impl_member(Parser *p, ASTNode *member) {
    if (member->type==NODE_FUNC_DECL) {
        int count=0;
        for (ASTNode *arg=member->data.func.args; arg; arg=arg->next) ++count;
        PARSER_GROW(p,fn_sigs,p->fn_sig_count+1);
        p->fn_sigs[p->fn_sig_count++]=(ParserSignature){member->data.func.name,
            member->data.func.ret_type,member->data.func.args,member,count};
    } else if (member->type==NODE_VAR_DECL && member->data.var_decl.is_const) {
        PARSER_GROW(p,associated_constants,p->associated_constant_count+1);
        p->associated_constants[p->associated_constant_count++]=(ParserDeclaration){member->data.var_decl.name,member};
    } else return;
    PARSER_GROW(p,decls,p->decl_count+1);
    p->decls[p->decl_count++]=(ParserDeclaration){member->type==NODE_FUNC_DECL ?
        member->data.func.name : member->data.var_decl.name,member};
}
