#include "internal.h"

/* Parse declaration headers once, then bodies with every signature available.
 * Generic bodies are cloned only after their template has been materialized. */
void parser_defer_body(Parser *p, ASTNode *function) {
    ParserBody *body=arena_alloc(p->arena,sizeof(*body));
    body->lexer=*p->lexer; body->current=p->cur; body->previous=p->prev;
    body->module=p->cur_module; function->data.func.body_tokens=body;
    if (p->cur.type!=TOK_LBRACE) { parser_report_error(p,"Expected '{' before function body"); return; }
    unsigned depth=0;
    do {
        if (p->cur.type==TOK_LBRACE) ++depth;
        else if (p->cur.type==TOK_RBRACE) --depth;
        parser_advance(p);
    } while (depth && !p->had_error && p->cur.type!=TOK_EOF);
    if (depth && !p->had_error) parser_report_error(p,"Expected '}' to close function body");
}

void parser_materialize_body(Parser *p, ASTNode *function) {
    ParserBody *body=function->data.func.body_tokens;
    if (function->data.func.body || !body || p->had_error) return;
    if (body->parsing) { parser_report_error(p,"recursive syntax specialization"); return; }
    body->parsing=1;
    if (body->origin) {
        parser_materialize_body(p,body->origin);
        function->data.func.body=wky_clone_ast(p->arena,body->origin->data.func.body,
            body->parameter_count,body->parameters,body->concretes,body->generic_struct,body->instance_struct);
    } else {
        Lexer *saved_lexer=p->lexer, lexer=body->lexer;
        Token current=p->cur, previous=p->prev;
        const char *module=p->cur_module;
        int declarations=p->decl_count;
        p->lexer=&lexer; p->cur=body->current; p->prev=body->previous; p->cur_module=body->module;
        for (ASTNode *arg=function->data.func.args; arg; arg=arg->next) {
            PARSER_GROW(p,decls,p->decl_count+1);
            p->decls[p->decl_count++]=(ParserDeclaration){arg->data.var_decl.name,arg};
        }
        function->data.func.body=parser_block(p);
        p->decl_count=declarations;
        p->lexer=saved_lexer; p->cur=current; p->prev=previous; p->cur_module=module;
    }
    body->parsing=0;
}

void parser_materialize_program(Parser *p, ASTNode *program) {
    for (int i=0; i<p->generic_impl_count && !p->had_error; ++i)
        for (ASTNode *method=p->generic_impls[i].node->data.impl.methods; method; method=method->next)
            if (method->type==NODE_FUNC_DECL) parser_materialize_body(p,method);
    for (ASTNode *node=program->next; node && !p->had_error; node=node->next) {
        if (node->type==NODE_FUNC_DECL) parser_materialize_body(p,node);
        else if (node->type==NODE_IMPL_BLOCK)
            for (ASTNode *method=node->data.impl.methods; method && !p->had_error; method=method->next)
                if (method->type==NODE_FUNC_DECL) parser_materialize_body(p,method);
    }
}
