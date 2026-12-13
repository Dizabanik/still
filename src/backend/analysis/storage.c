#include "backend/internal.h"

/* A positive summary permits borrowing without pinning a managed receiver.
 * Unknown effects, owner cleanup, custom indexing, calls, and unsafe code stay
 * conservative. Numeric intrinsics cannot release storage. The caller
 * separately checks every later argument evaluation. */
static int stable_node(StillCompiler *c, ASTNode *node);

static void bind_type(StillCompiler *c, ASTNode *declaration) {
    Scope *scope=arena_alloc(c->arena,sizeof(*scope));
    scope->name=declaration->data.var_decl.name; scope->node=declaration;
    scope->next=c->scope_stack; c->scope_stack=scope;
}

static int stable_list(StillCompiler *c, ASTNode *node) {
    for (; node; node=node->next) if (!stable_node(c,node)) return 0;
    return 1;
}

static int stable_scope(StillCompiler *c, ASTNode *node) {
    Scope *saved=c->scope_stack;
    int stable=stable_node(c,node);
    c->scope_stack=saved;
    return stable;
}

static int stable_node(StillCompiler *c, ASTNode *node) {
    if (!node) return 1;
    switch (node->type) {
    case NODE_LITERAL: case NODE_STRING_LIT:
    case NODE_BREAK: case NODE_CONTINUE:
        return 1;
    case NODE_VAR_REF: {
        Scope *scope=scope_find(c,node->data.var_ref.name);
        return !scope || !scope->node || scope->node->type!=NODE_VAR_DECL || !scope->node->data.var_decl.is_orbit;
    }
    case NODE_SIZEOF: return stable_node(c,node->data.size_of.value);
    case NODE_BLOCK: {
        Scope *saved=c->scope_stack;
        int stable=stable_list(c,node->data.block.stmts);
        c->scope_stack=saved; return stable;
    }
    case NODE_VAR_DECL:
        if (wky_contains_managed(c,node->data_type,1) || node->data.var_decl.is_orbit ||
            !stable_node(c,node->data.var_decl.init)) return 0;
        bind_type(c,node); return 1;
    case NODE_ASSIGN:
        return !wky_contains_managed(c,wky_expr_type(c,node->data.assign.target),1) &&
            stable_node(c,node->data.assign.target) && stable_node(c,node->data.assign.value);
    case NODE_BINARY_OP: {
        Type *left=wky_expr_type(c,node->data.bin_op.left), *right=wky_expr_type(c,node->data.bin_op.right);
        if (!left || !right || left->kind<TYPE_BOOL || left->kind>TYPE_F64 ||
            right->kind<TYPE_BOOL || right->kind>TYPE_F64) return 0;
        return stable_node(c,node->data.bin_op.left) && stable_node(c,node->data.bin_op.right);
    }
    case NODE_TERNARY:
        return stable_node(c,node->data.ternary.cond) &&
            stable_scope(c,node->data.ternary.then_expr) && stable_scope(c,node->data.ternary.else_expr);
    case NODE_MEMBER_ACCESS:
        return stable_node(c,node->data.member_access.object);
    case NODE_INDEX: {
        Type *base=wky_expr_type(c,node->data.index.object);
        if (!base || base->kind==TYPE_STRUCT || base->kind==TYPE_ALIAS) return 0;
        return stable_node(c,node->data.index.object) && stable_node(c,node->data.index.index);
    }
    case NODE_DEREF: case NODE_AMP: return stable_node(c,node->data.deref.expr);
    case NODE_CAST: return stable_node(c,node->data.cast.val);
    case NODE_RETURN: return stable_node(c,node->data.ret_stmt.expr);
    case NODE_CALL: {
        ASTNode *callee=node->data.call.callee;
        if (!callee || callee->type!=NODE_VAR_REF) return 0;
        const char *name=callee->data.var_ref.name;
        /* These names always lower to compiler intrinsics before ordinary
         * function lookup; no user callback can hide behind one of them. */
        if (strcmp(name,"wrap_add") && strcmp(name,"wrap_sub") && strcmp(name,"wrap_mul")) return 0;
        return stable_list(c,node->data.call.args);
    }
    case NODE_IF:
        return stable_node(c,node->data.if_stmt.cond) && stable_scope(c,node->data.if_stmt.then_block) &&
            stable_scope(c,node->data.if_stmt.else_block);
    case NODE_WHILE:
        return stable_node(c,node->data.while_stmt.cond) && stable_scope(c,node->data.while_stmt.body);
    case NODE_FOR: {
        Scope *saved=c->scope_stack;
        int stable=stable_list(c,node->data.for_stmt.init) && stable_node(c,node->data.for_stmt.cond) &&
            stable_node(c,node->data.for_stmt.step) && stable_scope(c,node->data.for_stmt.body);
        c->scope_stack=saved; return stable;
    }
    default: return 0;
    }
}

int wky_preserves_storage(StillCompiler *c, ASTNode *function) {
    if (!function || function->type!=NODE_FUNC_DECL) return 0;
    if (function->data.func.storage_effect) return function->data.func.storage_effect==1;
    Scope *saved=c->scope_stack;
    c->scope_stack=c->global_scope;
    int stable=!function->data.func.is_unsafe && !function->data.func.is_drip;
    for (ASTNode *arg=function->data.func.args; arg && stable; arg=arg->next) {
        if (wky_contains_managed(c,arg->data_type,1)) stable=0;
        bind_type(c,arg);
    }
    if (stable) stable=stable_node(c,function->data.func.body);
    c->scope_stack=saved;
    function->data.func.storage_effect=stable ? 1 : 2;
    return stable;
}
