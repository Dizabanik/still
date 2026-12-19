#include "backend/internal.h"

/* A positive summary permits borrowing without pinning a managed receiver.
 * Unknown effects, owner cleanup, custom indexing, calls, and unsafe code stay
 * conservative. Numeric intrinsics cannot release storage. The caller
 * separately checks every later argument evaluation. */
static int stable_node(StillCompiler *c, ASTNode *node, int allow_calls);

static void bind_type(StillCompiler *c, ASTNode *declaration) {
    Scope *scope=arena_alloc(c->arena,sizeof(*scope));
    scope->name=declaration->data.var_decl.name; scope->node=declaration;
    scope->next=c->scope_stack; c->scope_stack=scope;
}

static int stable_list(StillCompiler *c, ASTNode *node, int allow_calls) {
    for (; node; node=node->next) if (!stable_node(c,node,allow_calls)) return 0;
    return 1;
}

static int stable_scope(StillCompiler *c, ASTNode *node, int allow_calls) {
    Scope *saved=c->scope_stack;
    int stable=stable_node(c,node,allow_calls);
    c->scope_stack=saved;
    return stable;
}

static int stable_node(StillCompiler *c, ASTNode *node, int allow_calls) {
    if (!node) return 1;
    switch (node->type) {
    case NODE_LITERAL: case NODE_STRING_LIT:
    case NODE_BREAK: case NODE_CONTINUE:
        return 1;
    case NODE_VAR_REF: {
        Scope *scope=scope_find(c,node->data.var_ref.name);
        return !scope || !scope->node || scope->node->type!=NODE_VAR_DECL || !scope->node->data.var_decl.is_orbit;
    }
    case NODE_SIZEOF: return stable_node(c,node->data.size_of.value,allow_calls);
    case NODE_BLOCK: {
        Scope *saved=c->scope_stack;
        int stable=stable_list(c,node->data.block.stmts,allow_calls);
        c->scope_stack=saved; return stable;
    }
    case NODE_VAR_DECL:
        if (wky_contains_managed(c,node->data_type,1) || node->data.var_decl.is_orbit ||
            !stable_node(c,node->data.var_decl.init,allow_calls)) return 0;
        bind_type(c,node); return 1;
    case NODE_ASSIGN: {
        Type *target = wky_expr_type(c,node->data.assign.target);
        if (!target || wky_contains_managed(c,target,0)) return 0;
        // A shape-changing reference store cannot hide behind an unchecked
        // typed pointer or a user index setter. Those paths are conservative.
        return stable_node(c,node->data.assign.target,allow_calls) &&
            stable_node(c,node->data.assign.value,allow_calls);
    }
    case NODE_BINARY_OP: {
        Type *left=wky_expr_type(c,node->data.bin_op.left), *right=wky_expr_type(c,node->data.bin_op.right);
        if (!left || !right || left->kind<TYPE_BOOL || left->kind>TYPE_F64 ||
            right->kind<TYPE_BOOL || right->kind>TYPE_F64) return 0;
        return stable_node(c,node->data.bin_op.left,allow_calls) && stable_node(c,node->data.bin_op.right,allow_calls);
    }
    case NODE_TERNARY:
        return stable_node(c,node->data.ternary.cond,allow_calls) &&
            stable_scope(c,node->data.ternary.then_expr,allow_calls) && stable_scope(c,node->data.ternary.else_expr,allow_calls);
    case NODE_MEMBER_ACCESS:
        return stable_node(c,node->data.member_access.object,allow_calls);
    case NODE_INDEX: {
        Type *base=wky_expr_type(c,node->data.index.object);
        if (!base || base->kind==TYPE_STRUCT || base->kind==TYPE_ALIAS) return 0;
        if ((base->kind == TYPE_PTR || base->kind == TYPE_AMP) && !base->borrowed) return 0;
        return stable_node(c,node->data.index.object,allow_calls) && stable_node(c,node->data.index.index,allow_calls);
    }
    case NODE_DEREF: {
        Type *pointer = wky_expr_type(c,node->data.deref.expr);
        return pointer && (pointer->borrowed || wky_is_managed(pointer)) &&
            stable_node(c,node->data.deref.expr,allow_calls);
    }
    case NODE_AMP: return 0; // A raw address can alias a descriptor slot.
    case NODE_CAST: return stable_node(c,node->data.cast.val,allow_calls);
    case NODE_RETURN: return stable_node(c,node->data.ret_stmt.expr,allow_calls);
    case NODE_CALL: {
        ASTNode *callee=node->data.call.callee;
        if (!callee || callee->type!=NODE_VAR_REF) return 0;
        if (callee->data_type && callee->data_type->kind==TYPE_CALLBACK) return 0;
        const char *name=callee->data.var_ref.name;
        /* These names always lower to compiler intrinsics before ordinary
         * function lookup; no user callback can hide behind one of them. */
        if (!strcmp(name,"wrap_add") || !strcmp(name,"wrap_sub") || !strcmp(name,"wrap_mul"))
            return stable_list(c,node->data.call.args,allow_calls);
        if (!allow_calls || is_overloaded_name(c,name)) return 0;
        LLVMValueRef function = LLVMGetNamedFunction(c->module,name);
        FunctionSignature *signature = function ? wky_source_signature(c,function) : NULL;
        return signature && signature->declaration->data.func.has_receiver &&
            wky_preserves_storage(c,signature->declaration) &&
            stable_list(c,node->data.call.args,allow_calls);
    }
    case NODE_IF:
        return stable_node(c,node->data.if_stmt.cond,allow_calls) && stable_scope(c,node->data.if_stmt.then_block,allow_calls) &&
            stable_scope(c,node->data.if_stmt.else_block,allow_calls);
    case NODE_WHILE:
        return stable_node(c,node->data.while_stmt.cond,allow_calls) && stable_scope(c,node->data.while_stmt.body,allow_calls);
    case NODE_FOR: {
        Scope *saved=c->scope_stack;
        int stable=stable_list(c,node->data.for_stmt.init,allow_calls) && stable_node(c,node->data.for_stmt.cond,allow_calls) &&
            stable_node(c,node->data.for_stmt.step,allow_calls) && stable_scope(c,node->data.for_stmt.body,allow_calls);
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
    if (stable) stable=stable_node(c,function->data.func.body,0);
    c->scope_stack=saved;
    function->data.func.storage_effect=stable ? 1 : 2;
    return stable;
}

int wky_loop_preserves_storage(StillCompiler *c, ASTNode *condition, ASTNode *body, ASTNode *step) {
    return c->opt_level >= 2 && !c->memory_metrics && !c->unsafe_depth && !getenv("STILL_NO_OPT") &&
        stable_node(c,condition,1) && stable_scope(c,body,1) && stable_node(c,step,1);
}
