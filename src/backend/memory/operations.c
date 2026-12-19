#include "backend/internal.h"
static void error(StillCompiler *c, ASTNode *n, const char *message);

int wky_is_managed(Type *t) {
    return t && (t->kind == TYPE_OWNER || t->kind == TYPE_REF || t->kind == TYPE_ARENA || t->kind == TYPE_HANDLE || t->kind == TYPE_RESOURCE);
}
int wky_is_owner(Type *t) {
    return t && (t->kind == TYPE_OWNER || t->kind == TYPE_ARENA || t->kind == TYPE_HANDLE || t->kind == TYPE_RESOURCE);
}
static int contains(StillCompiler *c, Type *t, int owners_only, Type **path, unsigned depth) {
    if (!t) return 0;
    t = wky_resolve_type(c, t);
    if (t->borrowed && (t->kind==TYPE_PTR || t->kind==TYPE_AMP)) return 0;
    if (t->kind==TYPE_CHAN || t->kind==TYPE_INTERFACE_BOX) return 1; /* the aggregate owns its separately allocated payload */
    if (t->kind==TYPE_INTERFACE_VIEW) return !owners_only;
    if (owners_only ? wky_is_owner(t) : wky_is_managed(t)) return 1;
    if (t->kind == TYPE_REF) return 0; /* its referent is not embedded */
    for (unsigned i=0; i<depth; ++i)
        if (path[i]==t || (t->kind==TYPE_STRUCT && path[i]->kind==TYPE_STRUCT &&
            t->name && path[i]->name && !strcmp(t->name,path[i]->name))) return 0;
    if (depth==128) {
        still_diag_error_at(STILL_E_TYPE,c->source_filename,NULL,0,"embedded type nesting exceeds 128 levels");
        exit(1);
    }
    path[depth]=t;
    if (t->kind == TYPE_STRUCT && t->name) {
        for (ASTNode *s = c->program_root ? c->program_root->next : NULL; s; s = s->next) {
            if (s->type != NODE_STRUCT_DECL || strcmp(s->data.struct_decl.name, t->name)) continue;
            if (s->data.struct_decl.destructor) return 1;
            for (ASTNode *f = s->data.struct_decl.fields; f; f = f->next)
                if (contains(c,f->data_type,owners_only,path,depth+1)) return 1;
        }
    }
    if (t->kind == TYPE_ENUM && t->name) {
        ASTNode *en = find_enum_decl(c, t->name);
        for (EnumVariant *v = en ? en->data.enum_decl.variants : NULL; v; v = v->next)
            for (int i=0; i<v->payload_count; ++i)
                if (contains(c,v->payload_types[i],owners_only,path,depth+1)) return 1;
    }
    return contains(c,t->inner,owners_only,path,depth+1) || contains(c,t->error,owners_only,path,depth+1);
}
int wky_contains_managed(StillCompiler *c, Type *t, int owners_only) {
    Type *path[128];
    return contains(c,t,owners_only,path,0);
}
Type *wky_expr_type(StillCompiler *c, ASTNode *n) {
    if (!n) return NULL;
    if (n->data_type) return wky_resolve_type(c, n->data_type);
    if (n->type == NODE_VAR_REF) {
        Scope *s = scope_find(c, n->data.var_ref.name);
        if (s && s->node) n->data_type = s->node->data_type;
    }
    if (n->type==NODE_CALL && n->data.call.callee && n->data.call.callee->type==NODE_VAR_REF) {
        const char *name=n->data.call.callee->data.var_ref.name;
        if (!strcmp(name,"try")) {
            Type *input=wky_expr_type(c,n->data.call.args);
            if (input && (input->kind==TYPE_RESULT || input->kind==TYPE_OPTION)) n->data_type=input->inner;
        }
    }
    if (n->type==NODE_BINARY_OP) {
        Type *left=wky_expr_type(c,n->data.bin_op.left), *right=wky_expr_type(c,n->data.bin_op.right);
        if (left && right) {
            if (left->kind>=TYPE_BOOL && left->kind<=TYPE_F64 && right->kind>=TYPE_BOOL && right->kind<=TYPE_F64) {
                LLVMTypeRef l=get_llvm_type(c,left), r=get_llvm_type(c,right);
                if (is_fp_kind(LLVMGetTypeKind(l)) || is_fp_kind(LLVMGetTypeKind(r)))
                    n->data_type=is_fp_kind(LLVMGetTypeKind(l)) ?
                        (is_fp_kind(LLVMGetTypeKind(r)) && right->kind>left->kind ? right : left) : right;
                else {
                    unsigned lw=LLVMGetIntTypeWidth(l), rw=LLVMGetIntTypeWidth(r);
                    n->data_type=lw==rw ? (type_is_signed(c,left) ? right : left) : lw>rw ? left : right;
                }
            }
        } else n->data_type=left ? left : right;
    }
    if (n->type == NODE_INDEX || n->type == NODE_DEREF) {
        Type *base=wky_expr_type(c,n->type==NODE_INDEX ? n->data.index.object : n->data.deref.expr);
        if (base) n->data_type=base->inner;
    }
    if (n->type == NODE_MEMBER_ACCESS) {
        Type *base=wky_expr_type(c,n->data.member_access.object);
        if (base && base->kind==TYPE_CHAN) {
            n->data_type=arena_alloc(c->arena,sizeof(Type));
            n->data_type->kind=!strcmp(n->data.member_access.member,"closed") ? TYPE_BOOL : TYPE_I64;
        }
        if (base && base->kind==TYPE_STRUCT) {
            LLVMTypeRef type=get_llvm_type(c,base);
            for (unsigned depth=0; depth<16; ++depth) {
                StructDef *sd=find_struct_def_pub(c,type);
                if (!sd) break;
                for (int i=0; i<sd->field_count; ++i)
                    if (!strcmp(sd->fields[i].name,n->data.member_access.member)) {
                        n->data_type=sd->fields[i].ast_type;
                        return wky_resolve_type(c,n->data_type);
                    }
                int middle,field;
                if (!try_promoted_field(c,type,n->data.member_access.member,&middle,&field)) break;
                type=LLVMStructGetTypeAtIndex(type,(unsigned)middle);
            }
        }
    }
    return wky_resolve_type(c, n->data_type);
}
void wky_check_value_type(StillCompiler *c, ASTNode *n, Type *type) {
    type=wky_resolve_type(c,type);
    if (!wky_is_owner(type) && wky_contains_managed(c,type,1) &&
        type->kind!=TYPE_STRUCT && type->kind!=TYPE_ARRAY && !wky_is_tagged(type) && type->kind!=TYPE_CHAN && type->kind!=TYPE_INTERFACE_BOX) {
        error(c,n,"owned values require owner, arena, struct or fixed array types");
    }
}
static LLVMTypeRef i64(StillCompiler *c) { return LLVMInt64TypeInContext(c->context); }
static LLVMValueRef constant(StillCompiler *c, uint64_t v) { return LLVMConstInt(i64(c), v, 0); }
static LLVMTypeRef ptr(StillCompiler *c) { return LLVMPointerTypeInContext(c->context, 0); }
static LLVMTypeRef ref_type(StillCompiler *c) {
    Type t = {.kind = TYPE_REF};
    return get_llvm_type(c, &t);
}
static LLVMValueRef call_runtime(StillCompiler *c, ASTNode *node,const char *name, LLVMTypeRef ret,
                                  LLVMValueRef *args, unsigned count) {
    c->uses_memory = 1;
    LLVMValueRef fn = LLVMGetNamedFunction(c->module, name);
    if (!fn) {
        LLVMTypeRef types[8];
        for (unsigned i = 0; i < count; ++i) types[i] = LLVMTypeOf(args[i]);
        fn = LLVMAddFunction(c->module, name, LLVMFunctionType(ret, types, count, 0));
    }
    LLVMValueRef call=LLVMBuildCall2(c->builder,LLVMGlobalGetValueType(fn),fn,args,count,
                                    LLVMGetTypeKind(ret)==LLVMVoidTypeKind ? "" : "memory");
    if (node && node->type==NODE_CALL && (strstr(name,"drop") || strstr(name,"clear") || strstr(name,"resize") || !strcmp(name,"__wky_mem_remove"))) {
        Type *type=wky_expr_type(c,node->data.call.args);
        /* Removing even a scalar subview can destroy its entire arena object,
         * including resource fields outside that view's static type. */
        Type arena_type={.kind=TYPE_ARENA};
        if (!strcmp(name,"__wky_mem_remove")) type=&arena_type;
        wky_mark_cleanup_effect(c,call,type);
    }
    if (strcmp(name,"__wky_mem_metric") && strcmp(name,"__wky_mem_budget")) {
        const char *kind=!strcmp(name,"__wky_mem_probe") ? "loop_lifetime_guard" :
            !strcmp(name,"__wky_mem_address") ? "lifetime_and_bounds" :
            !strcmp(name,"__wky_mem_write_address") ? "lifetime_and_extent" :
            !strcmp(name,"__wky_mem_view") ? "subobject_view" :
            strstr(name,"pin") ? "stability" : strstr(name,"alloc") || !strcmp(name,"__wky_mem_arena") ?
            "allocation" : strstr(name,"clone") ? "clone" : strstr(name,"resize") ?
            "resize" : "memory_operation";
        still_report_attach(c,call,still_report_site(c,node,kind,name,NULL));
    }
    return call;
}
static void error(StillCompiler *c, ASTNode *n, const char *message) {
    still_error(STILL_E_TYPE, n, "%s", message);
    exit(1);
}
static LLVMValueRef integer_arg(StillCompiler *c, ASTNode *n) {
    LLVMValueRef value = codegen_expr(c, n);
    if (LLVMGetTypeKind(LLVMTypeOf(value)) != LLVMIntegerTypeKind)
        error(c, n, "memory sizes and indices must be integers");
    return coerce_value(c, value, wky_expr_type(c, n), i64(c), NULL);
}
static LLVMValueRef element_size(StillCompiler *c, Type *type) {
    return LLVMSizeOf(get_llvm_type(c, type));
}
ASTNode *wky_struct_destructor(StillCompiler *c, Type *type) {
    type = wky_resolve_type(c,type);
    if (!type || type->kind != TYPE_STRUCT || !type->name) return NULL;
    for (ASTNode *node = c->program_root->next; node; node = node->next)
        if (node->type == NODE_STRUCT_DECL && !strcmp(node->data.struct_decl.name,type->name))
            return node->data.struct_decl.destructor;
    return NULL;
}

static int managed_element(StillCompiler *c, Type *t, int depth) {
    if (!t || depth>64) return 0;
    t=wky_resolve_type(c,t);
    if (t->kind==TYPE_OWNER || t->kind==TYPE_REF || t->kind==TYPE_HANDLE || t->kind==TYPE_RESOURCE ||
        t->kind==TYPE_INTERFACE_BOX || t->kind==TYPE_INTERFACE_VIEW ||
        (t->kind>=TYPE_BOOL && t->kind<=TYPE_F64)) return 1;
    if (t->kind==TYPE_ARRAY) return managed_element(c,t->inner,depth+1);
    if (t->kind==TYPE_CHAN) return managed_element(c,t->inner,depth+1);
    if (wky_is_tagged(t)) {
        ASTNode *en=wky_tagged_decl(c,t);
        for (EnumVariant *v=en ? en->data.enum_decl.variants : NULL; v; v=v->next)
            for (int i=0; i<v->payload_count; ++i)
                if (!managed_element(c,v->payload_types[i],depth+1)) return 0;
        return en!=NULL;
    }
    if (t->kind==TYPE_STRUCT) {
        StructDef *sd=find_struct_def_pub(c,get_llvm_type(c,t));
        if (!sd) return 0;
        for (int i=0; i<sd->field_count; ++i)
            if (!managed_element(c,sd->fields[i].ast_type,depth+1)) return 0;
        return 1;
    }
    return 0;
}
LLVMValueRef wky_memory_load(StillCompiler *c, LLVMValueRef slot, const char *name) {
    LLVMValueRef value=LLVMBuildLoad2(c->builder,ref_type(c),slot,name);
    /* A checked descriptor's pointer names process-lived metadata, not the
     * storage slot containing that descriptor. Source code cannot construct
     * this representation from raw pointers. Retain this provenance in SSA. */
    unsigned kind=LLVMGetMDKindIDInContext(c->context,"wky.managed.identity",sizeof("wky.managed.identity")-1);
    LLVMSetMetadata(value,kind,LLVMMetadataAsValue(c->context,LLVMMDNodeInContext2(c->context,NULL,0)));
    return value;
}
LLVMValueRef wky_memory_value(StillCompiler *c, ASTNode *n) {
    if (!wky_is_managed(wky_expr_type(c, n))) error(c, n, "expected a managed owner or reference");
    if (n->type == NODE_VAR_REF || n->type == NODE_MEMBER_ACCESS || n->type == NODE_INDEX || n->type == NODE_DEREF) {
        LLVMValueRef slot = get_address(c, n, NULL);
        return wky_memory_load(c,slot,"reference");
    }
    if (wky_is_owner(n->data_type))
        error(c, n, "bind the temporary owner before borrowing it");
    return codegen_expr(c, n);
}
static LLVMValueRef spill(StillCompiler *c, LLVMValueRef value) {
    LLVMValueRef slot = create_entry_block_alloca(c, LLVMTypeOf(value), "memory_arg");
    LLVMBuildStore(c->builder, value, slot);
    return slot;
}
LLVMValueRef wky_memory_cleanup(StillCompiler *c, LLVMValueRef slot, int unpin) {
    return call_runtime(c,NULL, unpin ? "__wky_mem_unpin" : "__wky_mem_drop",
                 LLVMVoidTypeInContext(c->context), &slot, 1);
}
LLVMValueRef wky_memory_unpin_resource(StillCompiler *c, LLVMValueRef descriptor) {
    return call_runtime(c,NULL,"__wky_mem_unpin_resource",LLVMVoidTypeInContext(c->context),&descriptor,1);
}
void wky_memory_defer(StillCompiler *c, LLVMValueRef slot, int unpin) {
    DeferFrame *d = arena_alloc(c->arena, sizeof(*d));
    d->memory_slot = slot;
    d->memory_unpin = unpin;
    d->next = c->defer_stack;
    c->defer_stack = d;
}
LLVMValueRef wky_memory_borrow_pin(StillCompiler *c, ASTNode *node, LLVMValueRef reference) {
    for (StableFrame *frame=c->stable_stack; frame; frame=frame->next)
        if (frame->reference==reference) return NULL;
    return wky_memory_pin(c,node,spill(c,reference));
}
LLVMValueRef wky_memory_pin(StillCompiler *c, ASTNode *node, LLVMValueRef slot) {
    LLVMValueRef data = call_runtime(c,node,"__wky_mem_pin",ptr(c),&slot,1);
    wky_memory_defer(c,slot,1);
    c->defer_stack->memory_data = data;
    return slot;
}
/* Keep the probe non-trapping for conditional or zero-trip accesses.
 * Only slots visible before the loop have a dominating descriptor. */
static LoopMemoryCheck *loop_memory_check(StillCompiler *c, ASTNode *base, Scope *scope) {
    LoopMemory *loop = c->loop_memory;
    if (!loop || !scope || !LLVMIsAAllocaInst(scope->val) ||
        LLVMGetBasicBlockParent(LLVMGetInstructionParent(loop->preheader_branch)) != c->current_func)
        return NULL;
    Scope *entry = loop->entry_scope;
    while (entry && entry != scope) entry = entry->next;
    if (!entry || !scope->node || scope->node->type != NODE_VAR_DECL || scope->node->data.var_decl.is_orbit)
        return NULL;
    for (LoopMemoryCheck *check = loop->checks; check; check = check->next)
        if (check->scope == scope) return check;
    LLVMBasicBlockRef block = LLVMGetInsertBlock(c->builder);
    LLVMPositionBuilderBefore(c->builder, loop->preheader_branch);
    LoopMemoryCheck *check = arena_alloc(c->arena, sizeof(*check));
    check->scope = scope;
    check->reference = wky_memory_load(c, scope->val, "loop_reference");
    check->data = call_runtime(c, base, "__wky_mem_probe", ptr(c), &scope->val, 1);
    check->next = loop->checks;
    loop->checks = check;
    LLVMPositionBuilderAtEnd(c->builder, block);
    return check;
}

LLVMValueRef wky_memory_address(StillCompiler *c, ASTNode *n, ASTNode *base,
                                  ASTNode *index, LLVMTypeRef *out_type, LLVMValueRef *container) {
    Type *type = wky_expr_type(c, base);
    if (!wky_is_managed(type)) return NULL;
    if (type->kind == TYPE_ARENA || !type->inner) error(c, n, "an arena is not an indexable reference");
    LLVMTypeRef elem = get_llvm_type(c, type->inner);
    if (out_type) *out_type = elem;
    n->data_type = type->inner;
    Scope *scope = base->type == NODE_VAR_REF ? scope_find(c, base->data.var_ref.name) : NULL;
    StableFrame *stable = c->stable_stack;
    while (stable && (!scope || stable->slot != scope->val)) stable = stable->next;
    LoopMemoryCheck *check = !stable ? loop_memory_check(c, base, scope) : NULL;
    LLVMValueRef value = stable ? stable->reference : check ? check->reference : wky_memory_value(c, base);
    if (container) *container=value;
    LLVMValueRef idx = index ? integer_arg(c, index) : constant(c, 0);
    LLVMValueRef size = element_size(c, type->inner);
    LLVMValueRef args[6];
    for (unsigned i = 0; i < 4; ++i) args[i] = LLVMBuildExtractValue(c->builder, value, i, "ref_part");
    args[4] = idx;
    args[5] = size;
    if (!stable && !check) return call_runtime(c,n, "__wky_mem_address", ptr(c), args, 6);
    if (!LLVMABISizeOfType(c->target_data, elem))
        return call_runtime(c,n, "__wky_mem_address", ptr(c), args, 6);

    LLVMValueRef length = LLVMBuildUDiv(c->builder, args[3], size, "length");
    LLVMValueRef in_bounds = LLVMBuildICmp(c->builder, LLVMIntULT, idx, length, "in_bounds");
    if (stable) {
        emit_check_or_trap(c, n, in_bounds, "reference index out of bounds");
        return LLVMBuildGEP2(c->builder, elem, stable->data, &idx, 1, "stable_element");
    }

    LLVMValueRef valid = LLVMBuildIsNotNull(c->builder, check->data, "loop_reference_live");
    LLVMBasicBlockRef fast = wky_append_block(c->current_func, "loop_reference_fast");
    LLVMBasicBlockRef slow = wky_append_block(c->current_func, "loop_reference_slow");
    LLVMBasicBlockRef done = wky_append_block(c->current_func, "loop_reference_address");
    LLVMValueRef branch = LLVMBuildCondBr(c->builder, LLVMBuildAnd(c->builder, valid, in_bounds, "loop_access"), fast, slow);
    set_branch_weights(c, branch, 1024, 1);
    LLVMPositionBuilderAtEnd(c->builder, fast);
    LLVMValueRef direct = LLVMBuildGEP2(c->builder, elem, check->data, &idx, 1, "loop_element");
    LLVMBuildBr(c->builder, done);
    LLVMPositionBuilderAtEnd(c->builder, slow);
    LLVMValueRef checked = call_runtime(c, n, "__wky_mem_address", ptr(c), args, 6);
    LLVMBuildBr(c->builder, done);
    LLVMPositionBuilderAtEnd(c->builder, done);
    LLVMValueRef address = LLVMBuildPhi(c->builder, ptr(c), "checked_loop_element");
    LLVMValueRef addresses[] = {direct, checked};
    LLVMBasicBlockRef blocks[] = {fast, slow};
    LLVMAddIncoming(address, addresses, blocks, 2);
    return address;
}
/* Resolve the managed container alongside its slot, evaluating each source
 * expression once. Field/array offsets keep the nearest allocation identity
 * so a later callback cannot turn a saved slot address into an unchecked
 * write to freed or recycled storage. */
int wky_expr_may_invalidate(StillCompiler *c, ASTNode *n) {
    if (!n) return 0;
    switch (n->type) {
    case NODE_LITERAL: case NODE_STRING_LIT: return 0;
    case NODE_VAR_REF: {
        Scope *scope = scope_find(c, n->data.var_ref.name);
        return scope && scope->node && scope->node->type == NODE_VAR_DECL &&
            scope->node->data.var_decl.is_orbit;
    }
    case NODE_BINARY_OP:
        /* Struct operators may invoke user code even without a NODE_CALL.
         * Only built-in scalar/reference operators have no invalidation. */
        for (unsigned i=0; i<2; ++i) {
            ASTNode *operand=i ? n->data.bin_op.right : n->data.bin_op.left;
            Type *type=wky_expr_type(c,operand);
            if (!type || !((type->kind>=TYPE_BOOL && type->kind<=TYPE_F64) || wky_is_managed(type)))
                return 1;
            if (wky_expr_may_invalidate(c,operand)) return 1;
        }
        return 0;
    case NODE_MEMBER_ACCESS: return wky_expr_may_invalidate(c,n->data.member_access.object);
    case NODE_INDEX: {
        Type *base=wky_expr_type(c,n->data.index.object);
        if (!base || base->kind==TYPE_STRUCT) return 1; /* user indexing */
        return wky_expr_may_invalidate(c,n->data.index.object) || wky_expr_may_invalidate(c,n->data.index.index);
    }
    case NODE_DEREF: case NODE_AMP: return wky_expr_may_invalidate(c,n->data.deref.expr);
    case NODE_CAST: return wky_expr_may_invalidate(c,n->data.cast.val);
    default: return 1;
    }
}
LLVMValueRef wky_memory_lvalue(StillCompiler *c, ASTNode *n, LLVMTypeRef *out_type,
                               LLVMValueRef *container) {
    if (!n) return NULL;
    LLVMValueRef local_container=NULL;
    if (!container) container=&local_container;
    if (n->type==NODE_INDEX || n->type==NODE_DEREF) {
        ASTNode *base=n->type==NODE_INDEX ? n->data.index.object : n->data.deref.expr;
        LLVMValueRef address=wky_memory_address(c,n,base,
            n->type==NODE_INDEX ? n->data.index.index : NULL,out_type,container);
        if (address || n->type==NODE_DEREF) return address;
        Type *type=wky_expr_type(c,base);
        if (!type || type->kind!=TYPE_ARRAY) return NULL;
        LLVMTypeRef array_type=NULL;
        address=wky_memory_lvalue(c,base,&array_type,container);
        if (!address) return NULL;
        LLVMValueRef index=integer_arg(c,n->data.index.index);
        emit_check_or_trap(c,n,LLVMBuildICmp(c->builder,LLVMIntULT,index,constant(c,type->array_len),"array_bounds"),
                           "array index out of bounds");
        if (wky_expr_may_invalidate(c,n->data.index.index))
            address=wky_memory_write_address(c,address,array_type,*container);
        LLVMValueRef indices[]={constant(c,0),index};
        if (out_type) *out_type=get_llvm_type(c,type->inner);
        n->data_type=type->inner;
        return LLVMBuildGEP2(c->builder,array_type,address,indices,2,"managed_array_element");
    }
    if (n->type!=NODE_MEMBER_ACCESS) return NULL;
    Type *base=wky_expr_type(c,n->data.member_access.object);
    if (base && base->kind==TYPE_CHAN) return NULL; /* private ring metadata is resolved by get_address */
    LLVMTypeRef type=NULL;
    LLVMValueRef address=wky_memory_lvalue(c,n->data.member_access.object,&type,container);
    if (!address) return NULL;
    const char *name=n->data.member_access.member;
    if (LLVMGetTypeKind(type)==LLVMArrayTypeKind) {
        if (!strcmp(name,"data")) error(c,n,"managed arrays cannot decay to raw pointers");
        if (strcmp(name,"len")) error(c,n,"array has no such field");
        LLVMValueRef slot=create_entry_block_alloca(c,i64(c),"array_length");
        LLVMBuildStore(c->builder,constant(c,LLVMGetArrayLength(type)),slot);
        if (out_type) *out_type=i64(c);
        if (container) *container=NULL;
        return slot;
    }
    for (unsigned depth=0; depth<16 && !has_direct_field(c,type,name); ++depth) {
        int middle,field;
        if (!try_promoted_field(c,type,name,&middle,&field)) break;
        StructDef *mid_sd=find_struct_def_pub(c,type);
        unsigned mid_llvm=mid_sd ? mid_sd->fields[middle].llvm_index : (unsigned)middle;
        address=LLVMBuildStructGEP2(c->builder,type,address,mid_llvm,"managed_embedded");
        type=LLVMStructGetTypeAtIndex(type,mid_llvm);
    }
    int index=get_field_index(c,type,name);
    StructDef *sd=find_struct_def_pub(c,type);
    unsigned llvm_index=sd ? sd->fields[index].llvm_index : (unsigned)index;
    if (sd) n->data_type=sd->fields[index].ast_type;
    if (out_type) *out_type=get_field_type(c,type,name);
    return LLVMBuildStructGEP2(c->builder,type,address,llvm_index,"managed_field");
}
LLVMValueRef wky_memory_write_address(StillCompiler *c, LLVMValueRef slot,
                                      LLVMTypeRef type, LLVMValueRef container) {
    if (!container) return slot;
    for (StableFrame *f=c->stable_stack; f; f=f->next)
        if (f->reference==container) return slot;
    LLVMValueRef args[]={spill(c,container),slot,LLVMSizeOf(type)};
    return call_runtime(c,NULL,"__wky_mem_write_address",ptr(c),args,3);
}
void wky_memory_store_owner(StillCompiler *c, LLVMValueRef slot,
                             LLVMValueRef value, LLVMValueRef container, Type *type) {
    if (!container) {
        LLVMValueRef args[]={slot,spill(c,value)};
        wky_mark_cleanup_effect(c,call_runtime(c,NULL,"__wky_mem_replace",LLVMVoidTypeInContext(c->context),args,2),type);
        return;
    }
    LLVMValueRef args[]={slot,spill(c,value),spill(c,container)};
    wky_mark_cleanup_effect(c,call_runtime(c,NULL,"__wky_mem_store_owner",LLVMVoidTypeInContext(c->context),args,3),type);
}
LLVMValueRef wky_memory_take_value(StillCompiler *c, ASTNode *n, LLVMValueRef slot,
                                    Type *type, LLVMValueRef container) {
    LLVMTypeRef llvm=get_llvm_type(c,type), vi=LLVMVoidTypeInContext(c->context);
    if (wky_is_owner(type) && !container) {
        LLVMValueRef value=wky_is_managed(type) ? wky_memory_load(c,slot,"moved_owner") : LLVMBuildLoad2(c->builder,llvm,slot,"moved_owner");
        LLVMBuildStore(c->builder,LLVMConstNull(llvm),slot);
        return value;
    }
    LLVMValueRef out=create_entry_block_alloca(c,llvm,"moved_value");
    if (wky_is_owner(type)) {
        LLVMValueRef args[]={out,slot,spill(c,container)};
        call_runtime(c,n,"__wky_mem_take",vi,args,3);
    } else {
        LLVMValueRef args[]={out,slot,wky_memory_layout(c,type),container ? spill(c,container) : LLVMConstNull(ptr(c))};
        call_runtime(c,n,"__wky_mem_value_take",vi,args,4);
    }
    return LLVMBuildLoad2(c->builder,llvm,out,"moved_value");
}
void wky_memory_stable(StillCompiler *c, ASTNode *n) {
    ASTNode *reference = n->data.stable.reference;
    Type *type = wky_expr_type(c, reference);
    int resource = type && type->kind == TYPE_RESOURCE;
    int lvalue = reference->type == NODE_VAR_REF || reference->type == NODE_MEMBER_ACCESS ||
                 reference->type == NODE_INDEX || reference->type == NODE_DEREF;
    if (!wky_is_managed(type) || (reference->type != NODE_VAR_REF && !(resource && lvalue)))
        error(c, n, "stable expects a named owner or reference, or a resource lvalue");
    ASTNode *binding = n->data.stable.binding;
    if (binding) {
        if (!resource) error(c,n,"a pinned raw address binding requires a resource");
        wky_require_unsafe(c,n,"binding a pinned raw resource address");
    }
    LLVMValueRef slot = get_address(c, reference, NULL);
    LLVMValueRef value = wky_memory_load(c, slot, "stable_reference");
    LLVMValueRef guard = spill(c, value);
    int direct_resource = resource && !n->data.stable.optional && !c->in_coroutine;
    const char *pin = n->data.stable.optional ? "__wky_mem_try_pin" :
                      direct_resource ? "__wky_mem_pin_resource" : "__wky_mem_pin";
    LLVMValueRef data = call_runtime(c,n,pin,ptr(c),&guard,1);
    LLVMBasicBlockRef missing = NULL, done = NULL;
    if (n->data.stable.optional) {
        LLVMBasicBlockRef acquired = wky_append_block(c->current_func, "access_acquired");
        missing = wky_append_block(c->current_func, "access_missing");
        done = wky_append_block(c->current_func, "access_done");
        LLVMBuildCondBr(c->builder, LLVMBuildIsNotNull(c->builder, data, "acquired"), acquired, missing);
        LLVMPositionBuilderAtEnd(c->builder, acquired);
    }
    StableFrame frame = {slot, value, data, c->stable_stack};
    DeferFrame *saved = c->defer_stack;
    c->stable_stack = &frame;
    wky_memory_defer(c, guard, 1);
    LLVMValueRef descriptor = NULL;
    if (direct_resource) {
        descriptor = LLVMBuildExtractValue(c->builder,value,0,"pinned_resource");
        c->defer_stack->pinned_resource = descriptor;
    }
    Scope *saved_scope = c->scope_stack;
    if (binding) {
        const char *name = binding->data.var_decl.name;
        LLVMValueRef address = create_entry_block_alloca(c,ptr(c),name);
        LLVMBuildStore(c->builder,data,address);
        scope_push(c,name,address,ptr(c),binding);
    }
    codegen_stmt(c, n->data.stable.body);
    c->scope_stack = saved_scope;
    if (!LLVMGetBasicBlockTerminator(LLVMGetInsertBlock(c->builder))) {
        if (descriptor) wky_memory_unpin_resource(c,descriptor);
        else wky_memory_cleanup(c,guard,1);
    }
    c->defer_stack = saved;
    c->stable_stack = frame.next;
    if (missing) {
        if (!LLVMGetBasicBlockTerminator(LLVMGetInsertBlock(c->builder))) LLVMBuildBr(c->builder, done);
        LLVMPositionBuilderAtEnd(c->builder, missing);
        codegen_stmt(c, n->data.stable.otherwise);
        if (!LLVMGetBasicBlockTerminator(LLVMGetInsertBlock(c->builder))) LLVMBuildBr(c->builder, done);
        LLVMPositionBuilderAtEnd(c->builder, done);
    }
}
LLVMValueRef wky_memory_binary(StillCompiler *c, ASTNode *n) {
    ASTNode *left=n->data.bin_op.left, *right=n->data.bin_op.right;
    Type *lt=wky_expr_type(c,left), *rt=wky_expr_type(c,right);
    if (!wky_is_managed(lt) && !wky_is_managed(rt)) return NULL;
    int op=n->data.bin_op.op;
    if (op==TOK_PLUS && lt && (lt->kind==TYPE_OWNER || lt->kind==TYPE_REF) && !wky_is_managed(rt)) {
        LLVMValueRef reference=wky_memory_value(c,left);
        LLVMValueRef offset=integer_arg(c,right), size=element_size(c,lt->inner);
        LLVMValueRef length=LLVMBuildUDiv(c->builder,LLVMBuildExtractValue(c->builder,reference,3,"extent"),size,"length");
        LLVMValueRef input=spill(c,reference), out=create_entry_block_alloca(c,ref_type(c),"advanced_reference");
        LLVMValueRef args[]={out,input,offset,length,size};
        call_runtime(c,n,"__wky_mem_slice",LLVMVoidTypeInContext(c->context),args,5);
        Type *result=arena_alloc(c->arena,sizeof(*result)); *result=*lt; result->kind=TYPE_REF; n->data_type=result;
        return LLVMBuildLoad2(c->builder,ref_type(c),out,"advanced_reference");
    }
    if ((op==TOK_ISEQ || op==TOK_NOTEQ) && wky_is_managed(lt) && wky_is_managed(rt) && lt->kind!=TYPE_ARENA && rt->kind!=TYPE_ARENA &&
        wky_types_same(wky_resolve_type(c,lt->inner),wky_resolve_type(c,rt->inner))) {
        LLVMValueRef l=wky_memory_value(c,left), r=wky_memory_value(c,right);
        LLVMValueRef equal=LLVMConstInt(LLVMInt1TypeInContext(c->context),1,0);
        // Identity is allocation + generation + position. A narrower view at
        // the same position compares equal; recycled addresses never do.
        for (unsigned i=0; i<3; ++i)
            equal=LLVMBuildAnd(c->builder,equal,LLVMBuildICmp(c->builder,LLVMIntEQ,
                LLVMBuildExtractValue(c->builder,l,i,"left_identity"),
                LLVMBuildExtractValue(c->builder,r,i,"right_identity"),"identity_equal"),"reference_equal");
        return op==TOK_ISEQ ? equal : LLVMBuildNot(c->builder,equal,"reference_not_equal");
    }
    error(c,n,"managed references support equality and forward offsets within their extent");
    return NULL;
}
static LLVMValueRef interface_table(StillCompiler *c, ASTNode *call) {
    int count = call->data.call.interface_method_count;
    LLVMValueRef *methods = arena_alloc(c->arena,(count ? count : 1) * sizeof(*methods));
    for (int i = 0; i < count; ++i) {
        ASTNode *method = call->data.call.interface_methods[i];
        for (FunctionSignature *sig = c->function_signatures; sig; sig = sig->next)
            if (sig->declaration == method) { methods[i] = sig->function; break; }
        if (!methods[i]) error(c,call,"could not resolve dynamic interface method");
    }
    LLVMTypeRef table_type = LLVMArrayType(ptr(c),(unsigned)count);
    LLVMValueRef table = LLVMAddGlobal(c->module,table_type,"__wky_interface_table");
    LLVMSetInitializer(table,LLVMConstArray(ptr(c),methods,(unsigned)count));
    LLVMSetLinkage(table,LLVMPrivateLinkage);
    LLVMSetGlobalConstant(table,1);
    LLVMSetUnnamedAddress(table,LLVMGlobalUnnamedAddr);
    return table;
}

static LLVMValueRef interface_address(StillCompiler *c, ASTNode *call, LLVMValueRef reference, LLVMValueRef size) {
    LLVMValueRef args[6];
    for (unsigned i = 0; i < 4; ++i)
        args[i] = LLVMBuildExtractValue(c->builder,reference,i,"reference_part");
    args[4] = constant(c,0);
    args[5] = size;
    return call_runtime(c,call,"__wky_mem_address",ptr(c),args,6);
}

static LLVMValueRef box_interface_receiver(StillCompiler *c, ASTNode *call, ASTNode *arg,
                                           Type *type, LLVMValueRef size) {
    LLVMValueRef value = codegen_expr(c,arg);
    LLVMTypeRef i32 = LLVMInt32TypeInContext(c->context);
    LLVMValueRef slot = create_entry_block_alloca(c,ref_type(c),"boxed_owner");
    int hooks = wky_value_contains_lifecycle(c,type);
    LLVMValueRef args[] = {slot,constant(c,1),hooks ? wky_memory_layout(c,type) : size};
    LLVMValueRef ok = call_runtime(c,call,hooks ? "__wky_mem_alloc_values" : "__wky_mem_alloc",i32,args,3);
    emit_check_or_trap(c,call,cond_to_bool(c,ok),"interface allocation failed");
    LLVMValueRef owner = wky_memory_load(c,slot,"interface_owner");
    LLVMValueRef storage = interface_address(c,call,owner,size);
    if (wky_contains_managed(c,type,1)) wky_memory_store_value(c,storage,value,type,owner);
    else LLVMBuildStore(c->builder,value,storage);
    return owner;
}

static ASTNode *stack_lvalue_root(StillCompiler *c, ASTNode *node) {
    while (node && (node->type == NODE_MEMBER_ACCESS || node->type == NODE_INDEX)) {
        ASTNode *base = node->type == NODE_MEMBER_ACCESS ? node->data.member_access.object : node->data.index.object;
        Type *base_type = wky_expr_type(c, base);
        if (!base_type) return NULL;
        if (node->type == NODE_INDEX && base_type->kind != TYPE_ARRAY) return NULL;
        if (node->type == NODE_MEMBER_ACCESS && base_type->kind != TYPE_STRUCT) return NULL;
        node = base;
    }
    if (!node || node->type != NODE_VAR_REF) return NULL;
    Type *root_type = wky_expr_type(c, node);
    if (!root_type || (root_type->kind != TYPE_STRUCT && root_type->kind != TYPE_ARRAY)) return NULL;
    return node;
}

void wky_memory_stack_identity(StillCompiler *c) {
    Scope *scope = c->scope_stack;
    scope->stack_identity = create_entry_block_alloca(c,ref_type(c),"stack_identity");
    LLVMBuildStore(c->builder,LLVMConstNull(ref_type(c)),scope->stack_identity);
    wky_memory_defer(c,scope->stack_identity,0);
}

void wky_memory_stack_invalidate(StillCompiler *c, ASTNode *target, LLVMValueRef slot, Type *target_type) {
    ASTNode *root = stack_lvalue_root(c, target);
    if (!root) return;
    Scope *scope = scope_find(c, root->data.var_ref.name);
    if (!scope || !scope->stack_identity) return;
    if (target == root) {
        call_runtime(c, target, "__wky_mem_stack_invalidate", LLVMVoidTypeInContext(c->context), &scope->stack_identity, 1);
        return;
    }
    target_type = wky_resolve_type(c, target_type);
    if (!target_type || (target_type->kind != TYPE_STRUCT && target_type->kind != TYPE_ARRAY)) return;
    LLVMValueRef bytes = constant(c, LLVMABISizeOfType(c->target_data, get_llvm_type(c, target_type)));
    LLVMValueRef args[] = {scope->stack_identity, slot, bytes};
    call_runtime(c, target, "__wky_mem_stack_invalidate_range", LLVMVoidTypeInContext(c->context), args, 3);
}

LLVMValueRef wky_codegen_interface_value(StillCompiler *c, ASTNode *call) {
    ASTNode *arg = call->data.call.args;
    int borrowed = call->data_type->kind == TYPE_INTERFACE_VIEW;
    Type *type = wky_expr_type(c,arg);
    int direct_managed = borrowed && type && (type->kind == TYPE_REF || type->kind == TYPE_OWNER);
    LLVMValueRef container = NULL, slot = NULL;
    LLVMTypeRef llvm_type = NULL;
    if (borrowed && !direct_managed) {
        slot = wky_memory_lvalue(c,arg,&llvm_type,&container);
        type = wky_expr_type(c,arg);
    } else if (direct_managed) {
        type = wky_resolve_type(c,type->inner);
    }
    int stack = borrowed && !direct_managed && !container;
    if (!type || type->kind != TYPE_STRUCT)
        error(c,call,"dynamic interfaces require a concrete struct");
    if (!stack && !managed_element(c,type,0))
        error(c,call,"dynamic interfaces require a struct supported in managed storage");
    llvm_type = get_llvm_type(c,type);
    // A checked address needs at least one byte, even for an empty boxed struct.
    uint64_t bytes = LLVMABISizeOfType(c->target_data,llvm_type);
    LLVMValueRef size = constant(c,bytes ? bytes : 1);
    LLVMValueRef reference;
    if (stack) {
        wky_require_mutable(c,arg);
        if (wky_address_alignment(c,arg) && LLVMABIAlignmentOfType(c->target_data,llvm_type) > 1)
            error(c,arg,"a packed field cannot supply an aligned interface view");
        ASTNode *root = stack_lvalue_root(c,arg);
        Scope *scope = root ? scope_find(c,root->data.var_ref.name) : NULL;
        if (!scope || !scope->stack_identity ||
            (scope->node && scope->node->type == NODE_VAR_DECL &&
             (scope->node->data.var_decl.is_const || scope->node->data.var_decl.is_orbit)))
            error(c,arg,"borrow_interface requires a mutable struct binding, ref<T>, owner<T>, or subobject thereof");
        Type *root_type = wky_expr_type(c,root);
        LLVMValueRef root_bytes = constant(c,LLVMABISizeOfType(c->target_data,get_llvm_type(c,root_type)));
        LLVMValueRef root_layout = wky_contains_managed(c,root_type,1) ? wky_memory_layout(c,root_type) : LLVMConstNull(ptr(c));
        LLVMValueRef storage = arg == root ? scope->val : get_address(c,arg,NULL);
        LLVMValueRef args[] = {scope->stack_identity,scope->val,root_bytes,root_layout};
        call_runtime(c,call,"__wky_mem_stack_identity_layout",LLVMVoidTypeInContext(c->context),args,4);
        if (arg == root) {
            reference = wky_memory_load(c,scope->stack_identity,"stack_reference");
        } else {
            LLVMValueRef sub_layout = wky_contains_managed(c,type,1) ? wky_memory_layout(c,type) : LLVMConstNull(ptr(c));
            LLVMValueRef out = create_entry_block_alloca(c,ref_type(c),"stack_subview");
            LLVMValueRef sub_args[] = {out,scope->stack_identity,storage,constant(c,bytes),sub_layout};
            call_runtime(c,call,"__wky_mem_stack_subview",LLVMVoidTypeInContext(c->context),sub_args,5);
            reference = wky_memory_load(c,out,"stack_subview_reference");
        }
    } else if (borrowed && container) {
        wky_require_mutable(c,arg);
        if (wky_address_alignment(c,arg) && LLVMABIAlignmentOfType(c->target_data,llvm_type) > 1)
            error(c,arg,"a packed field cannot supply an aligned interface view");
        LLVMValueRef out = create_entry_block_alloca(c,ref_type(c),"interface_subview");
        LLVMValueRef args[] = {out,spill(c,container),slot,constant(c,bytes)};
        call_runtime(c,call,"__wky_mem_view",LLVMVoidTypeInContext(c->context),args,4);
        reference = wky_memory_load(c,out,"interface_subview_reference");
    } else if (borrowed) {
        reference = wky_memory_value(c,arg);
        // An empty or one-past reference cannot supply a self*.
        interface_address(c,call,reference,size);
    } else {
        reference = box_interface_receiver(c,call,arg,type,size);
    }
    LLVMValueRef value = LLVMGetUndef(get_llvm_type(c,call->data_type));
    value = LLVMBuildInsertValue(c->builder,value,reference,0,"interface_reference");
    return LLVMBuildInsertValue(c->builder,value,interface_table(c,call),1,"interface_value");
}

static LLVMValueRef resource_builtin(StillCompiler *c, ASTNode *n, int adopt) {
    ASTNode *arg = n->data.call.args;
    if (!arg || (adopt ? !arg->next || arg->next->next : arg->next != NULL)) {
        still_error(STILL_E_ARITY, n, "%s expects %u arguments",
                    adopt ? "adopt_resource" : "resource_address", adopt ? 2 : 1);
        exit(1);
    }
    wky_require_unsafe(c, n, adopt ? "adopting a raw resource" : "accessing a raw resource address");
    Type *type = wky_expr_type(c, arg);
    if (!adopt) {
        if (!type || type->kind != TYPE_RESOURCE) error(c, n, "resource_address requires a resource lvalue");
        if (arg->type != NODE_VAR_REF && arg->type != NODE_MEMBER_ACCESS &&
            arg->type != NODE_INDEX && arg->type != NODE_DEREF)
            error(c, n, "resource_address requires a resource lvalue");
        LLVMValueRef slot = get_address(c, arg, NULL);
        if (!slot) error(c, n, "resource_address requires a resource lvalue");
        return call_runtime(c, n, "__wky_mem_resource_address", ptr(c), &slot, 1);
    }

    ASTNode *cleanup = arg->next;
    const char *name = cleanup->type == NODE_VAR_REF ? cleanup->data.var_ref.name : NULL;
    LLVMValueRef callback = name ? LLVMGetNamedFunction(c->module, name) : NULL;
    FunctionSignature *signature = callback ? wky_source_signature(c, callback) : NULL;
    ASTNode *parameter = signature ? signature->declaration->data.func.args : NULL;
    int valid_callback = signature && !signature->declaration->data.func.is_drip &&
        !signature->declaration->data.func.has_receiver &&
        wky_member_visible(signature->declaration, n->module_name) &&
        signature->return_type && signature->return_type->kind == TYPE_VOID &&
        parameter && !parameter->next;
    if (!valid_callback) error(c, cleanup, "resource cleanup must name a visible Whisky function taking one raw pointer and returning void");
    LLVMValueRef address = codegen_expr(c, arg);
    // Foreign calls can establish their source type only once lowered.
    type = wky_expr_type(c, arg);
    if (!type || type->kind != TYPE_PTR || type->borrowed ||
        LLVMGetTypeKind(LLVMTypeOf(address)) != LLVMPointerTypeKind ||
        !wky_types_same(type, wky_resolve_type(c, parameter->data_type))) {
        error(c, n, "adopt_resource requires a raw pointer and a cleanup function with the same pointer type");
    }
    LLVMTypeRef rt = ref_type(c), i32 = LLVMInt32TypeInContext(c->context);
    LLVMValueRef out = create_entry_block_alloca(c, rt, "adopted_resource");
    LLVMValueRef args[] = {out, address, callback};
    LLVMValueRef ok = call_runtime(c, n, "__wky_mem_adopt", i32, args, 3);
    emit_check_or_trap(c, n, cond_to_bool(c, ok), "resource adoption failed");
    return LLVMBuildLoad2(c->builder, rt, out, "resource");
}

LLVMValueRef wky_memory_builtin(StillCompiler *c, ASTNode *n, const char *name) {
    if (!strcmp(name, "adopt_resource")) return resource_builtin(c, n, 1);
    if (!strcmp(name, "resource_address")) return resource_builtin(c, n, 0);
    const char *names[] = {"own", "try_own", "ref_of", "move", "clone", "try_clone", "release",
        "ref_slice", "mem_len", "allocated", "ref_overlaps", "arena", "arena_new", "try_arena_new", "remove",
        "mem_budget", "mem_metric", "resize", "try_resize", "mem_capacity", "cancel", NULL};
    unsigned which = 0;
    while (names[which] && strcmp(names[which], name)) ++which;
    if (!names[which]) return NULL;
    ASTNode *a = n->data.call.args;
    unsigned count = 0;
    for (ASTNode *it = a; it; it = it->next) ++count;
    unsigned arity = !strcmp(name, "arena") ? 0 : !strcmp(name, "ref_slice") ? 3 :
        (!strcmp(name, "arena_new") || !strcmp(name, "try_arena_new") ||
         !strcmp(name, "resize") || !strcmp(name, "try_resize") ||
         !strcmp(name, "ref_overlaps")) ? 2 : 1;
    if (count != arity) {
        still_error(STILL_E_ARITY, n, "%s expects %u arguments, got %u", name, arity, count);
        exit(1);
    }
    LLVMTypeRef rt = ref_type(c), vi = LLVMVoidTypeInContext(c->context);
    LLVMTypeRef i32 = LLVMInt32TypeInContext(c->context);
    Type *at = wky_expr_type(c, a);
    if (!strcmp(name,"move") || !strcmp(name,"release") || !strcmp(name,"resize") || !strcmp(name,"try_resize") || !strcmp(name,"cancel"))
        wky_require_mutable(c,a);
    if (at && at->kind==TYPE_HANDLE) {
        if (!strcmp(name,"cancel")) name="release";
        if (strcmp(name,"allocated") && strcmp(name,"move") && strcmp(name,"release"))
            error(c,n,"coroutine handles support move, cancel, release and allocated");
    }
    if (at && at->kind == TYPE_INTERFACE_BOX && !strcmp(name, "allocated")) {
        LLVMValueRef value = LLVMBuildLoad2(c->builder,get_llvm_type(c,at),get_address(c,a,NULL),"interface");
        LLVMValueRef owner = LLVMBuildExtractValue(c->builder,value,0,"interface_owner");
        return LLVMBuildIsNotNull(c->builder,LLVMBuildExtractValue(c->builder,owner,0,"descriptor"),"allocated");
    }
    if (at && at->kind == TYPE_INTERFACE_BOX &&
        strcmp(name,"move") && strcmp(name,"release") && strcmp(name,"clone") && strcmp(name,"try_clone"))
        error(c,n,"operation is unavailable for dynamic interface values");
    if (at && at->kind == TYPE_RESOURCE &&
        strcmp(name, "allocated") && strcmp(name, "move") && strcmp(name, "release"))
        error(c, n, "resources support move, release and allocated");
    if (!strcmp(name,"cancel")) error(c,n,"cancel requires a coroutine handle");
    if (a && a->type == NODE_VAR_REF && !at) (void)get_address(c,a,NULL);
    if (!strcmp(name,"resize") || !strcmp(name,"try_resize")) {
        if (!at || at->kind != TYPE_OWNER || a->type != NODE_VAR_REF || !managed_element(c,at->inner,0))
            error(c,n,"resize requires a named owner of supported managed elements");
        LLVMValueRef slot=get_address(c,a,NULL);
        for (StableFrame *f=c->stable_stack; f; f=f->next)
            if (f->slot==slot) error(c,n,"cannot resize a stable binding");
        LLVMValueRef args[]={slot,integer_arg(c,a->next),element_size(c,at->inner)};
        LLVMValueRef ok=call_runtime(c,n,"__wky_mem_resize",i32,args,3);
        if (!strcmp(name,"try_resize")) return cond_to_bool(c,ok);
        emit_check_or_trap(c,n,cond_to_bool(c,ok),"managed resize failed");
        return ok;
    }
    if (!strcmp(name, "mem_budget")) {
        LLVMValueRef arg = integer_arg(c, a);
        return call_runtime(c,n, "__wky_mem_budget", vi, &arg, 1);
    }
    if (!strcmp(name, "mem_metric")) {
        LLVMValueRef arg = integer_arg(c, a);
        arg = LLVMBuildTrunc(c->builder, arg, i32, "metric_id");
        return call_runtime(c,n, "__wky_mem_metric", i64(c), &arg, 1);
    }
    if (!strcmp(name, "own") || !strcmp(name, "try_own") || !strcmp(name, "arena") ||
        !strcmp(name, "arena_new") || !strcmp(name, "try_arena_new")) {
        Type *t = n->data_type;
        int arena = !strcmp(name, "arena");
        int child = !strcmp(name, "arena_new") || !strcmp(name, "try_arena_new");
        if (!t || t->kind != (arena ? TYPE_ARENA : child ? TYPE_REF : TYPE_OWNER))
            error(c, n, "annotate allocation with owner<T>, ref<T> for arena_new, or arena");
        if (!arena && !managed_element(c, t->inner, 0))
            error(c, n, "managed allocation requires scalar, ref, owner, fixed array, or supported struct elements");
        LLVMValueRef out = create_entry_block_alloca(c, rt, "new_owner");
        LLVMValueRef args[4] = {out};
        unsigned argc = 1;
        if (child) {
            if (!at || at->kind != TYPE_ARENA) error(c, n, "arena_new requires an arena");
            args[argc++] = spill(c, wky_memory_value(c, a));
        }
        if (!arena) {
            args[argc++] = integer_arg(c, child ? a->next : a);
            args[argc++] = element_size(c, t->inner);
        }
        int hooks = !arena && wky_value_contains_lifecycle(c,t->inner);
        if (hooks) args[argc-1] = wky_memory_layout(c,t->inner);
        LLVMValueRef ok = call_runtime(c,n, arena ? "__wky_mem_arena" : child ?
            (hooks ? "__wky_mem_arena_values" : "__wky_mem_arena_alloc") :
            (hooks ? "__wky_mem_alloc_values" : "__wky_mem_alloc"), i32, args, argc);
        if (strncmp(name, "try_", 4))
            emit_check_or_trap(c, n, cond_to_bool(c, ok), "managed allocation failed");
        return LLVMBuildLoad2(c->builder, rt, out, "allocated_reference");
    }
    if (!wky_is_managed(at) && wky_contains_managed(c,at,1) &&
        (!strcmp(name,"move") || !strcmp(name,"release") || !strcmp(name,"clone") || !strcmp(name,"try_clone"))) {
        wky_check_value_type(c,n,at);
        LLVMTypeRef type=NULL;
        LLVMValueRef container=NULL, slot=wky_memory_lvalue(c,a,&type,&container);
        if (!slot) slot=get_address(c,a,&type);
        if (!slot || !type) error(c,n,"owned aggregate operations require an lvalue; bind the temporary first");
        LLVMValueRef layout=wky_memory_layout(c,at);
        if (!strcmp(name,"release")) {
            if (!container) wky_memory_stack_invalidate(c,a,slot,at);
            if (container) {
                LLVMValueRef args[]={slot,layout,spill(c,container)};
                return call_runtime(c,n,"__wky_mem_value_clear",vi,args,3);
            }
            LLVMValueRef args[]={slot,layout};
            return call_runtime(c,n,"__wky_mem_value_drop",vi,args,2);
        }
        LLVMValueRef out=create_entry_block_alloca(c,type,"owned_value_result");
        LLVMValueRef guard=container ? spill(c,container) : LLVMConstNull(ptr(c));
        LLVMValueRef args[]={out,slot,layout,guard};
        if (!strcmp(name,"move")) {
            if (!container) wky_memory_stack_invalidate(c,a,slot,at);
            call_runtime(c,n,"__wky_mem_value_take",vi,args,4);
        } else {
            if (wky_value_contains_external_owner(c,at)) error(c,n,"coroutine handles cannot be cloned; resources and dynamic interfaces also require move");
            if (wky_value_contains_arena(c,at)) error(c,n,"arenas cannot be cloned; move the owning value instead");
            LLVMValueRef ok=call_runtime(c,n,"__wky_mem_value_clone",i32,args,4);
            if (!strcmp(name,"clone")) emit_check_or_trap(c,n,cond_to_bool(c,ok),"owned value clone failed");
        }
        n->data_type=at;
        return LLVMBuildLoad2(c->builder,type,out,"owned_value_result");
    }
    if (!wky_is_managed(at) && strcmp(name,"ref_of"))
        error(c, n, "memory operation expects an owner or reference");
    if (!strcmp(name, "move") || !strcmp(name, "release") || !strcmp(name, "remove")) {
        int remove = !strcmp(name, "remove");
        int lvalue=a->type==NODE_VAR_REF || a->type==NODE_MEMBER_ACCESS || a->type==NODE_INDEX || a->type==NODE_DEREF;
        if ((!remove && !wky_is_owner(at)) || (remove && at->kind != TYPE_REF) || !lvalue)
            error(c, n, "move/release require an owning lvalue; remove requires an arena reference");
        LLVMValueRef container=NULL;
        LLVMValueRef slot=wky_memory_lvalue(c,a,NULL,&container);
        if (!slot) slot=get_address(c,a,NULL);
        for (StableFrame *f = c->stable_stack; f; f = f->next)
            if (f->slot == slot) error(c, n, "cannot move or invalidate a stable binding");
        if (!strcmp(name, "move")) {
            if (container) {
                LLVMValueRef out=create_entry_block_alloca(c,rt,"moved_field");
                LLVMValueRef args[]={out,slot,spill(c,container)};
                call_runtime(c,n,"__wky_mem_take",vi,args,3);
                return LLVMBuildLoad2(c->builder,rt,out,"moved_owner");
            }
            if (a->type != NODE_VAR_REF || !LLVMIsAAllocaInst(slot)) {
                LLVMValueRef out = create_entry_block_alloca(c,rt,"moved_owner");
                LLVMValueRef args[] = {out,slot};
                call_runtime(c,n,"__wky_mem_take_root",vi,args,2);
                return wky_memory_load(c,out,"moved_owner");
            }
            LLVMValueRef value = wky_memory_load(c,slot,"moved_owner");
            LLVMBuildStore(c->builder, LLVMConstNull(rt), slot);
            return value;
        }
        return call_runtime(c,n, remove ? "__wky_mem_remove" : "__wky_mem_drop", vi, &slot, 1);
    }
    if (!strcmp(name,"ref_of") && !wky_is_managed(at)) {
        LLVMTypeRef type=NULL;
        LLVMValueRef container=NULL, slot=wky_memory_lvalue(c,a,&type,&container);
        at=wky_expr_type(c,a);
        if (!slot || !container || !at || !managed_element(c,at,0))
            error(c,n,"ref_of requires managed storage; stack and raw addresses cannot acquire managed identity");
        if (wky_address_alignment(c,a) && LLVMABIAlignmentOfType(c->target_data,type) > 1)
            error(c,n,"a packed field cannot supply an aligned reference");
        Type *borrowed=arena_alloc(c->arena,sizeof(*borrowed));
        borrowed->kind=TYPE_REF;
        borrowed->inner=at->kind==TYPE_ARRAY ? at->inner : at;
        n->data_type=borrowed;
        LLVMValueRef out=create_entry_block_alloca(c,rt,"subobject_reference");
        LLVMValueRef args[]={out,spill(c,container),slot,LLVMSizeOf(type)};
        call_runtime(c,n,"__wky_mem_view",vi,args,4);
        return LLVMBuildLoad2(c->builder,rt,out,"subobject_reference");
    }
    LLVMValueRef value = wky_memory_value(c, a);
    if (!strcmp(name, "ref_overlaps")) {
        Type *bt = wky_resolve_type(c, wky_expr_type(c, a->next));
        if (!bt || (bt->kind != TYPE_OWNER && bt->kind != TYPE_REF))
            error(c, n, "ref_overlaps requires two owner or ref values");
        LLVMValueRef other = wky_memory_value(c, a->next);
        LLVMValueRef ad = LLVMBuildExtractValue(c->builder, value, 0, "a_desc");
        LLVMValueRef bd = LLVMBuildExtractValue(c->builder, other, 0, "b_desc");
        LLVMValueRef ag = LLVMBuildExtractValue(c->builder, value, 1, "a_gen");
        LLVMValueRef bg = LLVMBuildExtractValue(c->builder, other, 1, "b_gen");
        LLVMValueRef ao = LLVMBuildExtractValue(c->builder, value, 2, "a_off");
        LLVMValueRef bo = LLVMBuildExtractValue(c->builder, other, 2, "b_off");
        LLVMValueRef ae = LLVMBuildExtractValue(c->builder, value, 3, "a_ext");
        LLVMValueRef be = LLVMBuildExtractValue(c->builder, other, 3, "b_ext");
        LLVMTypeRef i64 = LLVMInt64TypeInContext(c->context);
        LLVMValueRef zero = LLVMConstInt(i64, 0, 0);
        LLVMValueRef same_desc = LLVMBuildICmp(c->builder, LLVMIntEQ, ad, bd, "same_desc");
        LLVMValueRef live_desc = LLVMBuildIsNotNull(c->builder, ad, "nonnull_desc");
        LLVMValueRef same_gen = LLVMBuildICmp(c->builder, LLVMIntEQ, ag, bg, "same_gen");
        LLVMValueRef a_nz = LLVMBuildICmp(c->builder, LLVMIntUGT, ae, zero, "a_nonempty");
        LLVMValueRef b_nz = LLVMBuildICmp(c->builder, LLVMIntUGT, be, zero, "b_nonempty");
        LLVMValueRef a_lt_b = LLVMBuildICmp(c->builder, LLVMIntULT, ao, bo, "a_lt_b");
        LLVMValueRef d_ab = LLVMBuildSub(c->builder, bo, ao, "d_ab");
        LLVMValueRef d_ba = LLVMBuildSub(c->builder, ao, bo, "d_ba");
        LLVMValueRef ov_ab = LLVMBuildICmp(c->builder, LLVMIntULT, d_ab, ae, "ov_ab");
        LLVMValueRef ov_ba = LLVMBuildICmp(c->builder, LLVMIntULT, d_ba, be, "ov_ba");
        LLVMValueRef range_ov = LLVMBuildSelect(c->builder, a_lt_b, ov_ab, ov_ba, "range_ov");
        LLVMValueRef ok = LLVMBuildAnd(c->builder, live_desc, same_desc, "ov1");
        ok = LLVMBuildAnd(c->builder, ok, same_gen, "ov2");
        ok = LLVMBuildAnd(c->builder, ok, a_nz, "ov3");
        ok = LLVMBuildAnd(c->builder, ok, b_nz, "ov4");
        return LLVMBuildAnd(c->builder, ok, range_ov, "overlaps");
    }
    if (!strcmp(name, "allocated"))
        return LLVMBuildIsNotNull(c->builder, LLVMBuildExtractValue(c->builder, value, 0, "descriptor"), "allocated");
    if (!strcmp(name, "ref_of")) {
        if (at->kind == TYPE_ARENA) error(c, n, "borrow arena objects with arena_new");
        return value;
    }
    if (at->kind == TYPE_ARENA) error(c, n, "operation requires an allocation, not an arena");
    if (!strcmp(name, "mem_len"))
        return LLVMBuildUDiv(c->builder, LLVMBuildExtractValue(c->builder, value, 3, "extent"),
                             element_size(c, at->inner), "length");
    LLVMValueRef in = spill(c, value);
    if (!strcmp(name,"mem_capacity")) {
        LLVMValueRef capacity=call_runtime(c,n,"__wky_mem_capacity",i64(c),&in,1);
        return LLVMBuildUDiv(c->builder,capacity,element_size(c,at->inner),"capacity");
    }
    LLVMValueRef out = create_entry_block_alloca(c, rt, "memory_result");
    if (!strcmp(name, "ref_slice")) {
        LLVMValueRef start=integer_arg(c,a->next), end=integer_arg(c,a->next->next);
        LLVMValueRef args[] = {out, in, start, end,
                               element_size(c, at->inner)};
        call_runtime(c,n, "__wky_mem_slice", vi, args, 5);
    } else {
        if (wky_value_contains_external_owner(c,at)) error(c,n,"coroutine handles cannot be cloned; resources and dynamic interfaces also require move");
        if (!managed_element(c, at->inner, 0)) error(c, n, "clone requires supported managed elements");
        LLVMValueRef args[] = {out, in};
        LLVMValueRef ok = call_runtime(c,n, "__wky_mem_clone", i32, args, 2);
        if (!strcmp(name, "clone")) emit_check_or_trap(c, n, cond_to_bool(c, ok), "managed clone failed");
    }
    return LLVMBuildLoad2(c->builder, rt, out, "memory_result");
}
