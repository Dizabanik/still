#include "backend/internal.h"

LLVMValueRef wky_dynamic_interface_call(StillCompiler *c, ASTNode *call) {
    ASTNode *method = call->data.call.interface_method, *receiver = call->data.call.args;
    unsigned count = 1;
    for (ASTNode *arg = method->data.func.args->next; arg; arg = arg->next) ++count;
    LLVMTypeRef *types = arena_alloc(c->arena,count * sizeof(*types));
    LLVMValueRef *values = arena_alloc(c->arena,count * sizeof(*values));
    LLVMValueRef *received = arena_alloc(c->arena,count * sizeof(*received));
    unsigned char *labelled = arena_alloc(c->arena,count);
    ASTNode **parameters = arena_alloc(c->arena,count * sizeof(*parameters));
    LLVMTypeRef pointer = LLVMPointerTypeInContext(c->context,0);
    types[0] = pointer;
    unsigned index = 1;
    for (ASTNode *arg = method->data.func.args->next; arg; arg = arg->next) {
        parameters[index] = arg;
        types[index++] = get_llvm_type(c,arg->data_type);
    }

    Type *receiver_type = wky_expr_type(c,receiver);
    LLVMValueRef interface;
    if (receiver_type->kind == TYPE_INTERFACE_BOX) {
        wky_require_mutable(c,receiver);
        if (receiver->type != NODE_VAR_REF && receiver->type != NODE_MEMBER_ACCESS &&
            receiver->type != NODE_INDEX && receiver->type != NODE_DEREF) {
            still_error(STILL_E_TYPE,receiver,"bind the dynamic interface before calling a method"); exit(1);
        }
        LLVMValueRef slot = get_address(c,receiver,NULL);
        interface = LLVMBuildLoad2(c->builder,get_llvm_type(c,receiver_type),slot,"interface");
    } else {
        interface = codegen_expr(c,receiver);
    }
    LLVMValueRef reference = LLVMBuildExtractValue(c->builder,interface,0,"interface_reference");
    DeferFrame *saved = c->defer_stack;
    // The dynamic target and argument evaluation can reach aliases. Keep
    // the payload alive across both, even if they can release its container.
    LLVMValueRef slot = create_entry_block_alloca(c,LLVMTypeOf(reference),"interface_pin");
    LLVMBuildStore(c->builder,reference,slot);
    LLVMValueRef guard = wky_memory_pin(c,call,slot);
    values[0] = c->defer_stack->memory_data;
    LLVMValueRef table = LLVMBuildExtractValue(c->builder,interface,1,"interface_table");
    LLVMValueRef offset = LLVMConstInt(LLVMInt64TypeInContext(c->context),call->data.call.interface_method_count,0);
    LLVMValueRef field = LLVMBuildGEP2(c->builder,pointer,table,&offset,1,"interface_method_slot");
    LLVMValueRef target = LLVMBuildLoad2(c->builder,pointer,field,"interface_method");

    for (ASTNode *arg = receiver->next; arg; arg = arg->next)
        if (arg->has_arg_label)
            for (unsigned i = 1; i < count; ++i)
                if (!strcmp(parameters[i]->data.var_decl.name,arg->arg_label)) labelled[i] = 1;
    unsigned position = 1, provided = 1;
    for (ASTNode *arg = receiver->next; arg; arg = arg->next) {
        unsigned i = count;
        if (arg->has_arg_label) {
            for (unsigned j = 1; j < count; ++j)
                if (!strcmp(parameters[j]->data.var_decl.name,arg->arg_label)) { i = j; break; }
        } else {
            while (position < count && (values[position] || labelled[position])) ++position;
            i = position++;
        }
        if (i >= count || values[i]) {
            still_error(STILL_E_ARGS,arg,"unknown, duplicate or excess interface method argument"); exit(1);
        }
        Type *expected = parameters[i]->data_type;
        wky_literal_context(c,arg,expected);
        LLVMValueRef val = wky_array_view(c,arg,expected);
        if (!val) {
            val = codegen_expr(c,arg);
            val = coerce_value(c,val,wky_expr_type(c,arg),types[i],expected);
        }
        values[i] = val;
        if (wky_contains_managed(c,expected,1)) {
            received[i] = create_entry_block_alloca(c,types[i],"interface_argument_cleanup");
            LLVMBuildStore(c->builder,val,received[i]);
            wky_memory_defer_value(c,received[i],expected);
        }
        ++provided;
    }
    if (provided != count) {
        still_error(STILL_E_ARITY,call,"interface method expects %u arguments",count-1); exit(1);
    }
    LLVMTypeRef signature = LLVMFunctionType(get_llvm_type(c,method->data.func.ret_type),types,count,0);
    LLVMValueRef value = LLVMBuildCall2(c->builder,signature,target,values,count,"");
    for (unsigned i = 1; i < count; ++i)
        if (received[i]) LLVMBuildStore(c->builder,LLVMConstNull(types[i]),received[i]);
    wky_memory_cleanup(c,guard,1);
    c->defer_stack = saved;
    return value;
}
