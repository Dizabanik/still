#include "backend/internal.h"

static FunctionSignature *index_method(StillCompiler *c, ASTNode *site, const char *name,
                                       const char *member, ASTNode *object, ASTNode *key, ASTNode *value) {
    size_t length = strlen(name) + strlen(member) + 3;
    char *qualified = arena_alloc(c->arena, length);
    snprintf(qualified, length, "%s__%s", name, member);
    const char *symbol = qualified;
    int count = value ? 3 : 2;
    if (is_overloaded_name(c, qualified)) {
        ASTNode receiver = *object, index = *key, operand = {0};
        receiver.next = &index;
        index.next = NULL;
        if (value) {
            operand = *value;
            operand.next = NULL;
            index.next = &operand;
        }
        symbol = resolve_overload(c, site, qualified, &receiver);
        if (!symbol) {
            still_error(STILL_E_TYPE, site, "no overload of `%s` matches the indexed arguments", qualified);
            exit(1);
        }
    }
    LLVMValueRef function = LLVMGetNamedFunction(c->module, symbol);
    FunctionSignature *signature = function ? wky_source_signature(c, function) : NULL;
    if (!signature || (int)LLVMCountParams(function) != count) {
        still_error(STILL_E_ARGS, site, "`%s` requires a receiver and %d indexed argument(s)", qualified, count - 1);
        exit(1);
    }
    if (!wky_member_visible(signature->declaration, site->module_name)) {
        still_error(STILL_E_SCOPE, site, "private index method `%s`", qualified);
        exit(1);
    }
    wky_check_call_safety(c, site, function);
    return signature;
}

static int pointer_receiver(FunctionSignature *method, Type *type) {
    Type *receiver = method->parameters[0];
    return receiver && (receiver->kind == TYPE_PTR || receiver->kind == TYPE_AMP) &&
        wky_types_same(receiver->inner, type);
}

static LLVMValueRef index_argument(StillCompiler *c, LLVMValueRef input, Type *type,
                                   FunctionSignature *method, unsigned parameter) {
    return coerce_value(c, input, type, LLVMTypeOf(LLVMGetParam(method->function, parameter)),
        method->parameters[parameter]);
}

static LLVMValueRef read_index(StillCompiler *c, ASTNode *site, FunctionSignature *method,
                               LLVMValueRef address, LLVMValueRef key, Type *key_type, Type *receiver_type) {
    LLVMValueRef self = address;
    if (!pointer_receiver(method, receiver_type)) {
        if (!wky_types_same(method->parameters[0], receiver_type) || wky_contains_managed(c, receiver_type, 1)) {
            still_error(STILL_E_TYPE, site, "index getter needs a copyable value receiver or a matching pointer receiver");
            exit(1);
        }
        self = LLVMBuildLoad2(c->builder, get_llvm_type(c, receiver_type), address, "indexed_self");
    }
    if (!method->return_type || method->return_type->kind == TYPE_VOID || method->declaration->data.func.is_drip) {
        still_error(STILL_E_TYPE, site, "index getter must return a value without suspending");
        exit(1);
    }
    site->data_type = method->return_type;
    key = index_argument(c, key, key_type, method, 1);
    return LLVMBuildCall2(c->builder, LLVMGlobalGetValueType(method->function), method->function,
        (LLVMValueRef[]){self, key}, 2, "indexed_value");
}

static LLVMValueRef index_address(StillCompiler *c, ASTNode *object, LLVMValueRef *container) {
    Type *type = index_base_struct_type(c,object);
    if (wky_address_alignment(c,object) && LLVMABIAlignmentOfType(c->target_data,get_llvm_type(c,type)) > 1) {
        still_error(STILL_E_TYPE,object,"a packed field cannot supply an aligned index receiver"); exit(1);
    }
    LLVMValueRef address = wky_memory_lvalue(c, object, NULL, container);
    if (!address) address = get_address(c, object, NULL);
    if (!address) {
        still_error(STILL_E_TYPE, object, "bind the indexed struct to a variable before indexing it");
        exit(1);
    }
    return address;
}

LLVMValueRef codegen_index_overload(StillCompiler *c, ASTNode *node) {
    ASTNode *object = node->data.index.object, *key = node->data.index.index;
    Type *type = index_base_struct_type(c, object);
    FunctionSignature *method = index_method(c, node, type->name, "self_index", object, key, NULL);
    int borrows = pointer_receiver(method, type);
    if (borrows) wky_require_mutable(c, object);
    LLVMValueRef container = NULL, guard = NULL;
    DeferFrame *saved_defers = c->defer_stack;
    LLVMValueRef address = index_address(c, object, &container);
    int invalidating_key = container && wky_expr_may_invalidate(c, key);
    if (container && borrows && (invalidating_key || !wky_preserves_storage(c, method->declaration)))
        guard = wky_memory_borrow_pin(c, node, container);
    LLVMValueRef index = codegen_expr(c, key);
    if (invalidating_key && !borrows)
        address = wky_memory_write_address(c, address, get_llvm_type(c, type), container);
    LLVMValueRef result = read_index(c, node, method, address, index, wky_expr_type(c, key), type);
    if (guard) wky_memory_cleanup(c, guard, 1);
    c->defer_stack = saved_defers;
    return result;
}

int codegen_index_store(StillCompiler *c, ASTNode *assignment) {
    ASTNode *node = assignment->data.assign.target;
    ASTNode *object = node->data.index.object, *key = node->data.index.index;
    Type *type = index_base_struct_type(c, object);
    if (!type || !impl_has_method(c, type->name, "self_index_set")) return 0;

    ASTNode *value = assignment->data.assign.value;
    int compound = value->type == NODE_BINARY_OP && value->data.bin_op.left == node;
    FunctionSignature *getter = NULL;
    if (compound) {
        if (!impl_has_method(c, type->name, "self_index")) {
            still_error(STILL_E_TYPE, node, "compound indexed assignment requires self_index");
            exit(1);
        }
        getter = index_method(c, node, type->name, "self_index", object, key, NULL);
        node->data_type = value->data_type = getter->return_type;
    }
    FunctionSignature *setter = index_method(c, node, type->name, "self_index_set", object, key, value);
    if (!pointer_receiver(setter, type) || !setter->return_type || setter->return_type->kind != TYPE_VOID) {
        still_error(STILL_E_TYPE, node, "index setter must return void and take a matching pointer receiver");
        exit(1);
    }
    LLVMValueRef container = NULL, guard = NULL;
    DeferFrame *saved_defers = c->defer_stack;
    LLVMValueRef address = index_address(c, object, &container);
    ASTNode *rhs = compound ? value->data.bin_op.right : value;
    if (container && (wky_expr_may_invalidate(c, key) || wky_expr_may_invalidate(c, rhs) ||
        !wky_preserves_storage(c, setter->declaration) || (getter && !wky_preserves_storage(c, getter->declaration))))
        guard = wky_memory_borrow_pin(c, node, container);
    LLVMValueRef index = codegen_expr(c, key);
    Type *key_type = wky_expr_type(c, key);
    LLVMValueRef result;
    if (getter) {
        LLVMValueRef old = read_index(c, node, getter, address, index, key_type, type);
        LLVMValueRef operand = codegen_expr(c, rhs);
        result = build_binop(c, value, old, operand);
    } else {
        wky_literal_context(c, rhs, setter->parameters[2]);
        result = codegen_expr(c, rhs);
    }
    LLVMValueRef setter_key = index_argument(c, index, key_type, setter, 1);
    LLVMValueRef setter_value = index_argument(c, result, wky_expr_type(c, value), setter, 2);
    LLVMBuildCall2(c->builder, LLVMGlobalGetValueType(setter->function), setter->function,
        (LLVMValueRef[]){address, setter_key, setter_value}, 3, "");
    if (guard) wky_memory_cleanup(c, guard, 1);
    c->defer_stack = saved_defers;
    return 1;
}
