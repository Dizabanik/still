#include "backend/internal.h"
#include <llvm-c/BitReader.h>
#include <llvm-c/Linker.h>
#include <errno.h>
#include <spawn.h>
#include <sys/wait.h>
#include <unistd.h>

extern char **environ;

typedef struct CRecord {
    ASTNode *decl;
    unsigned id;
    struct CRecord *next;
    int writing;
} CRecord;

typedef struct CAdapter {
    ASTNode *decl;
    LLVMValueRef whisky;
    const char *transport;
    unsigned id;
    struct CAdapter *next;
} CAdapter;

typedef struct CCallback {
    Type *type;
    uint64_t id;
    struct CCallback *next;
} CCallback;

typedef struct AdaptedCallback {
    Type *type;
    uint64_t id;
    const char *helper;
    const char *trampoline;
    LLVMValueRef tramp_fn;
    LLVMTypeRef tramp_type;
    struct AdaptedCallback *next;
} AdaptedCallback;

typedef struct {
    StillCompiler *compiler;
    FILE *source;
    CRecord *records;
    unsigned record_count;
    CCallback *callbacks;
    int public_header;
    int cpp_facade;
} COutput;

static Type default_return = {.kind=TYPE_I32};

static Type *native_return(ASTNode *node) {
    Type *type = node->type == NODE_EXTERN_FN ? node->data.extern_fn.ret_type : node->data.func.ret_type;
    return type ? type : &default_return;
}

static ASTNode *native_args(ASTNode *node) {
    return node->type == NODE_EXTERN_FN ? node->data.extern_fn.args : node->data.func.args;
}

static const char *native_name(ASTNode *node) {
    return node->type == NODE_EXTERN_FN ? node->data.extern_fn.name : node->data.func.name;
}

static ASTNode *record_decl(StillCompiler *c, Type *type) {
    if (type->kind != TYPE_STRUCT || !type->name) return NULL;
    for (ASTNode *node = c->program_root->next; node; node = node->next) {
        if (node->type == NODE_STRUCT_DECL && node->data.struct_decl.is_c_layout &&
            !strcmp(node->data.struct_decl.name,type->name)) return node;
    }
    return NULL;
}

static const char *scalar(TypeKind kind) {
    switch (kind) {
    case TYPE_VOID: return "void";
    case TYPE_BOOL: return "_Bool";
    case TYPE_CHAR: return "char";
    case TYPE_I8: return "__INT8_TYPE__";
    case TYPE_U8: return "__UINT8_TYPE__";
    case TYPE_I16: return "__INT16_TYPE__";
    case TYPE_U16: return "__UINT16_TYPE__";
    case TYPE_I32: return "__INT32_TYPE__";
    case TYPE_U32: return "__UINT32_TYPE__";
    case TYPE_I64: return "__INT64_TYPE__";
    case TYPE_U64: return "__UINT64_TYPE__";
    case TYPE_F32: return "float";
    case TYPE_F64: return "double";
    default: return NULL;
    }
}

static const char *header_scalar(TypeKind kind) {
    switch (kind) {
    case TYPE_BOOL: return "bool";
    case TYPE_I8: return "int8_t";
    case TYPE_U8: return "uint8_t";
    case TYPE_I16: return "int16_t";
    case TYPE_U16: return "uint16_t";
    case TYPE_I32: return "int32_t";
    case TYPE_U32: return "uint32_t";
    case TYPE_I64: return "int64_t";
    case TYPE_U64: return "uint64_t";
    default: return scalar(kind);
    }
}

static int native_type(StillCompiler *c, Type *type, int allow_void) {
    type = wky_resolve_type(c,type);
    if (!type || type->borrowed) return 0;
    if (type->kind == TYPE_PTR) {
        Type *pointee = wky_resolve_type(c,type->inner);
        return pointee && (pointee->kind == TYPE_STRUCT ? record_decl(c,pointee) != NULL :
                           native_type(c,pointee,1));
    }
    if (type->kind == TYPE_STRUCT) {
        ASTNode *record = record_decl(c,type);
        return record && !record->data.struct_decl.is_opaque;
    }
    if (type->kind == TYPE_CALLBACK) return wky_validate_c_callback(c,type);
    return scalar(type->kind) && (allow_void || type->kind != TYPE_VOID);
}

static LLVMValueRef read_slot(LLVMBuilderRef builder, LLVMTypeRef type, LLVMValueRef slot);
static LLVMTypeRef slot_type(LLVMTypeRef type);
static void write_slot(LLVMBuilderRef builder, LLVMValueRef value, LLVMValueRef slot);

static uint64_t callback_id(StillCompiler *c, Type *type) {
    const unsigned char *key = (const unsigned char *)wky_type_key(c, type);
    uint64_t id = UINT64_C(14695981039346656037);
    for (; *key; ++key) id = (id ^ *key) * UINT64_C(1099511628211);
    return id;
}

static int callback_direct_value(StillCompiler *c, Type *type, int allow_void) {
    type = wky_resolve_type(c,type);
    if (!type || type->borrowed) return 0;
    switch (type->kind) {
    case TYPE_VOID: return allow_void;
    case TYPE_I32: case TYPE_U32: case TYPE_I64: case TYPE_U64:
    case TYPE_F32: case TYPE_F64: return 1;
    case TYPE_PTR: return native_type(c,type,0);
    default: return 0;
    }
}

static int callback_value(StillCompiler *c, Type *type, int allow_void) {
    return native_type(c,type,allow_void);
}

static int callback_needs_adapter(StillCompiler *c, Type *type) {
    if (!callback_direct_value(c, type->inner, 1)) return 1;
    for (int i = 0; i < type->argument_count; ++i)
        if (!callback_direct_value(c, type->arguments[i], 0)) return 1;
    return 0;
}

static AdaptedCallback *register_adapted_callback(StillCompiler *c, Type *type) {
    uint64_t id = callback_id(c, type);
    for (AdaptedCallback *entry = c->adapted_callbacks; entry; entry = entry->next)
        if (entry->id == id && wky_types_same(entry->type, type)) return entry;
    char helper_name[48];
    char tramp_name[48];
    snprintf(helper_name, sizeof(helper_name), "__wky_c_cb_call_%016" PRIx64, id);
    snprintf(tramp_name, sizeof(tramp_name), "__wky_c_cb_tramp_%016" PRIx64, id);
    AdaptedCallback *entry = arena_alloc(c->arena, sizeof(*entry));
    *entry = (AdaptedCallback){type, id, arena_strdup(c->arena, helper_name),
                               arena_strdup(c->arena, tramp_name), NULL, NULL, c->adapted_callbacks};
    c->adapted_callbacks = entry;
    return entry;
}

int wky_validate_c_callback(StillCompiler *c, Type *type) {
    if (type->argument_count > 16 || !callback_value(c,type->inner,1)) return 0;
    for (int i = 0; i < type->argument_count; ++i)
        if (!callback_value(c,type->arguments[i],0)) return 0;
    return 1;
}

static LLVMTypeRef callback_function_type(StillCompiler *c, Type *type, LLVMTypeRef *parameters) {
    for (int i = 0; i < type->argument_count; ++i)
        parameters[i] = get_llvm_type(c,type->arguments[i]);
    return LLVMFunctionType(get_llvm_type(c,type->inner),parameters,type->argument_count,0);
}

LLVMValueRef wky_c_callback_address(StillCompiler *c, ASTNode *node) {
    ASTNode *binding = node->data.deref.expr;
    if (binding->type != NODE_VAR_REF) return NULL;
    const char *name = binding->data.var_ref.name;
    if (scope_find(c,name)) return NULL;
    LLVMValueRef body = LLVMGetNamedFunction(c->module,name);
    FunctionSignature *signature = body ? wky_source_signature(c,body) : NULL;
    if (!signature) return NULL;
    if (!signature->declaration->data.func.is_c_abi ||
        !wky_member_visible(signature->declaration,node->module_name)) {
        still_error(STILL_E_TYPE,node,"taking a native callback address requires a visible @c_abi function");
        exit(1);
    }
    Type *type = arena_alloc(c->arena,sizeof(*type));
    *type = (Type){.kind=TYPE_CALLBACK,.inner=signature->return_type,
                   .arguments=signature->parameters,.argument_count=(int)LLVMCountParams(body)};
    get_llvm_type(c,type);
    node->data_type = type;
    size_t length = strlen(name) + sizeof("__wky_callback_");
    char *symbol = arena_alloc(c->arena,length);
    snprintf(symbol,length,"__wky_callback_%s",name);
    LLVMValueRef entry = LLVMGetNamedFunction(c->module,symbol);
    if (!entry) {
        entry = LLVMAddFunction(c->module,symbol,LLVMGlobalGetValueType(body));
        LLVMAddTargetDependentFunctionAttr(entry,"wky.callback",name);
        if (callback_needs_adapter(c,type))
            LLVMAddTargetDependentFunctionAttr(entry,"wky.callback.adapted","true");
    }
    return entry;
}

LLVMValueRef wky_c_callback_call(StillCompiler *c, ASTNode *node, Type *type) {
    wky_require_unsafe(c,node,"calling a native callback");
    if (!wky_validate_c_callback(c,type)) {
        still_error(STILL_E_TYPE,node,"callback signatures require C scalars, C pointers, callbacks or complete @c_layout records");
        exit(1);
    }
    LLVMValueRef target = codegen_expr(c,node->data.call.callee);
    emit_check_or_trap(c,node,LLVMBuildIsNotNull(c->builder,target,"callback_present"),"null callback");
    size_t count = type->argument_count ? (size_t)type->argument_count : 1;
    LLVMTypeRef *parameters = arena_alloc(c->arena,count * sizeof(*parameters));
    LLVMValueRef *values = arena_alloc(c->arena,count * sizeof(*values));
    LLVMTypeRef fn = callback_function_type(c,type,parameters);
    int index = 0;
    for (ASTNode *arg = node->data.call.args; arg; arg = arg->next) {
        if (index == type->argument_count || arg->has_arg_label) {
            still_error(STILL_E_ARGS,node,"a callback requires %d positional arguments",type->argument_count);
            exit(1);
        }
        Type *expected = type->arguments[index];
        wky_literal_context(c,arg,expected);
        LLVMValueRef value = codegen_expr(c,arg);
        values[index] = coerce_value(c,value,wky_expr_type(c,arg),parameters[index],expected);
        ++index;
    }
    if (index != type->argument_count) {
        still_error(STILL_E_ARITY,node,"a callback requires %d arguments",type->argument_count);
        exit(1);
    }
    node->data_type = type->inner;
    if (!callback_needs_adapter(c, type))
        return LLVMBuildCall2(c->builder,fn,target,values,index,"");

    AdaptedCallback *entry = register_adapted_callback(c, type);
    LLVMTypeRef ret_ll = get_llvm_type(c, type->inner);
    unsigned returns_value = LLVMGetTypeKind(ret_ll) != LLVMVoidTypeKind;
    unsigned arg_count = (unsigned)type->argument_count;
    LLVMTypeRef pointer = LLVMPointerTypeInContext(c->context, 0);
    if (!entry->tramp_fn) {
        LLVMTypeRef *tramp_params = arena_alloc(c->arena, (1u + arg_count) * sizeof(*tramp_params));
        tramp_params[0] = pointer;
        for (unsigned i = 0; i < arg_count; ++i) tramp_params[1u + i] = parameters[i];
        entry->tramp_type = LLVMFunctionType(ret_ll, tramp_params, 1u + arg_count, 0);
        entry->tramp_fn = LLVMAddFunction(c->module, entry->trampoline, entry->tramp_type);
    }
    LLVMValueRef *tramp_args = arena_alloc(c->arena, (1u + arg_count) * sizeof(*tramp_args));
    tramp_args[0] = target;
    for (unsigned i = 0; i < arg_count; ++i) tramp_args[1u + i] = values[i];
    LLVMValueRef call = LLVMBuildCall2(c->builder, entry->tramp_type, entry->tramp_fn,
                                       tramp_args, 1u + arg_count, "");
    return returns_value ? call : LLVMConstNull(LLVMInt32TypeInContext(c->context));
}

static int aggregate(StillCompiler *c, Type *type) {
    type = wky_resolve_type(c,type);
    return type && (type->kind == TYPE_STRUCT || type->kind == TYPE_ARRAY);
}

int wky_validate_c_abi(StillCompiler *c, ASTNode *node) {
    int imported = node->type == NODE_EXTERN_FN;
    Type *result = native_return(node);
    ASTNode *args = native_args(node);
    int by_value = aggregate(c,result);
    by_value |= wky_resolve_type(c,result)->kind == TYPE_CALLBACK;
    for (ASTNode *arg = args; arg; arg = arg->next) {
        Type *type = wky_resolve_type(c,arg->data_type);
        by_value |= aggregate(c,type) || type->kind == TYPE_CALLBACK;
    }
    if (imported && !by_value && !node->data.extern_fn.is_c_abi) return 0;
    if (!imported) {
        for (int i = 0; i < c->overload_name_count; ++i) {
            if (!strcmp(c->overload_names[i],native_name(node))) {
                still_error(STILL_E_SCOPE,node,"@c_abi function must have a unique native symbol");
                exit(1);
            }
        }
    }
    if (imported && node->data.extern_fn.is_variadic) {
        still_error(STILL_E_TYPE,node,"variadic C calls with ABI adapters require a fixed-signature wrapper");
        exit(1);
    }
    if (!native_type(c,result,1)) {
        still_error(STILL_E_TYPE,node,"C ABI return type must be void, a C scalar, a C pointer, a callback or an @c_layout record");
        exit(1);
    }
    for (ASTNode *arg = args; arg; arg = arg->next) {
        if (!native_type(c,arg->data_type,0)) {
            still_error(STILL_E_TYPE,node,"C ABI parameters must be C scalars, C pointers, callbacks or @c_layout records");
            exit(1);
        }
    }
    return 1;
}

int wky_is_c_abi_import(LLVMValueRef function) {
    return LLVMGetStringAttributeAtIndex(function,LLVMAttributeFunctionIndex,"wky.c_import",
                                         sizeof("wky.c_import") - 1) != NULL;
}

ASTNode *wky_c_abi_import(StillCompiler *c, LLVMValueRef function) {
    if (!wky_is_c_abi_import(function)) return NULL;
    const char *symbol = LLVMGetValueName(function);
    for (ASTNode *node = c->program_root->next; node; node = node->next)
        if (node->type == NODE_EXTERN_FN && !strcmp(node->data.extern_fn.name,symbol)) return node;
    return NULL;
}

static CRecord *write_record(COutput *out, ASTNode *node);
static CRecord *reserve_record(COutput *out, ASTNode *node);
static void prepare_type(COutput *out, Type *type);
static CCallback *write_callback(COutput *out, Type *type);

static const char *record_keyword(ASTNode *node) {
    return node->data.struct_decl.is_c_union ? "union" : "struct";
}

static void write_type(COutput *out, Type *type) {
    type = wky_resolve_type(out->compiler,type);
    if (type->kind == TYPE_PTR) {
        write_type(out,type->inner);
        fputc('*',out->source);
    } else if (type->kind == TYPE_STRUCT) {
        CRecord *record = reserve_record(out,record_decl(out->compiler,type));
        const char *kw = record_keyword(record->decl);
        if (out->cpp_facade) fprintf(out->source,"::%s",record->decl->data.struct_decl.name);
        else if (out->public_header) fprintf(out->source,"%s %s",kw,record->decl->data.struct_decl.name);
        else fprintf(out->source,"%s wky_record_%u",kw,record->id);
    } else if (type->kind == TYPE_CALLBACK) {
        CCallback *callback = write_callback(out,type);
        fprintf(out->source,"still_callback_%016" PRIx64,callback->id);
    } else {
        fputs(out->public_header ? header_scalar(type->kind) : scalar(type->kind),out->source);
    }
}

static Type *array_base(StillCompiler *c, Type *type) {
    type = wky_resolve_type(c,type);
    while (type->kind == TYPE_ARRAY) type = wky_resolve_type(c,type->inner);
    return type;
}

static CRecord *reserve_record(COutput *out, ASTNode *node) {
    for (CRecord *record = out->records; record; record = record->next)
        if (record->decl == node) return record;
    StillCompiler *c = out->compiler;
    CRecord *record = arena_alloc(c->arena,sizeof(*record));
    *record = (CRecord){.decl=node,.id=out->record_count++,.next=out->records};
    out->records = record;
    const char *kw = record_keyword(node);
    if (out->public_header) fprintf(out->source,"%s %s;\n",kw,node->data.struct_decl.name);
    else fprintf(out->source,"%s wky_record_%u;\n",kw,record->id);
    return record;
}

static void prepare_referenced_type(COutput *out, Type *type) {
    StillCompiler *c = out->compiler;
    type = wky_resolve_type(c,type);
    while (type->kind == TYPE_PTR) type = wky_resolve_type(c,type->inner);
    ASTNode *record = record_decl(c,type);
    if (record) reserve_record(out,record);
    if (type->kind == TYPE_CALLBACK) write_callback(out,type);
}

static CRecord *write_record(COutput *out, ASTNode *node) {
    StillCompiler *c = out->compiler;
    CRecord *record = reserve_record(out,node);
    if (record->writing) return record;
    record->writing = 1;
    if (node->data.struct_decl.is_opaque) return record;
    for (ASTNode *field = node->data.struct_decl.fields; field; field = field->next) {
        Type *base = array_base(c,field->data_type);
        ASTNode *dependency = record_decl(c,base);
        if (dependency) write_record(out,dependency);
        if (base->kind == TYPE_CALLBACK || (base->kind == TYPE_PTR && out->public_header))
            prepare_referenced_type(out,base);
    }
    const char *kw = record_keyword(node);
    const char *packing = node->data.struct_decl.is_packed ? "__attribute__((packed)) " : "";
    char align_attr[48] = "";
    if (node->data.struct_decl.align_bytes > 0)
        snprintf(align_attr,sizeof(align_attr),"__attribute__((aligned(%d))) ",node->data.struct_decl.align_bytes);
    if (out->public_header) fprintf(out->source,"%s %s%s%s {\n",kw,packing,align_attr,node->data.struct_decl.name);
    else fprintf(out->source,"%s %s%swky_record_%u {\n",kw,packing,align_attr,record->id);
    unsigned index = 0;
    for (ASTNode *field = node->data.struct_decl.fields; field; field = field->next, ++index) {
        Type *base = array_base(c,field->data_type);
        // The adapter passes the pointer field through without dereferencing it.
        if (base->kind == TYPE_PTR && !out->public_header) fputs("void *",out->source);
        else write_type(out,base);
        if (out->public_header) fprintf(out->source," %s",field->data.var_decl.name);
        else fprintf(out->source," f%u",index);
        Type *type = wky_resolve_type(c,field->data_type);
        for (; type->kind == TYPE_ARRAY; type = wky_resolve_type(c,type->inner))
            fprintf(out->source,"[%ld]",type->array_len);
        fputs(";\n",out->source);
    }
    fputs("};\n",out->source);
    if (out->public_header) return record;
    LLVMTypeRef layout = LLVMGetTypeByName(c->module,node->data.struct_decl.name);
    StructDef *sd = find_struct_def_pub(c,layout);
    unsigned expected_align = sd ? wky_struct_alignment(c,sd) : LLVMABIAlignmentOfType(c->target_data,layout);
    fprintf(out->source,"_Static_assert(sizeof(%s wky_record_%u)==%" PRIu64
        " && _Alignof(%s wky_record_%u)==%u,\"record layout mismatch\");\n",
        kw,record->id,(uint64_t)LLVMABISizeOfType(c->target_data,layout),
        kw,record->id,expected_align);
    for (unsigned i = 0; i < index; ++i) {
        unsigned elem_index = sd ? sd->fields[i].llvm_index : i;
        fprintf(out->source,"_Static_assert(__builtin_offsetof(%s wky_record_%u,f%u)==%" PRIu64
            ",\"record offset mismatch\");\n",kw,record->id,i,
            node->data.struct_decl.is_c_union ? UINT64_C(0) : (uint64_t)LLVMOffsetOfElement(c->target_data,layout,elem_index));
    }
    return record;
}

static void prepare_type(COutput *out, Type *type) {
    type = wky_resolve_type(out->compiler,type);
    while (type->kind == TYPE_PTR) type = wky_resolve_type(out->compiler,type->inner);
    ASTNode *record = record_decl(out->compiler,type);
    if (record) write_record(out,record);
    if (type->kind == TYPE_CALLBACK) write_callback(out,type);
}

static CCallback *write_callback(COutput *out, Type *type) {
    uint64_t id = callback_id(out->compiler,type);
    for (CCallback *entry = out->callbacks; entry; entry = entry->next)
        if (entry->id == id && wky_types_same(entry->type,type)) return entry;
    CCallback *entry = arena_alloc(out->compiler->arena,sizeof(*entry));
    *entry = (CCallback){type,id,out->callbacks};
    out->callbacks = entry;
    prepare_referenced_type(out,type->inner);
    for (int i = 0; i < type->argument_count; ++i) prepare_referenced_type(out,type->arguments[i]);
    fputs("typedef ",out->source);
    write_type(out,type->inner);
    fprintf(out->source," (*still_callback_%016" PRIx64 ")(",entry->id);
    for (int i = 0; i < type->argument_count; ++i) {
        if (i) fputs(", ",out->source);
        write_type(out,type->arguments[i]);
    }
    fputs(type->argument_count ? ");\n" : "void);\n",out->source);
    return entry;
}

static int c_identifier(const char *text) {
    static const char *reserved[] = {
        "alignas","alignof","asm","auto","bool","break","case","catch","char","class","const","constexpr",
        "continue","default","delete","do","double","else","enum","explicit","extern","false","float","for",
        "friend","goto","if","inline","int","long","namespace","new","noexcept","nullptr","operator",
        "private","protected","public","register","requires","restrict","return","short","signed","sizeof",
        "static","struct","switch","template","this","throw","true","try","typedef","typename","union",
        "unsigned","using","virtual","void","volatile","while","_Alignas","_Alignof","_Atomic","_Bool","_Complex",
        "and","and_eq","bitand","bitor","compl","concept","consteval","constinit","co_await","co_return",
        "co_yield","decltype","dynamic_cast","const_cast","reinterpret_cast","static_cast","export","typeid",
        "char8_t","char16_t","char32_t","wchar_t","mutable","not","not_eq","or","or_eq","static_assert",
        "thread_local","xor","xor_eq",
        NULL
    };
    if (strspn(text,"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_") == 0 ||
        text[strspn(text,"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_0123456789")]) return 0;
    for (unsigned i = 0; reserved[i]; ++i) if (!strcmp(text,reserved[i])) return 0;
    return 1;
}

static void emit_header_file(StillCompiler *c, const char *path, int cpp_facade) {
    FILE *source = tmpfile();
    if (!source) {
        still_diag_error_at(STILL_E_SEMANTIC,c->source_filename,NULL,0,"could not prepare header");
        exit(1);
    }
    COutput out = {.source=source,.compiler=c,.public_header=1};
    fputs("#pragma once\n#include <stdbool.h>\n#include <stdint.h>\n\n#ifdef __cplusplus\nextern \"C\" {\n#endif\n\n",source);
    for (ASTNode *node = c->program_root->next; node; node = node->next) {
        if (node->type != NODE_FUNC_DECL || !node->data.func.is_c_abi) continue;
        if (!c_identifier(native_name(node))) {
            still_error(STILL_E_TYPE,node,"export name '%s' is unavailable in a C/C++ header",native_name(node));
            exit(1);
        }
        prepare_type(&out,native_return(node));
        for (ASTNode *arg = native_args(node); arg; arg = arg->next) prepare_type(&out,arg->data_type);
        write_type(&out,native_return(node));
        fprintf(source," %s(",native_name(node));
        unsigned i = 0;
        for (ASTNode *arg = native_args(node); arg; arg = arg->next, ++i) {
            if (i) fputs(", ",source);
            write_type(&out,arg->data_type);
        }
        fputs(i ? ");\n" : "void);\n",source);
    }
    // Pointer dependencies only need forward declarations at their first use.
    // Finish them here so a pointer edge cannot reorder by-value fields.
    for (;;) {
        CRecord *record = out.records;
        while (record && record->writing) record = record->next;
        if (!record) break;
        write_record(&out,record->decl);
    }
    fputs("\n#ifdef __cplusplus\n}\n#endif\n",source);
    if (cpp_facade) {
        out.cpp_facade = 1;
        fputs("\n#ifdef __cplusplus\nnamespace wky {\n",source);
        for (CRecord *record = out.records; record; record = record->next) {
            const char *rname = record->decl->data.struct_decl.name;
            fprintf(source,"using %s = ::%s;\n",rname,rname);
        }
        for (ASTNode *node = c->program_root->next; node; node = node->next) {
            if (node->type != NODE_FUNC_DECL || !node->data.func.is_c_abi) continue;
            Type *ret = native_return(node);
            int returns_value = wky_resolve_type(c,ret)->kind != TYPE_VOID;
            fputs("inline ",source);
            write_type(&out,ret);
            fprintf(source," %s(",native_name(node));
            unsigned i = 0;
            for (ASTNode *arg = native_args(node); arg; arg = arg->next, ++i) {
                if (i) fputs(", ",source);
                write_type(&out,arg->data_type);
                fprintf(source," a%u",i);
            }
            fprintf(source,") noexcept { %s::%s(",returns_value ? "return " : "",native_name(node));
            for (unsigned j = 0; j < i; ++j) {
                if (j) fputs(", ",source);
                fprintf(source,"a%u",j);
            }
            fputs("); }\n",source);
        }
        fputs("}\n#endif\n",source);
    }
    for (CRecord *record = out.records; record; record = record->next) {
        ASTNode *node = record->decl;
        if (!c_identifier(node->data.struct_decl.name)) {
            still_error(STILL_E_TYPE,node,"record name '%s' is unavailable in a C/C++ header",
                        node->data.struct_decl.name);
            exit(1);
        }
        for (ASTNode *field = node->data.struct_decl.fields; field; field = field->next) {
            if (!c_identifier(field->data.var_decl.name)) {
                still_error(STILL_E_TYPE,field,"field name '%s' is unavailable in a C/C++ header",
                            field->data.var_decl.name);
                exit(1);
            }
        }
    }
    size_t path_size = strlen(path) + sizeof(".XXXXXX");
    char *temporary = arena_alloc(c->arena,path_size);
    snprintf(temporary,path_size,"%s.XXXXXX",path);
    int fd = mkstemp(temporary);
    FILE *target = fd < 0 ? NULL : fdopen(fd,"w");
    int failed = !target || fseek(source,0,SEEK_SET);
    if (!failed) {
        char buffer[4096];
        size_t bytes;
        while ((bytes=fread(buffer,1,sizeof(buffer),source)) != 0)
            if (fwrite(buffer,1,bytes,target) != bytes) { failed=1; break; }
        failed |= ferror(source) != 0;
    }
    fclose(source);
    if (target) failed |= fclose(target) != 0;
    else if (fd >= 0) close(fd);
    if (failed || rename(temporary,path)) {
        if (fd >= 0) unlink(temporary);
        still_diag_error_at(STILL_E_SEMANTIC,c->source_filename,NULL,0,
                           "could not write header '%s'",path);
        exit(1);
    }
}

void wky_emit_c_header(StillCompiler *c) {
    if (c->c_header_path) emit_header_file(c, c->c_header_path, 0);
}

void wky_emit_cpp_header(StillCompiler *c) {
    if (c->cpp_header_path) emit_header_file(c, c->cpp_header_path, 1);
}

static void native_prototype(COutput *out, CAdapter *adapter) {
    write_type(out,native_return(adapter->decl));
    fprintf(out->source," wky_native_%u(",adapter->id);
    unsigned i = 0;
    for (ASTNode *arg = native_args(adapter->decl); arg; arg = arg->next, ++i) {
        if (i) fputs(", ",out->source);
        write_type(out,arg->data_type);
        fprintf(out->source," a%u",i);
    }
    fputs(i ? ")" : "void)",out->source);
}

static void transport_prototype(COutput *out, CAdapter *adapter, int returns_value) {
    fprintf(out->source,"__attribute__((visibility(\"hidden\"))) void %s(",adapter->transport);
    if (returns_value) fputs("void *result",out->source);
    unsigned i = 0;
    for (ASTNode *arg = native_args(adapter->decl); arg; arg = arg->next, ++i)
        fprintf(out->source,"%sconst void *p%u",i || returns_value ? ", " : "",i);
    fputs(i || returns_value ? ")" : "void)",out->source);
}

static void write_adapter(COutput *out, CAdapter *adapter) {
    FILE *file = out->source;
    Type *result = native_return(adapter->decl);
    int returns_value = wky_resolve_type(out->compiler,result)->kind != TYPE_VOID;
    int imported = adapter->decl->type == NODE_EXTERN_FN;
    prepare_type(out,result);
    for (ASTNode *arg = native_args(adapter->decl); arg; arg = arg->next) prepare_type(out,arg->data_type);
    native_prototype(out,adapter);
    fprintf(file," __asm__(WKY_STRING(__USER_LABEL_PREFIX__) \"%s\");\n",native_name(adapter->decl));
    transport_prototype(out,adapter,returns_value);
    if (imported) {
        fputs(" {\n",file);
        if (returns_value) {
            fputs("*(",file);
            write_type(out,result);
            fputs(" *)result = ",file);
        }
        fprintf(file,"wky_native_%u(",adapter->id);
        unsigned i = 0;
        for (ASTNode *arg = native_args(adapter->decl); arg; arg = arg->next, ++i) {
            if (i) fputs(", ",file);
            fputs("*(",file);
            write_type(out,arg->data_type);
            fprintf(file," const *)p%u",i);
        }
        fputs(");\n}\n",file);
    } else {
        fputs(";\n",file);
        native_prototype(out,adapter);
        fputs(" {\n",file);
        if (returns_value) {
            write_type(out,result);
            fputs(" result;\n",file);
        }
        fprintf(file,"%s(",adapter->transport);
        if (returns_value) fputs("&result",file);
        unsigned i = 0;
        for (ASTNode *arg = native_args(adapter->decl); arg; arg = arg->next, ++i)
            fprintf(file,"%s&a%u",i || returns_value ? ", " : "",i);
        fputs(");\n",file);
        if (returns_value) fputs("return result;\n",file);
        fputs("}\n",file);
    }
}

/* Safety verification sees the original typed call. Only this compiler-owned
 * boundary materializes temporary addresses, and only the paired adapter sees them. */
static LLVMValueRef read_slot(LLVMBuilderRef builder, LLVMTypeRef type, LLVMValueRef slot) {
    if (LLVMGetTypeKind(type) == LLVMIntegerTypeKind && LLVMGetIntTypeWidth(type) == 1) {
        LLVMValueRef byte = LLVMBuildLoad2(builder,LLVMInt8TypeInContext(LLVMGetTypeContext(type)),slot,"native_bool");
        return LLVMBuildTrunc(builder,byte,type,"bool");
    }
    return LLVMBuildLoad2(builder,type,slot,"native_value");
}

static LLVMTypeRef slot_type(LLVMTypeRef type) {
    if (LLVMGetTypeKind(type) == LLVMIntegerTypeKind && LLVMGetIntTypeWidth(type) == 1)
        return LLVMInt8TypeInContext(LLVMGetTypeContext(type));
    return type;
}

static void write_slot(LLVMBuilderRef builder, LLVMValueRef value, LLVMValueRef slot) {
    LLVMTypeRef native = slot_type(LLVMTypeOf(value));
    if (native != LLVMTypeOf(value)) value = LLVMBuildZExt(builder,value,native,"native_bool");
    LLVMBuildStore(builder,value,slot);
}

static void align_abi_alloca(StillCompiler *c, LLVMValueRef slot, LLVMTypeRef type) {
    unsigned align = 16;
    LLVMTypeRef base = type;
    while (LLVMGetTypeKind(base) == LLVMArrayTypeKind) base = LLVMGetElementType(base);
    if (LLVMGetTypeKind(base) == LLVMStructTypeKind) {
        StructDef *sd = find_struct_def_pub(c, base);
        if (sd && sd->declaration->data.struct_decl.align_bytes > 16)
            align = (unsigned)sd->declaration->data.struct_decl.align_bytes;
    }
    LLVMSetAlignment(slot, align);
}

static void lower_adapter(StillCompiler *c, CAdapter *adapter) {
    LLVMValueRef whisky = adapter->whisky;
    LLVMTypeRef type = LLVMGlobalGetValueType(whisky);
    LLVMTypeRef result = LLVMGetReturnType(type);
    unsigned returns_value = LLVMGetTypeKind(result) != LLVMVoidTypeKind;
    unsigned count = LLVMCountParamTypes(type);
    unsigned slots = count + returns_value;
    LLVMTypeRef *params = arena_alloc(c->arena,(slots ? slots : 1) * sizeof(*params));
    LLVMValueRef *args = arena_alloc(c->arena,(slots ? slots : 1) * sizeof(*args));
    LLVMTypeRef pointer = LLVMPointerTypeInContext(c->context,0);
    for (unsigned i = 0; i < slots; ++i) params[i] = pointer;
    LLVMTypeRef transport_type = LLVMFunctionType(LLVMVoidTypeInContext(c->context),params,slots,0);
    LLVMValueRef transport = LLVMAddFunction(c->module,adapter->transport,transport_type);
    LLVMBuilderRef builder = LLVMCreateBuilderInContext(c->context);
    LLVMSetLinkage(whisky,LLVMInternalLinkage);
    LLVMSetValueName2(whisky,"__wky_c_body",sizeof("__wky_c_body") - 1);
    if (adapter->decl->type == NODE_EXTERN_FN) {
        LLVMPositionBuilderAtEnd(builder,wky_append_block(whisky,"entry"));
        if (returns_value) {
            args[0] = LLVMBuildAlloca(builder,slot_type(result),"result");
            align_abi_alloca(c,args[0],result);
        }
        for (unsigned i = 0; i < count; ++i) {
            LLVMValueRef value = LLVMGetParam(whisky,i);
            args[i+returns_value] = LLVMBuildAlloca(builder,slot_type(LLVMTypeOf(value)),"argument");
            align_abi_alloca(c,args[i+returns_value],LLVMTypeOf(value));
            write_slot(builder,value,args[i+returns_value]);
        }
        LLVMBuildCall2(builder,transport_type,transport,args,slots,"");
        if (returns_value) LLVMBuildRet(builder,read_slot(builder,result,args[0]));
        else LLVMBuildRetVoid(builder);
    } else {
        LLVMPositionBuilderAtEnd(builder,wky_append_block(transport,"entry"));
        for (unsigned i = 0; i < count; ++i) {
            LLVMValueRef slot = LLVMGetParam(transport,i+returns_value);
            args[i] = read_slot(builder,LLVMTypeOf(LLVMGetParam(whisky,i)),slot);
        }
        LLVMValueRef value = LLVMBuildCall2(builder,type,whisky,args,count,"");
        if (returns_value) write_slot(builder,value,LLVMGetParam(transport,0));
        LLVMBuildRetVoid(builder);
    }
    LLVMDisposeBuilder(builder);
}

static void abi_error(StillCompiler *c, const char *message) {
    still_diag_error_at(STILL_E_TYPE,c->source_filename,NULL,0,"C ABI bridge: %s",message);
    exit(1);
}

static LLVMModuleRef compile_adapters(COutput *out) {
    StillCompiler *c = out->compiler;
    if (fflush(out->source) || fseek(out->source,0,SEEK_SET)) abi_error(c,"could not prepare Clang input");
    const char *tmp = getenv("TMPDIR");
    if (!tmp || !*tmp) tmp = "/tmp";
    size_t size = strlen(tmp) + sizeof("/still-abi-XXXXXX");
    char *file = arena_alloc(c->arena,size);
    snprintf(file,size,"%s/still-abi-XXXXXX",tmp);
    int descriptor = mkstemp(file);
    if (descriptor < 0) abi_error(c,"could not create temporary bitcode");
    close(descriptor);

    char *args[] = {"clang-21","-x","c","-std=c11","-target",(char *)LLVMGetTarget(c->module),
        "-O2","-fPIC","-fno-stack-protector","-emit-llvm","-c","-","-o",file,NULL};
    posix_spawn_file_actions_t actions;
    int state = posix_spawn_file_actions_init(&actions);
    int result = state ? state : posix_spawn_file_actions_adddup2(&actions,fileno(out->source),STDIN_FILENO);
    pid_t pid;
    if (!result) {
        result = posix_spawnp(&pid,args[0],&actions,NULL,args,environ);
        if (result == ENOENT) {
            args[0] = "clang";
            result = posix_spawnp(&pid,args[0],&actions,NULL,args,environ);
        }
    }
    if (!state) posix_spawn_file_actions_destroy(&actions);
    int status = 0;
    if (!result) {
        pid_t waited;
        do { waited = waitpid(pid,&status,0); } while (waited < 0 && errno == EINTR);
        if (waited < 0 || !WIFEXITED(status) || WEXITSTATUS(status)) result = EIO;
    }
    LLVMMemoryBufferRef bytes = NULL;
    if (!result && LLVMCreateMemoryBufferWithContentsOfFile(file,&bytes,NULL)) result = EIO;
    unlink(file);
    if (result) abi_error(c,result == ENOENT ? "Clang 21 is required on PATH" : "Clang could not compile the native signature");
    LLVMModuleRef module = NULL;
    if (LLVMParseBitcodeInContext2(c->context,bytes,&module)) abi_error(c,"Clang must emit LLVM 21 compatible bitcode");
    LLVMDisposeMemoryBuffer(bytes);
    return module;
}

static void write_adapted_callback(COutput *out, AdaptedCallback *entry) {
    FILE *file = out->source;
    Type *type = entry->type;
    CCallback *cb = write_callback(out, type);
    int returns_value = wky_resolve_type(out->compiler, type->inner)->kind != TYPE_VOID;
    fprintf(file, "__attribute__((visibility(\"hidden\"))) void %s(void *fn", entry->helper);
    if (returns_value) fputs(", void *result", file);
    for (int i = 0; i < type->argument_count; ++i)
        fprintf(file, ", const void *p%d", i);
    fputs(") {\n    ", file);
    if (returns_value) {
        fputs("*(", file);
        write_type(out, type->inner);
        fputs(" *)result = ", file);
    }
    fprintf(file, "((still_callback_%016" PRIx64 ")fn)(", cb->id);
    for (int i = 0; i < type->argument_count; ++i) {
        if (i) fputs(", ", file);
        fputs("*(", file);
        write_type(out, type->arguments[i]);
        fprintf(file, " const *)p%d", i);
    }
    fputs(");\n}\n", file);
}

void wky_emit_c_abi(StillCompiler *c) {
    CAdapter *adapters = NULL, **tail = &adapters;
    unsigned count = 0;
    for (ASTNode *node = c->program_root->next; node; node = node->next) {
        int imported = node->type == NODE_EXTERN_FN;
        if (!imported && (node->type != NODE_FUNC_DECL || !node->data.func.is_c_abi)) continue;
        LLVMValueRef whisky = LLVMGetNamedFunction(c->module,native_name(node));
        if (imported && (!whisky || wky_c_abi_import(c,whisky) != node || !LLVMGetFirstUse(whisky))) continue;
        if (!imported) {
            FunctionSignature *signature = whisky ? wky_source_signature(c,whisky) : NULL;
            if (!signature || signature->declaration != node) {
                still_error(STILL_E_SCOPE,node,"@c_abi function must have a unique native symbol");
                exit(1);
            }
        }
        char name[48];
        snprintf(name,sizeof(name),"__wky_c_transport_%u",count);
        CAdapter *adapter = arena_alloc(c->arena,sizeof(*adapter));
        *adapter = (CAdapter){node,whisky,arena_strdup(c->arena,name),count++,NULL};
        *tail = adapter;
        tail = &adapter->next;
    }
    if (!adapters && !c->adapted_callbacks) return;
    COutput out = {.compiler=c,.source=tmpfile()};
    if (!out.source) abi_error(c,"could not create temporary source");
    fputs("#define WKY_STRING_INNER(x) #x\n#define WKY_STRING(x) WKY_STRING_INNER(x)\n",out.source);
    for (CAdapter *adapter = adapters; adapter; adapter = adapter->next) {
        write_adapter(&out,adapter);
        lower_adapter(c,adapter);
    }
    for (AdaptedCallback *entry = c->adapted_callbacks; entry; entry = entry->next)
        write_adapted_callback(&out, entry);
    LLVMModuleRef module = compile_adapters(&out);
    fclose(out.source);
    wky_match_linked_module_target(c,module);
    if (LLVMLinkModules2(c->module,module)) abi_error(c,"could not link native adapters");
    for (LLVMValueRef pending = LLVMGetFirstFunction(c->module); pending;) {
        LLVMValueRef next = LLVMGetNextFunction(pending);
        LLVMAttributeRef attribute = LLVMGetStringAttributeAtIndex(pending,LLVMAttributeFunctionIndex,
                                                                  "wky.callback",12);
        if (attribute) {
            unsigned length;
            const char *name = LLVMGetStringAttributeValue(attribute,&length);
            int adapted = LLVMGetStringAttributeAtIndex(pending,LLVMAttributeFunctionIndex,
                                                        "wky.callback.adapted",
                                                        sizeof("wky.callback.adapted")-1) != NULL;
            char *native = arena_alloc(c->arena,(size_t)length+3);
            memcpy(native+2,name,length);
            native[length+2] = '\0';
            native[0] = '\1';
#ifdef __APPLE__
            native[1] = '_';
            LLVMValueRef entry = LLVMGetNamedFunction(c->module,native);
#else
            native[1] = '\1';
            LLVMValueRef entry = LLVMGetNamedFunction(c->module,native+2);
            if (!entry) entry = LLVMGetNamedFunction(c->module,native+1);
#endif
            if (!entry || !LLVMCountBasicBlocks(entry) ||
                (!adapted && LLVMGlobalGetValueType(entry) != LLVMGlobalGetValueType(pending)))
                abi_error(c,"callback does not match the generated native entry");
            LLVMReplaceAllUsesWith(pending,entry);
            LLVMDeleteFunction(pending);
        }
        pending = next;
    }
    for (CAdapter *adapter = adapters; adapter; adapter = adapter->next) {
        LLVMValueRef transport = LLVMGetNamedFunction(c->module,adapter->transport);
        if (transport && LLVMCountBasicBlocks(transport)) {
            LLVMSetVisibility(transport,LLVMDefaultVisibility);
            LLVMSetLinkage(transport,LLVMInternalLinkage);
        }
    }
    for (AdaptedCallback *entry = c->adapted_callbacks; entry; entry = entry->next) {
        LLVMValueRef helper = LLVMGetNamedFunction(c->module, entry->helper);
        if (helper && LLVMCountBasicBlocks(helper)) {
            LLVMSetVisibility(helper, LLVMDefaultVisibility);
            LLVMSetLinkage(helper, LLVMInternalLinkage);
        }
        if (entry->tramp_fn && helper && LLVMCountBasicBlocks(helper)) {
            LLVMTypeRef ret_ll = LLVMGetReturnType(entry->tramp_type);
            unsigned returns_value = LLVMGetTypeKind(ret_ll) != LLVMVoidTypeKind;
            unsigned arg_count = (unsigned)entry->type->argument_count;
            unsigned slots = 1u + returns_value + arg_count;
            LLVMTypeRef pointer = LLVMPointerTypeInContext(c->context, 0);
            LLVMTypeRef *slot_params = arena_alloc(c->arena, slots * sizeof(*slot_params));
            LLVMValueRef *slot_args = arena_alloc(c->arena, slots * sizeof(*slot_args));
            for (unsigned i = 0; i < slots; ++i) slot_params[i] = pointer;
            LLVMTypeRef helper_type = LLVMFunctionType(LLVMVoidTypeInContext(c->context), slot_params, slots, 0);
            LLVMBuilderRef builder = LLVMCreateBuilderInContext(c->context);
            LLVMPositionBuilderAtEnd(builder, wky_append_block(entry->tramp_fn, "entry"));
            slot_args[0] = LLVMGetParam(entry->tramp_fn, 0);
            LLVMValueRef result_slot = NULL;
            if (returns_value) {
                result_slot = LLVMBuildAlloca(builder, slot_type(ret_ll), "cb_result");
                align_abi_alloca(c, result_slot, ret_ll);
                slot_args[1] = result_slot;
            }
            for (unsigned i = 0; i < arg_count; ++i) {
                LLVMValueRef val = LLVMGetParam(entry->tramp_fn, 1u + i);
                LLVMTypeRef vty = LLVMTypeOf(val);
                LLVMValueRef arg_slot = LLVMBuildAlloca(builder, slot_type(vty), "cb_arg");
                align_abi_alloca(c, arg_slot, vty);
                write_slot(builder, val, arg_slot);
                slot_args[1u + returns_value + i] = arg_slot;
            }
            LLVMBuildCall2(builder, helper_type, helper, slot_args, slots, "");
            if (returns_value) LLVMBuildRet(builder, read_slot(builder, ret_ll, result_slot));
            else LLVMBuildRetVoid(builder);
            LLVMDisposeBuilder(builder);
            LLVMSetLinkage(entry->tramp_fn, LLVMInternalLinkage);
        }
    }
}
