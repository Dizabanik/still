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
} CRecord;

typedef struct CAdapter {
    ASTNode *decl;
    LLVMValueRef whisky;
    const char *transport;
    unsigned id;
    struct CAdapter *next;
} CAdapter;

typedef struct {
    StillCompiler *compiler;
    FILE *source;
    CRecord *records;
    unsigned record_count;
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

static int native_type(StillCompiler *c, Type *type, int allow_void) {
    type = wky_resolve_type(c,type);
    if (!type || type->borrowed) return 0;
    if (type->kind == TYPE_PTR) return native_type(c,type->inner,1);
    if (type->kind == TYPE_STRUCT) return record_decl(c,type) != NULL;
    return scalar(type->kind) && (allow_void || type->kind != TYPE_VOID);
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
    for (ASTNode *arg = args; arg; arg = arg->next) by_value |= aggregate(c,arg->data_type);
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
        still_error(STILL_E_TYPE,node,"C ABI return type must be void, a C scalar, a C pointer or an @c_layout record");
        exit(1);
    }
    for (ASTNode *arg = args; arg; arg = arg->next) {
        if (!native_type(c,arg->data_type,0)) {
            still_error(STILL_E_TYPE,node,"C ABI parameters must be C scalars, C pointers or @c_layout records");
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

static void write_type(COutput *out, Type *type) {
    type = wky_resolve_type(out->compiler,type);
    if (type->kind == TYPE_PTR) {
        write_type(out,type->inner);
        fputc('*',out->source);
    } else if (type->kind == TYPE_STRUCT) {
        CRecord *record = write_record(out,record_decl(out->compiler,type));
        fprintf(out->source,"struct wky_record_%u",record->id);
    } else {
        fputs(scalar(type->kind),out->source);
    }
}

static Type *array_base(StillCompiler *c, Type *type) {
    type = wky_resolve_type(c,type);
    while (type->kind == TYPE_ARRAY) type = wky_resolve_type(c,type->inner);
    return type;
}

static CRecord *write_record(COutput *out, ASTNode *node) {
    for (CRecord *record = out->records; record; record = record->next)
        if (record->decl == node) return record;
    StillCompiler *c = out->compiler;
    CRecord *record = arena_alloc(c->arena,sizeof(*record));
    *record = (CRecord){node,out->record_count++,out->records};
    out->records = record;
    for (ASTNode *field = node->data.struct_decl.fields; field; field = field->next) {
        ASTNode *dependency = record_decl(c,array_base(c,field->data_type));
        if (dependency) write_record(out,dependency);
    }
    fprintf(out->source,"struct %swky_record_%u {\n",
        node->data.struct_decl.is_packed ? "__attribute__((packed)) " : "",record->id);
    unsigned index = 0;
    for (ASTNode *field = node->data.struct_decl.fields; field; field = field->next, ++index) {
        write_type(out,array_base(c,field->data_type));
        fprintf(out->source," f%u",index);
        Type *type = wky_resolve_type(c,field->data_type);
        for (; type->kind == TYPE_ARRAY; type = wky_resolve_type(c,type->inner))
            fprintf(out->source,"[%ld]",type->array_len);
        fputs(";\n",out->source);
    }
    fputs("};\n",out->source);
    LLVMTypeRef layout = LLVMGetTypeByName(c->module,node->data.struct_decl.name);
    fprintf(out->source,"_Static_assert(sizeof(struct wky_record_%u)==%" PRIu64
        " && _Alignof(struct wky_record_%u)==%u,\"record layout mismatch\");\n",
        record->id,(uint64_t)LLVMABISizeOfType(c->target_data,layout),
        record->id,LLVMABIAlignmentOfType(c->target_data,layout));
    for (unsigned i = 0; i < index; ++i)
        fprintf(out->source,"_Static_assert(__builtin_offsetof(struct wky_record_%u,f%u)==%" PRIu64
            ",\"record offset mismatch\");\n",record->id,i,(uint64_t)LLVMOffsetOfElement(c->target_data,layout,i));
    return record;
}

static void prepare_type(COutput *out, Type *type) {
    type = wky_resolve_type(out->compiler,type);
    while (type->kind == TYPE_PTR) type = wky_resolve_type(out->compiler,type->inner);
    ASTNode *record = record_decl(out->compiler,type);
    if (record) write_record(out,record);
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
        if (returns_value) args[0] = LLVMBuildAlloca(builder,slot_type(result),"result");
        for (unsigned i = 0; i < count; ++i) {
            LLVMValueRef value = LLVMGetParam(whisky,i);
            args[i+returns_value] = LLVMBuildAlloca(builder,slot_type(LLVMTypeOf(value)),"argument");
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
    if (!adapters) return;
    COutput out = {.compiler=c,.source=tmpfile()};
    if (!out.source) abi_error(c,"could not create temporary source");
    fputs("#define WKY_STRING_INNER(x) #x\n#define WKY_STRING(x) WKY_STRING_INNER(x)\n",out.source);
    for (CAdapter *adapter = adapters; adapter; adapter = adapter->next) {
        write_adapter(&out,adapter);
        lower_adapter(c,adapter);
    }
    LLVMModuleRef module = compile_adapters(&out);
    fclose(out.source);
    wky_match_linked_module_target(c,module);
    if (LLVMLinkModules2(c->module,module)) abi_error(c,"could not link native adapters");
    for (CAdapter *adapter = adapters; adapter; adapter = adapter->next) {
        LLVMValueRef transport = LLVMGetNamedFunction(c->module,adapter->transport);
        if (transport && LLVMCountBasicBlocks(transport)) {
            LLVMSetVisibility(transport,LLVMDefaultVisibility);
            LLVMSetLinkage(transport,LLVMInternalLinkage);
        }
    }
}
