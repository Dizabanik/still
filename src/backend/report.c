#include "backend/internal.h"
#include <errno.h>
#include <limits.h>
#include <sys/stat.h>
#include <unistd.h>

/* Static IR facts, never estimates of executed operations. A source tag may
 * disappear during inlining/merging without eliminating the underlying check.
 * Preserve that distinction in the report and retain both function snapshots. */
typedef struct {
    unsigned instructions,branches,calls;
    const char *condition;
} SiteFacts;
typedef struct StillOptimizationSite {
    unsigned id;
    const char *function,*kind,*detail,*omission,*file;
    int line,column,length;
    SiteFacts before,after;
    struct StillOptimizationSite *next;
} StillOptimizationSite;
typedef struct CallFacts {
    const char *callee;
    unsigned count;
    struct CallFacts *next;
} CallFacts;
typedef struct FunctionFacts {
    const char *name,*role;
    unsigned blocks,instructions,conditional_branches;
    CallFacts *calls;
    struct FunctionFacts *next;
} FunctionFacts;
struct StillOptimizationSnapshot { FunctionFacts *functions; };

LLVMMetadataRef still_report_site(StillCompiler *c,ASTNode *node,const char *kind,
                                 const char *detail,const char *omission) {
    if (!c->optimization_report) return NULL;
    StillOptimizationSite *site=arena_alloc(c->arena,sizeof(*site));
    site->id=++c->optimization_site_count;
    site->function=arena_strdup(c->arena,c->current_func ? LLVMGetValueName(c->current_func) : "<global>");
    site->kind=kind; site->detail=detail; site->omission=omission;
    site->file=c->source_filename;
    int expanded=node && node->line>0 ? node->line : c->source_line;
    if (node && node->span_length>0) {
        site->column=node->column;
        site->length=node->span_length;
    }
    still_diag_location(expanded,&site->file,&site->line);
    site->file=arena_strdup(c->arena,site->file ? site->file : "<generated>");
    site->next=c->optimization_sites; c->optimization_sites=site;
    LLVMMetadataRef id=LLVMValueAsMetadata(
        LLVMConstInt(LLVMInt64TypeInContext(c->context),site->id,0));
    return LLVMMDNodeInContext2(c->context,&id,1);
}
void still_report_attach(StillCompiler *c,LLVMValueRef instruction,LLVMMetadataRef site) {
    if (!site || !instruction) return;
    unsigned kind=LLVMGetMDKindIDInContext(c->context,"wky.site", sizeof("wky.site") - 1);
    LLVMSetMetadata(instruction,kind,LLVMMetadataAsValue(c->context,site));
}
static StillOptimizationSite **site_index(StillCompiler *c) {
    StillOptimizationSite **index=arena_alloc(c->arena,
        (c->optimization_site_count+1)*sizeof(*index));
    for (StillOptimizationSite *s=c->optimization_sites; s; s=s->next) index[s->id]=s;
    return index;
}
static void observe(StillCompiler *c,LLVMValueRef instruction,
                    StillOptimizationSite **index,int after) {
    LLVMValueRef node=LLVMGetMetadata(instruction,
        LLVMGetMDKindIDInContext(c->context,"wky.site", sizeof("wky.site") - 1));
    if (!node || LLVMGetMDNodeNumOperands(node)!=1) return;
    LLVMValueRef operand=NULL;
    LLVMGetMDNodeOperands(node,&operand);
    if (!LLVMIsAConstantInt(operand)) return;
    uint64_t id=LLVMConstIntGetZExtValue(operand);
    if (!id || id>c->optimization_site_count) return;
    SiteFacts *facts=after ? &index[id]->after : &index[id]->before;
    ++facts->instructions;
    if (LLVMIsACallInst(instruction) || LLVMIsAInvokeInst(instruction)) ++facts->calls;
    if (LLVMIsABranchInst(instruction) && LLVMIsConditional(instruction)) {
        ++facts->branches;
        if (!facts->condition) {
            char *condition=LLVMPrintValueToString(LLVMGetCondition(instruction));
            facts->condition=arena_strdup(c->arena,condition);
            LLVMDisposeMessage(condition);
        }
    }
}
static void add_call(StillCompiler *c,FunctionFacts *facts,LLVMValueRef instruction) {
    LLVMValueRef callee=LLVMGetCalledValue(instruction);
    const char *name=LLVMIsAFunction(callee) ? LLVMGetValueName(callee) : "<indirect>";
    CallFacts **tail=&facts->calls;
    while (*tail) {
        if (!strcmp((*tail)->callee,name)) { ++(*tail)->count; return; }
        tail=&(*tail)->next;
    }
    CallFacts *call=arena_alloc(c->arena,sizeof(*call));
    call->callee=arena_strdup(c->arena,name); call->count=1; *tail=call;
}
static StillOptimizationSnapshot *snapshot(StillCompiler *c,int after) {
    StillOptimizationSnapshot *result=arena_alloc(c->arena,sizeof(*result));
    FunctionFacts **tail=&result->functions;
    StillOptimizationSite **index=site_index(c);
    for (LLVMValueRef fn=LLVMGetFirstFunction(c->module); fn; fn=LLVMGetNextFunction(fn)) {
        if (!LLVMCountBasicBlocks(fn)) continue;
        FunctionFacts *facts=arena_alloc(c->arena,sizeof(*facts));
        facts->name=arena_strdup(c->arena,LLVMGetValueName(fn));
        facts->role=LLVMGetStringAttributeAtIndex(fn,LLVMAttributeFunctionIndex,"wky.source", sizeof("wky.source") - 1) ?
            "source" : LLVMGetStringAttributeAtIndex(fn,LLVMAttributeFunctionIndex,"target-cpu",10) ?
            "embedded_runtime" : "generated";
        *tail=facts; tail=&facts->next;
        for (LLVMBasicBlockRef bb=LLVMGetFirstBasicBlock(fn); bb; bb=LLVMGetNextBasicBlock(bb)) {
            ++facts->blocks;
            for (LLVMValueRef in=LLVMGetFirstInstruction(bb); in; in=LLVMGetNextInstruction(in)) {
                ++facts->instructions;
                if (LLVMIsABranchInst(in) && LLVMIsConditional(in)) ++facts->conditional_branches;
                if (LLVMIsACallInst(in) || LLVMIsAInvokeInst(in)) add_call(c,facts,in);
                observe(c,in,index,after);
            }
        }
    }
    return result;
}
StillOptimizationSnapshot *still_report_snapshot(StillCompiler *c) {
    return c->optimization_report ? snapshot(c,0) : NULL;
}
static void write_function(FILE *out,FunctionFacts *facts) {
    if (!facts) { fputs("null",out); return; }
    fprintf(out,"{\"blocks\":%u,\"instructions\":%u,\"conditional_branches\":%u,\"calls\":[",
        facts->blocks,facts->instructions,facts->conditional_branches);
    for (CallFacts *call=facts->calls; call; call=call->next) {
        if (call!=facts->calls) fputc(',',out);
        fputs("{\"callee\":",out); still_diag_json_string(out,call->callee);
        fprintf(out,",\"count\":%u}",call->count);
    }
    fputs("]}",out);
}
static void write_site_facts(FILE *out,SiteFacts *facts) {
    fprintf(out,"{\"tagged_instructions\":%u,\"conditional_branches\":%u,\"calls\":%u,\"condition_ir\":",
        facts->instructions,facts->branches,facts->calls);
    if (facts->condition) still_diag_json_string(out,facts->condition);
    else fputs("null",out);
    fputc('}',out);
}
static FunctionFacts *find_function(StillOptimizationSnapshot *snapshot,const char *name) {
    for (FunctionFacts *fn=snapshot->functions; fn; fn=fn->next)
        if (!strcmp(fn->name,name)) return fn;
    return NULL;
}
static void write_function_pair(FILE *out,FunctionFacts *before,FunctionFacts *after) {
    fputs("{\"name\":",out); still_diag_json_string(out,before ? before->name : after->name);
    fputs(",\"role\":",out); still_diag_json_string(out,before ? before->role : after->role);
    fputs(",\"before\":",out); write_function(out,before);
    fputs(",\"after\":",out); write_function(out,after); fputc('}',out);
}
static const char *path_key(StillCompiler *c,const char *path) {
    char canonical[PATH_MAX];
    if (realpath(path,canonical)) return arena_strdup(c->arena,canonical);
    char *copy=arena_strdup(c->arena,path), *slash=strrchr(copy,'/');
    const char *directory=".", *base=copy;
    if (slash) {
        base=slash+1; *slash='\0';
        directory=*copy ? copy : "/";
    }
    if (!realpath(directory,canonical)) return NULL;
    size_t length=strlen(canonical)+strlen(base)+2;
    char *key=arena_alloc(c->arena,length);
    snprintf(key,length,"%s/%s",canonical,base);
    return key;
}
static void check_collision(StillCompiler *c,const char *report_key,
                             const struct stat *report_stat,int exists,const char *path) {
    if (!path) return;
    const char *key=path_key(c,path);
    struct stat candidate;
    int collision=(key && report_key && !strcmp(key,report_key)) ||
        (exists && !stat(path,&candidate) && report_stat->st_dev==candidate.st_dev &&
         report_stat->st_ino==candidate.st_ino);
    if (collision) {
        still_diag_error_at(STILL_E_SEMANTIC,c->source_filename,NULL,0,
            "optimization report conflicts with input or build artifact '%s'",path); exit(1);
    }
}
void still_report_write(StillCompiler *c,StillOptimizationSnapshot *before,const char *pipeline) {
    if (!c->optimization_report) return;
    const char *key=path_key(c,c->optimization_report);
    struct stat report_stat;
    int exists=!stat(c->optimization_report,&report_stat);
    check_collision(c,key,&report_stat,exists,c->source_filename);
    for (ASTNode *node=c->program_root; node; node=node->next)
        check_collision(c,key,&report_stat,exists,node->module_name);
    const char *artifacts[]={c->bitcode_path ? c->bitcode_path : (c->isolate_artifacts ? NULL : "output.bc"),
                             c->ir_path ? c->ir_path : (c->isolate_artifacts ? NULL : "output.ll"),
                             c->object_path ? c->object_path : (c->isolate_artifacts ? NULL : "output.o"),
                             c->executable_path,c->c_header_path,c->cpp_header_path,
                             c->deps_path,c->interface_path};
    for (unsigned i=0; i<sizeof(artifacts)/sizeof(*artifacts); ++i)
        check_collision(c,key,&report_stat,exists,artifacts[i]);
    for (size_t i=0; i<c->native_bitcode_count; ++i)
        check_collision(c,key,&report_stat,exists,c->native_bitcode[i]);
    StillOptimizationSnapshot *after=snapshot(c,1);
    size_t temporary_size=strlen(c->optimization_report)+8;
    char *temporary=arena_alloc(c->arena,temporary_size);
    snprintf(temporary,temporary_size,"%s.XXXXXX",c->optimization_report);
    int fd=mkstemp(temporary);
    FILE *out=fd<0 ? NULL : fdopen(fd,"w");
    if (!out) {
        int error=errno;
        if (fd>=0) { close(fd); unlink(temporary); }
        still_diag_error_at(STILL_E_SEMANTIC,c->source_filename,NULL,0,
            "cannot write optimization report: %s",strerror(error)); exit(1);
    }
    fprintf(out,"{\n  \"schema_version\":1,\n  \"optimization_level\":%d,\n  \"target\":",c->opt_level);
    still_diag_json_string(out,LLVMGetTarget(c->module));
    fputs(",\n  \"pipeline\":",out); still_diag_json_string(out,pipeline);
    fprintf(out,",\n  \"memory_metrics_enabled\":%s,\n  \"runtime_counts\":null,\n  ",
        c->memory_metrics ? "true" : "false");
    fputs("\"measurement\":\"Static IR instruction sites, including embedded runtime bodies; not executed-operation counts.\",",out);
    fputs("\n  \"limitations\":\"Source tags cover managed operations and guards emitted through common helpers; legacy guards may lack tags. Tags can be lost during inlining, merging, cloning or removal. An unobserved tag or missing direct call is not proof that a check or allocation was eliminated. Function facts are exact for the emitted IR.\",\n  \"functions\":[\n    ",out);
    int first=1;
    for (FunctionFacts *fn=before->functions; fn; fn=fn->next) {
        if (!first) fputs(",\n    ",out); first=0;
        write_function_pair(out,fn,find_function(after,fn->name));
    }
    for (FunctionFacts *fn=after->functions; fn; fn=fn->next) {
        if (find_function(before,fn->name)) continue;
        if (!first) fputs(",\n    ",out); first=0;
        write_function_pair(out,NULL,fn);
    }
    fputs("\n  ],\n  \"sites\":[\n    ",out);
    StillOptimizationSite **index=site_index(c);
    for (unsigned id=1; id<=c->optimization_site_count; ++id) {
        if (id!=1) fputs(",\n    ",out);
        StillOptimizationSite *s=index[id];
        fprintf(out,"{\"id\":%u,\"function\":",id); still_diag_json_string(out,s->function);
        fputs(",\"kind\":",out); still_diag_json_string(out,s->kind);
        fputs(",\"detail\":",out); still_diag_json_string(out,s->detail);
        fputs(",\"location\":{\"file\":",out); still_diag_json_string(out,s->file);
        fprintf(out,",\"line\":%d,\"column\":",s->line);
        if (s->column) fprintf(out,"%d,\"length\":%d",s->column,s->length);
        else fputs("null,\"length\":null",out);
        fputs(",\"column_unit\":\"byte\"},\"before\":",out); write_site_facts(out,&s->before);
        fputs(",\"after\":",out); write_site_facts(out,&s->after);
        fprintf(out,",\"delta\":{\"tagged_instructions\":%d,\"conditional_branches\":%d,\"calls\":%d}",
            (int)s->after.instructions-(int)s->before.instructions,
            (int)s->after.branches-(int)s->before.branches,
            (int)s->after.calls-(int)s->before.calls);
        const char *status=s->omission ? "omitted_during_lowering" :
            s->after.instructions ? "observed_in_final_ir" : "unobserved_in_final_ir";
        const char *reason=s->omission ? s->omission : s->after.branches ?
            "A conditional check remains. condition_ir shows the predicate LLVM retained." : s->after.calls ?
            "At least one tagged operation remains as a call in final IR." :
            s->after.instructions ? "At least one tagged instruction remains without an associated branch or call." :
            "No tagged instruction remains. Inlining, merging, removal or metadata loss can cause this; no runtime elimination is inferred.";
        fputs(",\"status\":",out); still_diag_json_string(out,status);
        fputs(",\"reason\":",out); still_diag_json_string(out,reason); fputc('}',out);
    }
    fputs("\n  ]\n}\n",out);
    int failed=ferror(out);
    if (fclose(out)) failed=1;
    if (failed || rename(temporary,c->optimization_report)) {
        unlink(temporary);
        still_diag_error_at(STILL_E_SEMANTIC,c->source_filename,NULL,0,"writing optimization report failed"); exit(1);
    }
}

static const char *interface_type_name(StillCompiler *c, Type *t) {
    t = wky_resolve_type(c, t);
    if (!t) return "";
    switch (t->kind) {
    case TYPE_VOID: return "void";
    case TYPE_BOOL: return "bool";
    case TYPE_CHAR: return "char";
    case TYPE_I8: return "i8";
    case TYPE_U8: return "u8";
    case TYPE_I16: return "i16";
    case TYPE_U16: return "u16";
    case TYPE_I32: return "i32";
    case TYPE_U32: return "u32";
    case TYPE_I64: return "i64";
    case TYPE_U64: return "u64";
    case TYPE_F16: return "f16";
    case TYPE_BF16: return "bf16";
    case TYPE_F32: return "f32";
    case TYPE_F64: return "f64";
    case TYPE_ARENA: return "arena";
    case TYPE_STRUCT:
    case TYPE_ENUM:
        if (t->name) return t->name;
        break;
    default:
        break;
    }
    return wky_type_key(c, t);
}

void wky_emit_module_interface(StillCompiler *c, ASTNode *root) {
    if (!c->interface_path) return;
    size_t tmp_size = strlen(c->interface_path) + sizeof(".XXXXXX");
    char *tmp = arena_alloc(c->arena, tmp_size);
    snprintf(tmp, tmp_size, "%s.XXXXXX", c->interface_path);
    int fd = mkstemp(tmp);
    FILE *out = fd < 0 ? NULL : fdopen(fd, "w");
    if (!out) {
        if (fd >= 0) { close(fd); unlink(tmp); }
        still_diag_error_at(STILL_E_SEMANTIC, c->source_filename, NULL, 0,
                            "cannot write module interface '%s': %s", c->interface_path, strerror(errno));
        exit(1);
    }
    fputs("{\n  \"schema_version\":1,\n  \"still_version\":", out);
    still_diag_json_string(out, STILL_VERSION);
    fputs(",\n  \"target\":", out);
    still_diag_json_string(out, LLVMGetTarget(c->module));
    fputs(",\n  \"module\":", out);
    still_diag_json_string(out, c->source_filename ? c->source_filename : "");
    fputs(",\n  \"source_hash\":", out);
    still_diag_json_string(out, c->source_hash_hex ? c->source_hash_hex : "");
    fprintf(out, ",\n  \"runtime\":{\"mode\":\"%s\",\"uses_memory\":%s,\"uses_print\":%s},\n  \"dependencies\":[",
            c->runtime_external ? "external" : "embed",
            c->uses_memory ? "true" : "false",
            c->uses_print ? "true" : "false");
    for (size_t i = 0; i < c->import_dep_count; ++i) {
        if (i) fputc(',', out);
        still_diag_json_string(out, c->import_deps[i]);
    }
    fputs("],\n  \"public_functions\":[", out);
    int first = 1;
    for (ASTNode *node = root ? root->next : NULL; node; node = node->next) {
        if (node->type != NODE_FUNC_DECL || !node->is_pub || !node->data.func.name) continue;
        if (!first) fputc(',', out);
        first = 0;
        fputs("{\"name\":", out); still_diag_json_string(out, node->data.func.name);
        fprintf(out, ",\"c_abi\":%s,\"unsafe\":%s,\"ret\":",
                node->data.func.is_c_abi ? "true" : "false",
                node->data.func.is_unsafe ? "true" : "false");
        still_diag_json_string(out, node->data.func.ret_type ? interface_type_name(c, node->data.func.ret_type) : "i32");
        fputs(",\"params\":[", out);
        int pfirst = 1;
        for (ASTNode *p = node->data.func.args; p; p = p->next) {
            if (!pfirst) fputc(',', out);
            pfirst = 0;
            still_diag_json_string(out, p->data_type ? interface_type_name(c, p->data_type) : "");
        }
        fputs("]}", out);
    }
    fputs("],\n  \"public_structs\":[", out);
    first = 1;
    for (ASTNode *node = root ? root->next : NULL; node; node = node->next) {
        if (node->type != NODE_STRUCT_DECL || !node->is_pub || !node->data.struct_decl.name) continue;
        if (!first) fputc(',', out);
        first = 0;
        fputs("{\"name\":", out); still_diag_json_string(out, node->data.struct_decl.name);
        fprintf(out, ",\"c_layout\":%s,\"c_union\":%s,\"packed\":%s,\"opaque\":%s,\"align\":%d,\"fields\":[",
                node->data.struct_decl.is_c_layout ? "true" : "false",
                node->data.struct_decl.is_c_union ? "true" : "false",
                node->data.struct_decl.is_packed ? "true" : "false",
                node->data.struct_decl.is_opaque ? "true" : "false",
                node->data.struct_decl.align_bytes);
        int ffirst = 1;
        for (ASTNode *f = node->data.struct_decl.fields; f; f = f->next) {
            if (!ffirst) fputc(',', out);
            ffirst = 0;
            fputs("{\"name\":", out); still_diag_json_string(out, f->data.var_decl.name ? f->data.var_decl.name : "");
            fprintf(out, ",\"pub\":%s,\"type\":", f->is_pub ? "true" : "false");
            still_diag_json_string(out, f->data_type ? interface_type_name(c, f->data_type) : "");
            fputc('}', out);
        }
        fputs("]}", out);
    }
    fputs("],\n  \"public_enums\":[", out);
    first = 1;
    for (ASTNode *node = root ? root->next : NULL; node; node = node->next) {
        if (node->type != NODE_ENUM_DECL || !node->data.enum_decl.name) continue;
        // Include enums declared with `pub`, or check fields/variants.
        if (!node->is_pub) {
            // Simple enums may store `is_pub` on the decl; keep check explicit.
            continue;
        }
        if (!first) fputc(',', out);
        first = 0;
        fputs("{\"name\":", out); still_diag_json_string(out, node->data.enum_decl.name);
        fputs(",\"variants\":[", out);
        int vfirst = 1;
        if (node->data.enum_decl.variants) {
            for (EnumVariant *v = node->data.enum_decl.variants; v; v = v->next) {
                if (!vfirst) fputc(',', out);
                vfirst = 0;
                still_diag_json_string(out, v->name ? v->name : "");
            }
        } else {
            for (ASTNode *f = node->data.enum_decl.fields; f; f = f->next) {
                if (!vfirst) fputc(',', out);
                vfirst = 0;
                still_diag_json_string(out, f->data.var_decl.name ? f->data.var_decl.name : "");
            }
        }
        fputs("]}", out);
    }
    fputs("]\n}\n", out);
    int failed = ferror(out) != 0;
    if (fclose(out) != 0) failed = 1;
    if (failed || rename(tmp, c->interface_path) != 0) {
        unlink(tmp);
        still_diag_error_at(STILL_E_SEMANTIC, c->source_filename, NULL, 0,
                            "writing module interface '%s' failed", c->interface_path);
        exit(1);
    }
}
