#include "backend/internal.h"

/* Check before optimization. Recursive calls form SCCs; an active-path revisit
 * adds no new effect, but every other outgoing edge is still examined. */
static int noalloc_leaf(const char *name) {
    const char *safe[] = {"free", "memcmp", "memcpy", "memmove", "memset", "strlen",
        "wky_trap", "__wky_mem_address", "__wky_mem_resource_address", "__wky_mem_slice", "__wky_mem_pin",
        "__wky_mem_try_pin", "__wky_mem_unpin", "__wky_mem_pin_resource", "__wky_mem_unpin_resource",
        "__wky_mem_drop", "__wky_mem_remove",
        "__wky_mem_metric", "__wky_mem_budget", "__wky_mem_capacity", "__wky_mem_probe",
        "__wky_mem_store_owner", "__wky_mem_take", "__wky_mem_take_root", "__wky_mem_write_address",
        "__wky_mem_replace", "__wky_mem_view", "__wky_mem_value_drop",
        "__wky_mem_value_take", "__wky_mem_value_store", "__wky_mem_value_clear",
        "__wky_mem_stack_invalidate", "__wky_mem_stack_invalidate_range", NULL};
    for (unsigned i=0; safe[i]; ++i) if (!strcmp(name,safe[i])) return 1;
    // Memory/arithmetic/lifetime/debug intrinsics do not acquire heap storage.
    return !strncmp(name,"llvm.",5) && strncmp(name,"llvm.coro.",10);
}
static int allocation_trace(LLVMValueRef fn, LLVMValueRef *path, unsigned depth,
                             char *trace, size_t capacity) {
    const char *name = LLVMIsAFunction(fn) ? LLVMGetValueName(fn) : "<indirect call>";
    if (depth == 128 || !LLVMIsAFunction(fn)) {
        snprintf(trace,capacity,"%s",name); return 1;
    }
    for (unsigned i=0;i<depth;++i) if (path[i]==fn) return 0;
    if (!LLVMGetStringAttributeAtIndex(fn,LLVMAttributeFunctionIndex,"wky.source", sizeof("wky.source") - 1) &&
        noalloc_leaf(name)) return 0;
    if (!LLVMCountBasicBlocks(fn)) {
        snprintf(trace,capacity,"%s (allocation effect is unknown)",name); return 1;
    }
    path[depth++] = fn;
    for (LLVMBasicBlockRef bb=LLVMGetFirstBasicBlock(fn);bb;bb=LLVMGetNextBasicBlock(bb)) {
        for (LLVMValueRef in=LLVMGetFirstInstruction(bb);in;in=LLVMGetNextInstruction(in)) {
            if (!LLVMIsACallInst(in) && !LLVMIsAInvokeInst(in)) continue;
            unsigned cleanup_kind=LLVMGetMDKindIDInContext(LLVMGetTypeContext(LLVMTypeOf(in)),
                "wky.cleanup.callback",sizeof("wky.cleanup.callback")-1);
            if (LLVMGetMetadata(in,cleanup_kind)) {
                snprintf(trace,capacity,"%s -> resource cleanup (allocation effect is unknown)",name); return 1;
            }
            char child[2048];
            if (allocation_trace(LLVMGetCalledValue(in),path,depth,child,sizeof(child))) {
                snprintf(trace,capacity,"%s -> %s",name,child); return 1;
            }
        }
    }
    return 0;
}
void wky_verify_effects(StillCompiler *c) {
    for (LLVMValueRef fn=LLVMGetFirstFunction(c->module);fn;fn=LLVMGetNextFunction(fn)) {
        if (!LLVMGetStringAttributeAtIndex(fn,LLVMAttributeFunctionIndex,"wky.noalloc", sizeof("wky.noalloc") - 1)) continue;
        LLVMValueRef path[128]; char trace[2048];
        if (allocation_trace(fn,path,0,trace,sizeof(trace))) {
            LLVMAttributeRef source=LLVMGetStringAttributeAtIndex(fn,LLVMAttributeFunctionIndex,"wky.source", sizeof("wky.source") - 1);
            unsigned size=0;
            const char *value=source ? LLVMGetStringAttributeValue(source,&size) : NULL;
            char line[32]={0};
            if (value) memcpy(line,value,size<31 ? size : 31);
            still_diag_error_at(STILL_E_EFFECT,c->source_filename,NULL,atoi(line),
                          "noalloc contract failed: %s",trace);
            exit(1);
        }
    }
}
