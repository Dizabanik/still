#include "mir_to_llvm_internal.h"

LLVMValueRef emit_secret_reg_scrub(MirCodegen *cg, LLVMTypeRef rt, LLVMValueRef rv) {
    const char *triple = LLVMGetTarget(cg->mod);
    int is_void = (LLVMGetTypeKind(rt) == LLVMVoidTypeKind);
    int is_scalar = !is_void && (LLVMGetTypeKind(rt) == LLVMIntegerTypeKind || LLVMGetTypeKind(rt) == LLVMPointerTypeKind);
    if (is_arm64_triple(triple)) {
        if (is_scalar) {
            int sub64 = (LLVMGetTypeKind(rt) == LLVMIntegerTypeKind && LLVMGetIntTypeWidth(rt) < 64);
            LLVMTypeRef ct = sub64 ? cg->i64_ty : rt;
            LLVMValueRef arg = sub64 ? LLVMBuildZExt(cg->builder, rv, ct, "scrub_zext") : rv;
            const char *asm_s =
                "mov x1, xzr\nmov x2, xzr\nmov x3, xzr\nmov x4, xzr\n"
                "mov x5, xzr\nmov x6, xzr\nmov x7, xzr\nmov x8, xzr\n"
                "mov x9, xzr\nmov x10, xzr\nmov x11, xzr\nmov x12, xzr\n"
                "mov x13, xzr\nmov x14, xzr\nmov x15, xzr\nmov x16, xzr\nmov x17, xzr\n"
                "movi v0.2d, #0\nmovi v1.2d, #0\nmovi v2.2d, #0\nmovi v3.2d, #0\n"
                "movi v4.2d, #0\nmovi v5.2d, #0\nmovi v6.2d, #0\nmovi v7.2d, #0";
            const char *cons =
                "={x0},0,~{x1},~{x2},~{x3},~{x4},~{x5},~{x6},~{x7},~{x8},"
                "~{x9},~{x10},~{x11},~{x12},~{x13},~{x14},~{x15},~{x16},~{x17},"
                "~{v0},~{v1},~{v2},~{v3},~{v4},~{v5},~{v6},~{v7},~{memory}";
            LLVMTypeRef ft = LLVMFunctionType(ct, &ct, 1, 0);
            LLVMValueRef ia = LLVMGetInlineAsm(ft, (char *)asm_s, strlen(asm_s), (char *)cons, strlen(cons), 1, 0, LLVMInlineAsmDialectATT, 0);
            LLVMValueRef r64 = LLVMBuildCall2(cg->builder, ft, ia, &arg, 1, "scrub_rv");
            return sub64 ? LLVMBuildTrunc(cg->builder, r64, rt, "scrub_trunc") : r64;
        } else {
            const char *asm_s =
                "mov x0, xzr\nmov x1, xzr\nmov x2, xzr\nmov x3, xzr\nmov x4, xzr\n"
                "mov x5, xzr\nmov x6, xzr\nmov x7, xzr\nmov x8, xzr\n"
                "mov x9, xzr\nmov x10, xzr\nmov x11, xzr\nmov x12, xzr\n"
                "mov x13, xzr\nmov x14, xzr\nmov x15, xzr\nmov x16, xzr\nmov x17, xzr\n"
                "movi v0.2d, #0\nmovi v1.2d, #0\nmovi v2.2d, #0\nmovi v3.2d, #0\n"
                "movi v4.2d, #0\nmovi v5.2d, #0\nmovi v6.2d, #0\nmovi v7.2d, #0";
            const char *cons =
                "~{x0},~{x1},~{x2},~{x3},~{x4},~{x5},~{x6},~{x7},~{x8},"
                "~{x9},~{x10},~{x11},~{x12},~{x13},~{x14},~{x15},~{x16},~{x17},"
                "~{v0},~{v1},~{v2},~{v3},~{v4},~{v5},~{v6},~{v7},~{memory}";
            LLVMTypeRef ft = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), NULL, 0, 0);
            LLVMValueRef ia = LLVMGetInlineAsm(ft, (char *)asm_s, strlen(asm_s), (char *)cons, strlen(cons), 1, 0, LLVMInlineAsmDialectATT, 0);
            LLVMBuildCall2(cg->builder, ft, ia, NULL, 0, "");
        }
    } else if (is_x86_64_triple(triple)) {
        if (is_scalar) {
            int sub64 = (LLVMGetTypeKind(rt) == LLVMIntegerTypeKind && LLVMGetIntTypeWidth(rt) < 64);
            LLVMTypeRef ct = sub64 ? cg->i64_ty : rt;
            LLVMValueRef arg = sub64 ? LLVMBuildZExt(cg->builder, rv, ct, "scrub_zext") : rv;
            const char *asm_s =
                "xor %rcx, %rcx\nxor %rdx, %rdx\nxor %rsi, %rsi\nxor %rdi, %rdi\n"
                "xor %r8, %r8\nxor %r9, %r9\nxor %r10, %r10\nxor %r11, %r11\n"
                "pxor %xmm0, %xmm0\npxor %xmm1, %xmm1\npxor %xmm2, %xmm2\npxor %xmm3, %xmm3";
            const char *cons =
                "={rax},0,~{rcx},~{rdx},~{rsi},~{rdi},~{r8},~{r9},~{r10},~{r11},"
                "~{xmm0},~{xmm1},~{xmm2},~{xmm3},~{cc},~{memory}";
            LLVMTypeRef ft = LLVMFunctionType(ct, &ct, 1, 0);
            LLVMValueRef ia = LLVMGetInlineAsm(ft, (char *)asm_s, strlen(asm_s), (char *)cons, strlen(cons), 1, 0, LLVMInlineAsmDialectATT, 0);
            LLVMValueRef r64 = LLVMBuildCall2(cg->builder, ft, ia, &arg, 1, "scrub_rv");
            return sub64 ? LLVMBuildTrunc(cg->builder, r64, rt, "scrub_trunc") : r64;
        } else {
            const char *asm_s =
                "xor %rax, %rax\nxor %rcx, %rcx\nxor %rdx, %rdx\nxor %rsi, %rsi\nxor %rdi, %rdi\n"
                "xor %r8, %r8\nxor %r9, %r9\nxor %r10, %r10\nxor %r11, %r11\n"
                "pxor %xmm0, %xmm0\npxor %xmm1, %xmm1\npxor %xmm2, %xmm2\npxor %xmm3, %xmm3";
            const char *cons =
                "~{rax},~{rcx},~{rdx},~{rsi},~{rdi},~{r8},~{r9},~{r10},~{r11},"
                "~{xmm0},~{xmm1},~{xmm2},~{xmm3},~{cc},~{memory}";
            LLVMTypeRef ft = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), NULL, 0, 0);
            LLVMValueRef ia = LLVMGetInlineAsm(ft, (char *)asm_s, strlen(asm_s), (char *)cons, strlen(cons), 1, 0, LLVMInlineAsmDialectATT, 0);
            LLVMBuildCall2(cg->builder, ft, ia, NULL, 0, "");
        }
    }
    return rv;
}

void synthesize_std_helpers(MirCodegen *cg) {
    /* __wky_std_eputs(ptr s) -> i64 */
    LLVMValueRef ep = LLVMGetNamedFunction(cg->mod, "__wky_std_eputs");
    if (ep && !LLVMCountBasicBlocks(ep)) {
        LLVMSetLinkage(ep, LLVMInternalLinkage);
        LLVMBuilderRef b = LLVMCreateBuilderInContext(cg->ctx);
        LLVMPositionBuilderAtEnd(b, LLVMAppendBasicBlockInContext(cg->ctx, ep, "entry"));
        LLVMValueRef sfn = LLVMGetNamedFunction(cg->mod, "strlen");
        if (!sfn) sfn = LLVMAddFunction(cg->mod, "strlen", LLVMFunctionType(cg->i64_ty, &cg->ptr_ty, 1, 0));
        LLVMValueRef wfn = LLVMGetNamedFunction(cg->mod, "write");
        if (!wfn) {
            LLVMTypeRef wps[3] = { cg->i32_ty, cg->ptr_ty, cg->i64_ty };
            wfn = LLVMAddFunction(cg->mod, "write", LLVMFunctionType(cg->i64_ty, wps, 3, 0));
        }
        LLVMValueRef s = LLVMGetParam(ep, 0);
        LLVMValueRef len = LLVMBuildCall2(b, LLVMGlobalGetValueType(sfn), sfn, &s, 1, "len");
        LLVMValueRef nw = LLVMBuildCall2(b, LLVMGlobalGetValueType(wfn), wfn,
                                         (LLVMValueRef[]){ LLVMConstInt(cg->i32_ty, 2, 0), s, len }, 3, "nw");
        LLVMBuildRet(b, nw);
        LLVMDisposeBuilder(b);
    }
    /* __wky_arg_count / __wky_arg_at */
    LLVMValueRef ac = LLVMGetNamedFunction(cg->mod, "__wky_arg_count");
    LLVMValueRef aa = LLVMGetNamedFunction(cg->mod, "__wky_arg_at");
    if (ac || aa) {
        LLVMValueRef g_argc = LLVMGetNamedGlobal(cg->mod, "__wky_argc");
        if (!g_argc) {
            g_argc = LLVMAddGlobal(cg->mod, cg->i32_ty, "__wky_argc");
            LLVMSetInitializer(g_argc, LLVMConstNull(cg->i32_ty));
            LLVMSetLinkage(g_argc, LLVMPrivateLinkage);
        }
        LLVMValueRef g_argv = LLVMGetNamedGlobal(cg->mod, "__wky_argv");
        if (!g_argv) {
            g_argv = LLVMAddGlobal(cg->mod, cg->ptr_ty, "__wky_argv");
            LLVMSetInitializer(g_argv, LLVMConstNull(cg->ptr_ty));
            LLVMSetLinkage(g_argv, LLVMPrivateLinkage);
        }
        if (ac && !LLVMCountBasicBlocks(ac)) {
            LLVMSetLinkage(ac, LLVMInternalLinkage);
            LLVMBuilderRef b = LLVMCreateBuilderInContext(cg->ctx);
            LLVMPositionBuilderAtEnd(b, LLVMAppendBasicBlockInContext(cg->ctx, ac, "entry"));
            LLVMBuildRet(b, LLVMBuildLoad2(b, cg->i32_ty, g_argc, "argc"));
            LLVMDisposeBuilder(b);
        }
        if (aa && !LLVMCountBasicBlocks(aa)) {
            LLVMSetLinkage(aa, LLVMInternalLinkage);
            LLVMBuilderRef saved = cg->builder;
            cg->builder = LLVMCreateBuilderInContext(cg->ctx);
            LLVMPositionBuilderAtEnd(cg->builder, LLVMAppendBasicBlockInContext(cg->ctx, aa, "entry"));
            LLVMValueRef idx = LLVMGetParam(aa, 0);
            LLVMValueRef cnt = LLVMBuildLoad2(cg->builder, cg->i32_ty, g_argc, "argc");
            emit_trap_if_site_msg(cg, aa, LLVMBuildICmp(cg->builder, LLVMIntUGE, idx, cnt, "arg_oob"),
                                  NULL, "Whisky: trap: argument index out of bounds\n");
            LLVMValueRef av = LLVMBuildLoad2(cg->builder, cg->ptr_ty, g_argv, "argv");
            LLVMValueRef sp = LLVMBuildGEP2(cg->builder, cg->ptr_ty, av, &idx, 1, "slot");
            LLVMValueRef s = LLVMBuildLoad2(cg->builder, cg->ptr_ty, sp, "arg");
            LLVMValueRef sfn = LLVMGetNamedFunction(cg->mod, "strlen");
            if (!sfn) sfn = LLVMAddFunction(cg->mod, "strlen", LLVMFunctionType(cg->i64_ty, &cg->ptr_ty, 1, 0));
            LLVMValueRef len = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(sfn), sfn, &s, 1, "alen");
            LLVMValueRef sl = LLVMConstNull(wky_cg_slice_type(cg));
            sl = LLVMBuildInsertValue(cg->builder, sl, s, 0, "a0");
            sl = LLVMBuildInsertValue(cg->builder, sl, len, 1, "a1");
            LLVMBuildRet(cg->builder, sl);
            LLVMDisposeBuilder(cg->builder);
            cg->builder = saved;
        }
    }
}

static int main_uses_string_views(const MirFunc *fn) {
    const MirType *argv = fn->param_count == 2 ? fn->params[1].type : NULL;
    return argv && argv->kind == MIR_TY_RAW_PTR && argv->inner && argv->inner->kind == MIR_TY_VIEW_SLICE;
}

int main_needs_wrapper(const MirFunc *fn) {
    return fn->ret_type->kind != MIR_TY_I32 || main_uses_string_views(fn);
}

void capture_process_arguments(MirCodegen *cg, LLVMValueRef entry) {
    LLVMValueRef g_argc = LLVMGetNamedGlobal(cg->mod, "__wky_argc");
    LLVMValueRef g_argv = LLVMGetNamedGlobal(cg->mod, "__wky_argv");
    if (g_argc) LLVMBuildStore(cg->builder, LLVMGetParam(entry, 0), g_argc);
    if (g_argv) LLVMBuildStore(cg->builder, LLVMGetParam(entry, 1), g_argv);
}

void emit_main_wrapper(MirCodegen *cg, const MirFunc *fn) {
    LLVMValueRef user = LLVMGetNamedFunction(cg->mod, "main");
    LLVMSetValueName2(user, "wky_main", sizeof("wky_main") - 1);
    LLVMSetLinkage(user, LLVMInternalLinkage);
    LLVMTypeRef params[2] = { cg->i32_ty, cg->ptr_ty };
    LLVMTypeRef signature = LLVMFunctionType(cg->i32_ty, params, 2, 0);
    LLVMValueRef entry = LLVMAddFunction(cg->mod, "main", signature);
    LLVMBasicBlockRef start = LLVMAppendBasicBlockInContext(cg->ctx, entry, "entry");
    LLVMPositionBuilderAtEnd(cg->builder, start);
    LLVMSetCurrentDebugLocation2(cg->builder, NULL);
    capture_process_arguments(cg, entry);
    LLVMValueRef args[2] = { LLVMGetParam(entry, 0), LLVMGetParam(entry, 1) };
    if (main_uses_string_views(fn)) {
        LLVMTypeRef view_type = wky_cg_slice_type(cg);
        LLVMValueRef count = LLVMBuildZExt(cg->builder, args[0], cg->i64_ty, "argc64");
        LLVMValueRef views = LLVMBuildArrayAlloca(cg->builder, view_type, count, "argv_views");
        LLVMValueRef strlen_fn = LLVMGetNamedFunction(cg->mod, "strlen");
        if (!strlen_fn) strlen_fn = LLVMAddFunction(cg->mod, "strlen",
            LLVMFunctionType(cg->i64_ty, &cg->ptr_ty, 1, 0));
        LLVMBasicBlockRef loop = LLVMAppendBasicBlockInContext(cg->ctx, entry, "argv_loop");
        LLVMBasicBlockRef body = LLVMAppendBasicBlockInContext(cg->ctx, entry, "argv_body");
        LLVMBasicBlockRef done = LLVMAppendBasicBlockInContext(cg->ctx, entry, "argv_done");
        LLVMBuildBr(cg->builder, loop);
        LLVMPositionBuilderAtEnd(cg->builder, loop);
        LLVMValueRef i = LLVMBuildPhi(cg->builder, cg->i64_ty, "argv_i");
        LLVMValueRef zero = LLVMConstNull(cg->i64_ty);
        LLVMAddIncoming(i, &zero, &start, 1);
        LLVMBuildCondBr(cg->builder, LLVMBuildICmp(cg->builder, LLVMIntULT, i, count, "argv_more"), body, done);
        LLVMPositionBuilderAtEnd(cg->builder, body);
        LLVMValueRef arg_slot = LLVMBuildGEP2(cg->builder, cg->ptr_ty, args[1], &i, 1, "argv_slot");
        LLVMValueRef arg = LLVMBuildLoad2(cg->builder, cg->ptr_ty, arg_slot, "argv_data");
        LLVMValueRef len = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(strlen_fn), strlen_fn, &arg, 1, "argv_len");
        LLVMValueRef view = LLVMBuildInsertValue(cg->builder, LLVMConstNull(view_type), arg, 0, "view_data");
        view = LLVMBuildInsertValue(cg->builder, view, len, 1, "view_len");
        LLVMValueRef view_slot = LLVMBuildGEP2(cg->builder, view_type, views, &i, 1, "view_slot");
        LLVMBuildStore(cg->builder, view, view_slot);
        LLVMValueRef next = LLVMBuildAdd(cg->builder, i, LLVMConstInt(cg->i64_ty, 1, 0), "argv_next");
        LLVMBuildBr(cg->builder, loop);
        LLVMAddIncoming(i, &next, &body, 1);
        LLVMPositionBuilderAtEnd(cg->builder, done);
        args[1] = views;
    }
    LLVMValueRef result = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(user), user, args, fn->param_count, "");
    LLVMBuildRet(cg->builder, fn->ret_type->kind == MIR_TY_VOID ? LLVMConstNull(cg->i32_ty)
        : coerce_val(cg, result, cg->i32_ty, is_signed_mir_type(fn->ret_type)));
}

static LLVMValueRef get_wky_precond_trap_fn(MirCodegen *cg) {
    if (cg->precond_trap_fn) return cg->precond_trap_fn;
    LLVMValueRef ab = LLVMGetNamedFunction(cg->mod, "abort");
    if (!ab) {
        LLVMTypeRef aft = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), NULL, 0, 0);
        ab = LLVMAddFunction(cg->mod, "abort", aft);
        unsigned nr = LLVMGetEnumAttributeKindForName("noreturn", 8);
        LLVMAddAttributeAtIndex(ab, LLVMAttributeFunctionIndex,
                                LLVMCreateEnumAttribute(cg->ctx, nr, 0));
    }
    LLVMTypeRef pts[2] = { cg->ptr_ty, cg->i64_ty };
    LLVMTypeRef ft = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), pts, 2, 0);
    cg->precond_trap_fn = LLVMAddFunction(cg->mod, "__wky_precond_trap", ft);
    LLVMSetLinkage(cg->precond_trap_fn, LLVMInternalLinkage);
    unsigned nr = LLVMGetEnumAttributeKindForName("noreturn", 8);
    unsigned ni = LLVMGetEnumAttributeKindForName("noinline", 8);
    unsigned cold = LLVMGetEnumAttributeKindForName("cold", 4);
    unsigned nw = LLVMGetEnumAttributeKindForName("nounwind", 8);
    LLVMAddAttributeAtIndex(cg->precond_trap_fn, LLVMAttributeFunctionIndex, LLVMCreateEnumAttribute(cg->ctx, nr, 0));
    LLVMAddAttributeAtIndex(cg->precond_trap_fn, LLVMAttributeFunctionIndex, LLVMCreateEnumAttribute(cg->ctx, ni, 0));
    if (cold) LLVMAddAttributeAtIndex(cg->precond_trap_fn, LLVMAttributeFunctionIndex, LLVMCreateEnumAttribute(cg->ctx, cold, 0));
    LLVMAddAttributeAtIndex(cg->precond_trap_fn, LLVMAttributeFunctionIndex, LLVMCreateEnumAttribute(cg->ctx, nw, 0));
    LLVMBasicBlockRef saved_bb = LLVMGetInsertBlock(cg->builder);
    LLVMMetadataRef saved_dl = LLVMGetCurrentDebugLocation2(cg->builder);
    LLVMSetCurrentDebugLocation2(cg->builder, NULL);
    LLVMPositionBuilderAtEnd(cg->builder, LLVMAppendBasicBlockInContext(cg->ctx, cg->precond_trap_fn, "entry"));
    LLVMValueRef wfn = LLVMGetNamedFunction(cg->mod, "write");
    if (!wfn) {
        LLVMTypeRef wps[3] = { cg->i32_ty, cg->ptr_ty, cg->i64_ty };
        wfn = LLVMAddFunction(cg->mod, "write", LLVMFunctionType(cg->i64_ty, wps, 3, 0));
    }
    LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(wfn), wfn,
                   (LLVMValueRef[]){ LLVMConstInt(cg->i32_ty, 2, 0),
                                     LLVMGetParam(cg->precond_trap_fn, 0),
                                     LLVMGetParam(cg->precond_trap_fn, 1) },
                   3, "");
    LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ab), ab, NULL, 0, "");
    LLVMBuildUnreachable(cg->builder);
    if (saved_bb) LLVMPositionBuilderAtEnd(cg->builder, saved_bb);
    if (saved_dl) LLVMSetCurrentDebugLocation2(cg->builder, saved_dl);
    return cg->precond_trap_fn;
}

static void emit_precond_trap_if(MirCodegen *cg, LLVMValueRef fn, LLVMValueRef cond, const char *msg) {
    LLVMValueRef pfn = get_wky_precond_trap_fn(cg);
    LLVMBasicBlockRef fail_bb = LLVMAppendBasicBlockInContext(cg->ctx, fn, "req_trap");
    LLVMBasicBlockRef ok_bb = LLVMAppendBasicBlockInContext(cg->ctx, fn, "req_ok");
    LLVMBuildCondBr(cg->builder, cond, fail_bb, ok_bb);
    LLVMPositionBuilderAtEnd(cg->builder, fail_bb);
    const char *m = (msg && *msg) ? msg : "Whisky: trap: precondition violated\n";
    size_t mlen = strlen(m);
    LLVMValueRef ms = make_const_cstr(cg, m, mlen);
    LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(pfn), pfn,
                   (LLVMValueRef[]){ ms, LLVMConstInt(cg->i64_ty, mlen, 0) }, 2, "");
    LLVMBuildUnreachable(cg->builder);
    LLVMPositionBuilderAtEnd(cg->builder, ok_bb);
}

static int fn_has_inv_param_llvm(const MirModule *mod, const MirFunc *fn) {
    if (!mod || !fn) return 0;
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        if (fn->params[pi].mode == MIR_MODE_OUT) continue;
        if (mir_type_has_inv(mod, fn->params[pi].type)) return 1;
    }
    return 0;
}

int mir_func_needs_checked_entry(Arena *arena, const MirModule *mod, const MirFunc *fn) {
    if (!mod || !fn || fn->is_extern || !mod->contracts_verified ||
        mod->draft_mode || fn->assurance.is_draft)
        return 0;
    int has_check = (fn->requires_expr && fn->requires_expr[0]) || fn_has_inv_param_llvm(mod, fn);
    if (!has_check) return 0;
    return wky_mir_func_requires_is_runtime_evaluable(arena, mod, fn);
}

char *make_proven_func_name(Arena *arena, const char *name) {
    size_t len = strlen(name) + sizeof("__wky_proven_");
    char *out = arena_alloc(arena, len);
    snprintf(out, len, "__wky_proven_%s", name);
    return out;
}

static LLVMTypeRef dx_sort_llvm_type(MirCodegen *cg, DxSort s) {
    if (s.kind == DX_SORT_BOOL) return cg->i1_ty;
    if (s.kind == DX_SORT_BV && s.width > 0) return LLVMIntTypeInContext(cg->ctx, s.width);
    return cg->i64_ty;
}

static LLVMValueRef resolve_dx_struct_addr(MirCodegen *cg, const DxNode *n,
                                           const MirFunc *fn,
                                           LLVMValueRef *param_addrs,
                                           const MirType **ty_out) {
    if (!n) return NULL;
    if (n->kind == DX_VAR) {
        for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
            if (fn->params[pi].name && !strcmp(fn->params[pi].name, n->name)) {
                const MirType *pt = fn->params[pi].type;
                LLVMValueRef addr = param_addrs[pi];
                if (pt && (pt->kind == MIR_TY_VIEW_REF || pt->kind == MIR_TY_OWNER || pt->kind == MIR_TY_HEAP)) {
                    addr = LLVMBuildLoad2(cg->builder, cg->ptr_ty, addr, "dx_deref");
                    pt = pt->inner;
                }
                if (ty_out) *ty_out = pt;
                return addr;
            }
        }
        return NULL;
    }
    if (n->kind == DX_FIELD) {
        const MirType *base_ty = NULL;
        LLVMValueRef base = resolve_dx_struct_addr(cg, n->lhs, fn, param_addrs, &base_ty);
        if (base && base_ty && !strcmp(n->field, "len") &&
            (base_ty->kind == MIR_TY_VIEW_SLICE || base_ty->kind == MIR_TY_VEC)) {
            LLVMTypeRef layout = base_ty->kind == MIR_TY_VIEW_SLICE ? wky_cg_slice_type(cg) : wky_cg_vec_type(cg);
            if (ty_out) *ty_out = n->mir_type;
            return LLVMBuildStructGEP2(cg->builder, layout, base, 1, n->field);
        }
        if (!base || !base_ty || base_ty->kind != MIR_TY_STRUCT || !base_ty->name) return NULL;
        const MirStruct *ms = mir_find_struct(cg->mir, base_ty->name);
        MirStructLayout *lay = wky_cg_struct_layout(cg, base_ty->name);
        if (!ms || !lay) return NULL;
        for (uint32_t fi = 0; fi < ms->field_count; ++fi) {
            if (ms->fields[fi].name && !strcmp(ms->fields[fi].name, n->field)) {
                const MirType *ft = ms->fields[fi].type;
                LLVMValueRef faddr = LLVMBuildStructGEP2(cg->builder, lay->llvm_ty, base,
                                                         lay->llvm_field_indices[fi], n->field);
                if (ft && (ft->kind == MIR_TY_VIEW_REF || ft->kind == MIR_TY_OWNER || ft->kind == MIR_TY_HEAP)) {
                    faddr = LLVMBuildLoad2(cg->builder, cg->ptr_ty, faddr, "dx_fderef");
                    ft = ft->inner;
                }
                if (ty_out) *ty_out = ft;
                return faddr;
            }
        }
    }
    return NULL;
}

static DxSort dx_eff_sort_rt(const DxNode *n) {
    if (n->sort.kind == DX_SORT_LIT_INT)
        return (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
    return n->sort;
}

static LLVMValueRef eval_dx_llvm_ex(MirCodegen *cg, LLVMValueRef ll_fn,
                                    const DxNode *n, const MirFunc *fn,
                                    LLVMValueRef *param_addrs,
                                    const MirStruct *cur_struct,
                                    LLVMValueRef cur_struct_addr,
                                    const char *it_name, LLVMValueRef it_val,
                                    int in_bv_wrap);

static LLVMValueRef eval_dx_llvm_as(MirCodegen *cg, LLVMValueRef ll_fn,
                                    const DxNode *n, DxSort target, const MirFunc *fn,
                                    LLVMValueRef *param_addrs,
                                    const MirStruct *cur_struct,
                                    LLVMValueRef cur_struct_addr,
                                    const char *it_name, LLVMValueRef it_val,
                                    int in_bv_wrap) {
    if (!n) return LLVMConstNull(dx_sort_llvm_type(cg, target));
    if (n->kind == DX_INT && target.kind == DX_SORT_BV)
        return LLVMConstInt(dx_sort_llvm_type(cg, target), n->uval, 0);
    DxSort src = in_bv_wrap ? dx_eff_sort_rt(n) : dx_math_bv_sort(n);
    LLVMValueRef v = eval_dx_llvm_ex(cg, ll_fn, n, fn, param_addrs, cur_struct,
                                     cur_struct_addr, it_name, it_val, in_bv_wrap);
    if (target.kind == DX_SORT_BV)
        return coerce_val(cg, v, dx_sort_llvm_type(cg, target), src.is_signed);
    return v;
}

static LLVMValueRef eval_dx_llvm_ex(MirCodegen *cg, LLVMValueRef ll_fn,
                                    const DxNode *n, const MirFunc *fn,
                                    LLVMValueRef *param_addrs,
                                    const MirStruct *cur_struct,
                                    LLVMValueRef cur_struct_addr,
                                    const char *it_name, LLVMValueRef it_val,
                                    int in_bv_wrap) {
    if (!n) return LLVMConstNull(cg->i1_ty);
    switch (n->kind) {
    case DX_BOOL:
        return LLVMConstInt(cg->i1_ty, n->uval ? 1 : 0, 0);
    case DX_INT:
        return LLVMConstInt(dx_sort_llvm_type(cg, dx_eff_sort_rt(n)), n->uval, 0);
    case DX_VAR: {
        DxSort vs = dx_eff_sort_rt(n);
        if (it_name && n->name && !strcmp(n->name, it_name) && it_val)
            return coerce_val(cg, it_val, dx_sort_llvm_type(cg, vs), vs.is_signed);
        if (cur_struct && cur_struct_addr) {
            MirStructLayout *lay = wky_cg_struct_layout(cg, cur_struct->name);
            if (lay) {
                for (uint32_t fi = 0; fi < cur_struct->field_count; ++fi) {
                    if (cur_struct->fields[fi].name && !strcmp(cur_struct->fields[fi].name, n->name)) {
                        LLVMValueRef faddr = LLVMBuildStructGEP2(cg->builder, lay->llvm_ty,
                                                                 cur_struct_addr,
                                                                 lay->llvm_field_indices[fi], n->name);
                        return LLVMBuildLoad2(cg->builder, dx_sort_llvm_type(cg, vs), faddr, n->name);
                    }
                }
            }
        }
        for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
            if (fn->params[pi].name && !strcmp(fn->params[pi].name, n->name)) {
                return LLVMBuildLoad2(cg->builder, dx_sort_llvm_type(cg, vs),
                                      param_addrs[pi], n->name);
            }
        }
        return LLVMConstNull(dx_sort_llvm_type(cg, vs));
    }
    case DX_FIELD: {
        DxSort fs = dx_eff_sort_rt(n);
        const MirType *ft = NULL;
        LLVMValueRef faddr = resolve_dx_struct_addr(cg, n, fn, param_addrs, &ft);
        if (!faddr) return LLVMConstNull(dx_sort_llvm_type(cg, fs));
        return LLVMBuildLoad2(cg->builder, dx_sort_llvm_type(cg, fs), faddr, n->field);
    }
    case DX_INDEX:
        return LLVMConstNull(dx_sort_llvm_type(cg, dx_eff_sort_rt(n)));
    case DX_FORALL:
    case DX_EXISTS:
    case DX_SEQ_EMPTY:
    case DX_SEQ_CONTENTS:
    case DX_SEQ_LEN:
    case DX_SEQ_SLICE:
    case DX_SEQ_CONCAT:
    case DX_SEQ_PUSH:
        return LLVMConstNull(cg->i1_ty);
    case DX_ITE: {
        DxSort s = (!in_bv_wrap && dx_eff_sort_rt(n).kind == DX_SORT_BV)
                       ? dx_math_bv_sort(n) : dx_eff_sort_rt(n);
        LLVMValueRef cv = eval_dx_llvm_ex(cg, ll_fn, n->cond, fn, param_addrs, cur_struct,
                                          cur_struct_addr, it_name, it_val, in_bv_wrap);
        LLVMBasicBlockRef tbb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "dx_ite_t");
        LLVMBasicBlockRef ebb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "dx_ite_e");
        LLVMBasicBlockRef mbb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "dx_ite_m");
        LLVMBuildCondBr(cg->builder, cv, tbb, ebb);
        LLVMPositionBuilderAtEnd(cg->builder, tbb);
        LLVMValueRef tv = (s.kind == DX_SORT_BOOL)
            ? eval_dx_llvm_ex(cg, ll_fn, n->lhs, fn, param_addrs, cur_struct, cur_struct_addr, it_name, it_val, in_bv_wrap)
            : eval_dx_llvm_as(cg, ll_fn, n->lhs, s, fn, param_addrs, cur_struct, cur_struct_addr, it_name, it_val, in_bv_wrap);
        LLVMBasicBlockRef tend = LLVMGetInsertBlock(cg->builder);
        LLVMBuildBr(cg->builder, mbb);
        LLVMPositionBuilderAtEnd(cg->builder, ebb);
        LLVMValueRef ev = (s.kind == DX_SORT_BOOL)
            ? eval_dx_llvm_ex(cg, ll_fn, n->rhs, fn, param_addrs, cur_struct, cur_struct_addr, it_name, it_val, in_bv_wrap)
            : eval_dx_llvm_as(cg, ll_fn, n->rhs, s, fn, param_addrs, cur_struct, cur_struct_addr, it_name, it_val, in_bv_wrap);
        LLVMBasicBlockRef eend = LLVMGetInsertBlock(cg->builder);
        LLVMBuildBr(cg->builder, mbb);
        LLVMPositionBuilderAtEnd(cg->builder, mbb);
        LLVMTypeRef rty = dx_sort_llvm_type(cg, s);
        LLVMValueRef phi = LLVMBuildPhi(cg->builder, rty, "dx_ite");
        LLVMValueRef vals[2] = { tv, ev };
        LLVMBasicBlockRef bbs[2] = { tend, eend };
        LLVMAddIncoming(phi, vals, bbs, 2);
        return phi;
    }
    case DX_CAST: {
        DxSort ds = n->sort;
        LLVMValueRef v = eval_dx_llvm_ex(cg, ll_fn, n->lhs, fn, param_addrs, cur_struct,
                                         cur_struct_addr, it_name, it_val, in_bv_wrap);
        if (ds.kind == DX_SORT_BOOL) {
            return LLVMBuildICmp(cg->builder, LLVMIntNE, v, LLVMConstNull(LLVMTypeOf(v)), "dx_cb");
        }
        return coerce_val(cg, v, dx_sort_llvm_type(cg, ds), dx_eff_sort_rt(n->lhs).is_signed);
    }
    case DX_UNOP: {
        if (n->op == DOP_NOT) {
            LLVMValueRef v = eval_dx_llvm_ex(cg, ll_fn, n->lhs, fn, param_addrs, cur_struct,
                                             cur_struct_addr, it_name, it_val, in_bv_wrap);
            return LLVMBuildNot(cg->builder, v, "dx_not");
        }
        if (n->op == DOP_BNOT) {
            DxSort s = dx_eff_sort_rt(n);
            LLVMValueRef v = eval_dx_llvm_as(cg, ll_fn, n->lhs, s, fn, param_addrs, cur_struct,
                                             cur_struct_addr, it_name, it_val, 1);
            return LLVMBuildNot(cg->builder, v, "dx_bnot");
        }
        int wrap_neg = in_bv_wrap || n->is_wrap;
        DxSort s = (!wrap_neg && dx_eff_sort_rt(n).kind == DX_SORT_BV)
                       ? dx_math_bv_sort(n) : dx_eff_sort_rt(n);
        LLVMValueRef v = eval_dx_llvm_as(cg, ll_fn, n->lhs, s, fn, param_addrs, cur_struct,
                                         cur_struct_addr, it_name, it_val, wrap_neg);
        return LLVMBuildNeg(cg->builder, v, "dx_neg");
    }
    case DX_BINOP: {
        if (n->op == DOP_AND || n->op == DOP_OR) {
            LLVMValueRef lv = eval_dx_llvm_ex(cg, ll_fn, n->lhs, fn, param_addrs, cur_struct,
                                              cur_struct_addr, it_name, it_val, in_bv_wrap);
            LLVMBasicBlockRef lhs_bb = LLVMGetInsertBlock(cg->builder);
            LLVMBasicBlockRef rhs_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "dx_rhs");
            LLVMBasicBlockRef merge_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "dx_merge");
            if (n->op == DOP_AND) LLVMBuildCondBr(cg->builder, lv, rhs_bb, merge_bb);
            else LLVMBuildCondBr(cg->builder, lv, merge_bb, rhs_bb);
            LLVMPositionBuilderAtEnd(cg->builder, rhs_bb);
            LLVMValueRef rv = eval_dx_llvm_ex(cg, ll_fn, n->rhs, fn, param_addrs, cur_struct,
                                              cur_struct_addr, it_name, it_val, in_bv_wrap);
            LLVMBasicBlockRef rhs_end = LLVMGetInsertBlock(cg->builder);
            LLVMBuildBr(cg->builder, merge_bb);
            LLVMPositionBuilderAtEnd(cg->builder, merge_bb);
            LLVMValueRef phi = LLVMBuildPhi(cg->builder, cg->i1_ty, "dx_sc");
            LLVMValueRef short_v = LLVMConstInt(cg->i1_ty, n->op == DOP_AND ? 0 : 1, 0);
            LLVMValueRef vals[2] = { short_v, rv };
            LLVMBasicBlockRef bbs[2] = { lhs_bb, rhs_end };
            LLVMAddIncoming(phi, vals, bbs, 2);
            return phi;
        }
        if ((n->op == DOP_EQ || n->op == DOP_NE) &&
            n->lhs->sort.kind == DX_SORT_BOOL && n->rhs->sort.kind == DX_SORT_BOOL) {
            LLVMValueRef lv = eval_dx_llvm_ex(cg, ll_fn, n->lhs, fn, param_addrs, cur_struct,
                                              cur_struct_addr, it_name, it_val, in_bv_wrap);
            LLVMValueRef rv = eval_dx_llvm_ex(cg, ll_fn, n->rhs, fn, param_addrs, cur_struct,
                                              cur_struct_addr, it_name, it_val, in_bv_wrap);
            return LLVMBuildICmp(cg->builder, n->op == DOP_EQ ? LLVMIntEQ : LLVMIntNE, lv, rv, "dx_bcmp");
        }
        /* Match dx_emit_smt_ex exactly: D2 non-overflowing math-int arithmetic and
         * mixed signed/unsigned comparisons by default; exact machine width inside
         * explicit wrap_add/wrap_sub/wrap_mul and bitwise/shift contexts. */
        int is_bitwise = (n->op == DOP_BOR || n->op == DOP_BXOR || n->op == DOP_BAND ||
                          n->op == DOP_SHL || n->op == DOP_SHR);
        int wrap_ctx = in_bv_wrap || n->is_wrap || is_bitwise;
        DxSort ls = dx_eff_sort_rt(n->lhs), rs = dx_eff_sort_rt(n->rhs);
        DxSort cs = dx_eff_sort_rt(n);
        if (!wrap_ctx && (ls.kind == DX_SORT_BV || rs.kind == DX_SORT_BV ||
                          (n->lhs->sort.kind == DX_SORT_LIT_INT && rs.kind == DX_SORT_BV))) {
            if (n->op >= DOP_EQ && n->op <= DOP_GE)
                cs = dx_math_cmp_sort(n->lhs, n->rhs);
            else if (n->op == DOP_ADD || n->op == DOP_SUB || n->op == DOP_MUL ||
                     n->op == DOP_DIV || n->op == DOP_MOD)
                cs = dx_math_bv_sort(n);
        } else if (n->op >= DOP_EQ && n->op <= DOP_GE) {
            if (n->lhs->sort.kind == DX_SORT_LIT_INT) cs = rs;
            else if (n->rhs->sort.kind == DX_SORT_LIT_INT) cs = ls;
            else if (ls.kind == DX_SORT_BV && rs.kind == DX_SORT_BV)
                cs = ls.width >= rs.width ? ls : rs;
            else cs = ls;
        }
        LLVMValueRef lv = eval_dx_llvm_as(cg, ll_fn, n->lhs, cs, fn, param_addrs, cur_struct,
                                          cur_struct_addr, it_name, it_val, wrap_ctx);
        LLVMValueRef rv = eval_dx_llvm_as(cg, ll_fn, n->rhs, cs, fn, param_addrs, cur_struct,
                                          cur_struct_addr, it_name, it_val, wrap_ctx);
        int sgn = (cs.kind == DX_SORT_BV && cs.is_signed);
        if (n->op >= DOP_EQ && n->op <= DOP_GE) {
            LLVMIntPredicate pred =
                n->op == DOP_EQ ? LLVMIntEQ :
                n->op == DOP_NE ? LLVMIntNE :
                n->op == DOP_LT ? (sgn ? LLVMIntSLT : LLVMIntULT) :
                n->op == DOP_LE ? (sgn ? LLVMIntSLE : LLVMIntULE) :
                n->op == DOP_GT ? (sgn ? LLVMIntSGT : LLVMIntUGT) :
                                  (sgn ? LLVMIntSGE : LLVMIntUGE);
            return LLVMBuildICmp(cg->builder, pred, lv, rv, "dx_cmp");
        }
        LLVMTypeRef rty = dx_sort_llvm_type(cg, cs);
        switch (n->op) {
        case DOP_ADD:  return LLVMBuildAdd(cg->builder, lv, rv, "dx_add");
        case DOP_SUB:  return LLVMBuildSub(cg->builder, lv, rv, "dx_sub");
        case DOP_MUL:  return LLVMBuildMul(cg->builder, lv, rv, "dx_mul");
        case DOP_BOR:  return LLVMBuildOr(cg->builder, lv, rv, "dx_or");
        case DOP_BXOR: return LLVMBuildXor(cg->builder, lv, rv, "dx_xor");
        case DOP_BAND: return LLVMBuildAnd(cg->builder, lv, rv, "dx_and");
        case DOP_DIV:
        case DOP_MOD: {
            LLVMValueRef trap_c = LLVMBuildICmp(cg->builder, LLVMIntEQ, rv, LLVMConstNull(rty), "dx_div0");
            if (sgn && (wrap_ctx || cs.width >= 512u)) {
                unsigned bw = LLVMGetIntTypeWidth(rty);
                LLVMValueRef min_v = LLVMBuildShl(cg->builder, LLVMConstInt(rty, 1, 0),
                                                  LLVMConstInt(rty, bw - 1u, 0), "dx_minv");
                LLVMValueRef is_min = LLVMBuildICmp(cg->builder, LLVMIntEQ, lv, min_v, "dx_min");
                LLVMValueRef is_m1 = LLVMBuildICmp(cg->builder, LLVMIntEQ, rv, LLVMConstAllOnes(rty), "dx_m1");
                trap_c = LLVMBuildOr(cg->builder, trap_c, LLVMBuildAnd(cg->builder, is_min, is_m1, "dx_dov"), "dx_dt");
            }
            emit_precond_trap_if(cg, ll_fn, trap_c, "Whisky: trap: invalid arithmetic in precondition\n");
            if (n->op == DOP_DIV) return sgn ? LLVMBuildSDiv(cg->builder, lv, rv, "dx_sdiv") : LLVMBuildUDiv(cg->builder, lv, rv, "dx_udiv");
            return sgn ? LLVMBuildSRem(cg->builder, lv, rv, "dx_srem") : LLVMBuildURem(cg->builder, lv, rv, "dx_urem");
        }
        case DOP_SHL:
        case DOP_SHR: {
            unsigned bw = LLVMGetIntTypeWidth(rty);
            LLVMValueRef soob = LLVMBuildICmp(cg->builder, LLVMIntUGE, rv, LLVMConstInt(rty, bw, 0), "dx_soob");
            emit_precond_trap_if(cg, ll_fn, soob, "Whisky: trap: shift out of range in precondition\n");
            if (n->op == DOP_SHL) return LLVMBuildShl(cg->builder, lv, rv, "dx_shl");
            return sgn ? LLVMBuildAShr(cg->builder, lv, rv, "dx_ashr") : LLVMBuildLShr(cg->builder, lv, rv, "dx_lshr");
        }
        default: break;
        }
        return LLVMConstNull(rty);
    }
    }
    return LLVMConstNull(cg->i1_ty);
}

static LLVMValueRef eval_dx_llvm(MirCodegen *cg, LLVMValueRef ll_fn,
                                 const DxNode *n, const MirFunc *fn,
                                 LLVMValueRef *param_addrs,
                                 const MirStruct *cur_struct,
                                 LLVMValueRef cur_struct_addr) {
    return eval_dx_llvm_ex(cg, ll_fn, n, fn, param_addrs, cur_struct, cur_struct_addr, NULL, NULL, 0);
}

void emit_refinement_check_llvm(MirCodegen *cg, LLVMValueRef ll_fn,
                                       const MirFunc *fn, const char *ref_name,
                                       LLVMValueRef val) {
    if (!ref_name || !val) return;
    const MirRefinement *rf = mir_find_refinement(cg->mir, ref_name);
    if (!rf || !rf->pred_expr || !rf->base_type) {
        emit_precond_trap_if(cg, ll_fn, LLVMConstInt(cg->i1_ty, 1, 0),
                             "Whisky: trap: unknown refinement predicate\n");
        return;
    }
    DxSort bs;
    if (!dx_sort_from_mir_type(rf->base_type, 0, &bs)) {
        emit_precond_trap_if(cg, ll_fn, LLVMConstInt(cg->i1_ty, 1, 0),
                             "Whisky: trap: uncheckable refinement predicate\n");
        return;
    }
    DxVar dv = { .name = "it", .sort = bs, .mir_type = rf->base_type };
    DxNode *pn = NULL;
    int esc = 0;
    char err[256] = "";
    if (!dx_parse_and_check(cg->arena, cg->mir, rf->pred_expr, &dv, 1, 0, 0, 1,
                            &pn, NULL, &esc, err, sizeof(err))) {
        emit_precond_trap_if(cg, ll_fn, LLVMConstInt(cg->i1_ty, 1, 0),
                             "Whisky: trap: uncheckable refinement predicate\n");
        return;
    }
    LLVMValueRef ok = eval_dx_llvm_ex(cg, ll_fn, pn, fn, NULL, NULL, NULL, "it", val, 0);
    emit_precond_trap_if(cg, ll_fn, LLVMBuildNot(cg->builder, ok, "ref_fail"),
                         "Whisky: trap: refinement predicate violated\n");
}

static void emit_struct_inv_entry_checks(MirCodegen *cg, LLVMValueRef ll_fn,
                                         const MirFunc *fn, LLVMValueRef *param_addrs,
                                         LLVMValueRef addr, const MirType *ty, int depth) {
    if (!ty || depth > 32 || !mir_type_has_inv(cg->mir, ty)) return;
    if (ty->kind == MIR_TY_VIEW_REF || ty->kind == MIR_TY_OWNER || ty->kind == MIR_TY_HEAP) {
        LLVMValueRef inner_p = LLVMBuildLoad2(cg->builder, cg->ptr_ty, addr, "inv_deref");
        emit_struct_inv_entry_checks(cg, ll_fn, fn, param_addrs, inner_p, ty->inner, depth + 1);
        return;
    }
    if (ty->kind != MIR_TY_STRUCT || !ty->name) return;
    const MirStruct *ms = mir_find_struct(cg->mir, ty->name);
    if (!ms || ms->is_opaque) return;
    if (ms->inv_expr && ms->inv_expr[0]) {
        uint32_t vc = 0;
        DxVar *vars = ms->field_count ? arena_alloc(cg->arena, sizeof(*vars) * ms->field_count) : NULL;
        for (uint32_t fi = 0; fi < ms->field_count; ++fi) {
            DxSort fs;
            if (!dx_sort_from_mir_type(ms->fields[fi].type, 0, &fs)) continue;
            if (fs.kind != DX_SORT_BV && fs.kind != DX_SORT_BOOL && fs.kind != DX_SORT_FLOAT) continue;
            vars[vc++] = (DxVar){ .name = ms->fields[fi].name, .sort = fs, .mir_type = ms->fields[fi].type };
        }
        DxNode *inv_n = NULL;
        int esc = 0;
        char err[256] = "";
        if (dx_parse_and_check(cg->arena, cg->mir, ms->inv_expr, vars, vc, 0, 0, 1,
                               &inv_n, NULL, &esc, err, sizeof(err))) {
            LLVMValueRef ok = eval_dx_llvm(cg, ll_fn, inv_n, fn, param_addrs, ms, addr);
            emit_precond_trap_if(cg, ll_fn, LLVMBuildNot(cg->builder, ok, "inv_fail"),
                                 "Whisky: trap: struct invariant violated\n");
        } else {
            emit_precond_trap_if(cg, ll_fn, LLVMConstInt(cg->i1_ty, 1, 0),
                                 "Whisky: trap: uncheckable struct invariant\n");
        }
    }
    MirStructLayout *lay = wky_cg_struct_layout(cg, ms->name);
    if (!lay) return;
    for (uint32_t fi = 0; fi < ms->field_count; ++fi) {
        if (mir_type_has_inv(cg->mir, ms->fields[fi].type)) {
            LLVMValueRef faddr = LLVMBuildStructGEP2(cg->builder, lay->llvm_ty, addr,
                                                     lay->llvm_field_indices[fi], ms->fields[fi].name);
            emit_struct_inv_entry_checks(cg, ll_fn, fn, param_addrs, faddr,
                                         ms->fields[fi].type, depth + 1);
        }
    }
}

int emit_checked_entry_wrapper(MirCodegen *cg, const MirFunc *fn, LLVMValueRef proven_fn,
                                      char *err_buf, size_t err_cap) {
    LLVMValueRef ll_fn = LLVMGetNamedFunction(cg->mod, fn->name);
    if (!ll_fn) return 1;
    LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "entry");
    LLVMPositionBuilderAtEnd(cg->builder, entry);
    LLVMSetCurrentDebugLocation2(cg->builder, NULL);

    if (!strcmp(fn->name, "main") && !main_needs_wrapper(fn) && LLVMCountParams(ll_fn) == 2)
        capture_process_arguments(cg, ll_fn);

    int use_sret = wky_cg_return_via_sret(cg, fn);
    unsigned p_off = use_sret ? 1u : 0u;
    LLVMValueRef sret_ptr = use_sret ? LLVMGetParam(ll_fn, 0) : NULL;
    LLVMValueRef *raw_params = fn->param_count ? calloc(fn->param_count, sizeof(*raw_params)) : NULL;
    LLVMValueRef *param_addrs = fn->param_count ? calloc(fn->param_count, sizeof(*param_addrs)) : NULL;
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        raw_params[pi] = LLVMGetParam(ll_fn, pi + p_off);
        if (wky_cg_pass_by_ptr(cg, fn->params[pi].type, fn->params[pi].mode)) {
            param_addrs[pi] = raw_params[pi];
        } else {
            LLVMTypeRef pt = wky_cg_lower_type(cg, fn->params[pi].type);
            param_addrs[pi] = build_entry_alloca(cg, ll_fn, pt, fn->params[pi].type, fn->params[pi].name);
            if (LLVMGetTypeKind(pt) != LLVMVoidTypeKind)
                LLVMBuildStore(cg->builder, raw_params[pi], param_addrs[pi]);
        }
    }

    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        if (fn->params[pi].mode == MIR_MODE_OUT) continue;
        if (mir_type_has_inv(cg->mir, fn->params[pi].type))
            emit_struct_inv_entry_checks(cg, ll_fn, fn, param_addrs,
                                         param_addrs[pi], fn->params[pi].type, 0);
    }

    if (fn->requires_expr && fn->requires_expr[0]) {
        DxVar *vars = fn->param_count ? arena_alloc(cg->arena, sizeof(*vars) * fn->param_count) : NULL;
        uint32_t vc = 0;
        for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
            DxSort ps;
            if (!dx_sort_from_mir_type(fn->params[pi].type, 0, &ps)) continue;
            if (ps.kind != DX_SORT_BV && ps.kind != DX_SORT_BOOL && ps.kind != DX_SORT_FLOAT) continue;
            vars[vc++] = (DxVar){ .name = fn->params[pi].name, .sort = ps, .mir_type = fn->params[pi].type };
        }
        DxNode *req_n = NULL;
        int esc = 0;
        char perr[256] = "";
        if (!dx_parse_and_check(cg->arena, cg->mir, fn->requires_expr, vars, vc, 0, 0, 1,
                                &req_n, NULL, &esc, perr, sizeof(perr))) {
            free(param_addrs);
            free(raw_params);
            snprintf(err_buf, err_cap, "cannot emit runtime check for '%s' @requires(%s): %s",
                     fn->name, fn->requires_expr, perr);
            return 0;
        }
        LLVMValueRef ok = eval_dx_llvm(cg, ll_fn, req_n, fn, param_addrs, NULL, NULL);
        emit_precond_trap_if(cg, ll_fn, LLVMBuildNot(cg->builder, ok, "req_fail"),
                             "Whisky: trap: precondition violated\n");
    }

    LLVMValueRef *call_args = use_sret ? calloc(fn->param_count + 1u, sizeof(*call_args)) : raw_params;
    if (use_sret) {
        call_args[0] = sret_ptr;
        for (uint32_t pi = 0; pi < fn->param_count; ++pi) call_args[pi + 1u] = raw_params[pi];
    }
    LLVMValueRef call = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(proven_fn),
                                       proven_fn, call_args, fn->param_count + p_off, "");
    if (!fn->assurance.is_secret) LLVMSetTailCall(call, 1);
    LLVMTypeRef rt = LLVMGetReturnType(LLVMGlobalGetValueType(proven_fn));
    if (LLVMGetTypeKind(rt) == LLVMVoidTypeKind) LLVMBuildRetVoid(cg->builder);
    else LLVMBuildRet(cg->builder, call);

    if (use_sret) free(call_args);
    free(param_addrs);
    free(raw_params);
    return 1;
}

int mir_func_can_skip_entry_ref(const MirModule *mod, const MirFunc *fn) {
    if (!mod || !fn || mod->draft_mode || fn->assurance.is_draft ||
        !mod->contracts_verified || !fn->ret_refinement_proved ||
        fn->is_pub || fn->is_c_abi)
        return 0;
    for (const MirFunc *of = mod->funcs; of; of = of->next) {
        if (of->assurance.is_draft) return 0;
        for (uint32_t bi = 0; bi < of->block_count; ++bi) {
            const MirBlock *ob = &of->blocks[bi];
            for (uint32_t ii = 0; ii < ob->inst_count; ++ii) {
                const MirInst *oi = &ob->insts[ii];
                if (oi->op == MIR_OP_FUNC_ADDR && oi->callee_name && fn->name &&
                    !strcmp(oi->callee_name, fn->name))
                    return 0;
            }
        }
    }
    return 1;
}

