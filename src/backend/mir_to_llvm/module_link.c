#include "mir_to_llvm_internal.h"

void wky_cg_match_module_target(MirCodegen *cg, LLVMModuleRef linked) {
    LLVMSetTarget(linked, LLVMGetTarget(cg->mod));
    LLVMSetDataLayout(linked, LLVMGetDataLayoutStr(cg->mod));
}

static int link_embedded_io_runtime(MirCodegen *cg, char *err_buf, size_t err_cap) {
    int needed = cg->mir->uses_print;
    if (!needed) {
        for (LLVMValueRef f = LLVMGetFirstFunction(cg->mod); f; f = LLVMGetNextFunction(f)) {
            const char *nm = LLVMGetValueName(f);
            if (nm && (!strncmp(nm, "__wky_print_", 12) || !strncmp(nm, "wky_text_", 9) ||
                       !strncmp(nm, "__wky_slice_", 12) || !strcmp(nm, "__wky_vec_replace") ||
                       !strcmp(nm, "__wky_udiv128")) &&
                !LLVMCountBasicBlocks(f)) {
                needed = 1;
                break;
            }
        }
    }
    if (!needed) return 1;
    if (cg->opts && cg->opts->runtime_external) return 1;
    LLVMMemoryBufferRef buf = LLVMCreateMemoryBufferWithMemoryRange(
        (const char *)wky_runtime_bc, sizeof(wky_runtime_bc), "wky_runtime.bc", 0);
    LLVMModuleRef rt_mod = NULL;
    if (LLVMParseBitcodeInContext2(cg->ctx, buf, &rt_mod)) {
        LLVMDisposeMemoryBuffer(buf);
        set_err(err_buf, err_cap, "failed to parse embedded wky_runtime bitcode");
        return 0;
    }
    LLVMDisposeMemoryBuffer(buf);
    wky_cg_match_module_target(cg, rt_mod);
    /* Record defined symbol names from rt_mod BEFORE linking so we can internalize
     * them AFTER LLVMLinkModules2 (internalizing before linking prevents LLVM from
     * resolving external declarations in cg->mod against rt_mod definitions). */
    const char *rt_fns[64];
    size_t rt_fn_cnt = 0;
    const char *rt_globs[64];
    size_t rt_glob_cnt = 0;
    for (LLVMValueRef f = LLVMGetFirstFunction(rt_mod); f; f = LLVMGetNextFunction(f)) {
        if (LLVMCountBasicBlocks(f) && rt_fn_cnt < 64)
            rt_fns[rt_fn_cnt++] = arena_strdup(cg->arena, LLVMGetValueName(f));
    }
    for (LLVMValueRef g = LLVMGetFirstGlobal(rt_mod); g; g = LLVMGetNextGlobal(g)) {
        if (LLVMGetInitializer(g) && rt_glob_cnt < 64)
            rt_globs[rt_glob_cnt++] = arena_strdup(cg->arena, LLVMGetValueName(g));
    }
    if (LLVMLinkModules2(cg->mod, rt_mod)) {
        set_err(err_buf, err_cap, "failed to link embedded wky_runtime bitcode");
        return 0;
    }
    for (size_t i = 0; i < rt_fn_cnt; ++i) {
        LLVMValueRef f = LLVMGetNamedFunction(cg->mod, rt_fns[i]);
        if (f && LLVMCountBasicBlocks(f)) LLVMSetLinkage(f, LLVMInternalLinkage);
    }
    for (size_t i = 0; i < rt_glob_cnt; ++i) {
        LLVMValueRef g = LLVMGetNamedGlobal(cg->mod, rt_globs[i]);
        if (g && LLVMGetInitializer(g)) LLVMSetLinkage(g, LLVMInternalLinkage);
    }
    return 1;
}

static int link_embedded_kama_u64_runtime(MirCodegen *cg, int opt_level, char *err_buf, size_t err_cap) {
    if (opt_level < 2 || (cg->mir && cg->mir->draft_mode)) return 1;
    if (cg->opts && cg->opts->runtime_external) return 1;
    int needed = 0;
    const char *targets[4] = {
        "wky_std_hash_word_get_ptr", "wky_std_hash_word_put",
        "wky_std_hash_word_pop", "wky_std_hash_word_next_ptr"
    };
    for (size_t i = 0; i < 4; ++i) {
        LLVMValueRef f = LLVMGetNamedFunction(cg->mod, targets[i]);
        if (f && !LLVMCountBasicBlocks(f)) { needed = 1; break; }
    }
    if (!needed) return 1;
    LLVMMemoryBufferRef buf = LLVMCreateMemoryBufferWithMemoryRange(
        (const char *)wky_kama_u64_fast_bc, sizeof(wky_kama_u64_fast_bc), "wky_kama_u64_fast.bc", 0);
    LLVMModuleRef rt_mod = NULL;
    if (LLVMParseBitcodeInContext2(cg->ctx, buf, &rt_mod)) {
        LLVMDisposeMemoryBuffer(buf);
        set_err(err_buf, err_cap, "failed to parse embedded wky_kama_u64_fast bitcode");
        return 0;
    }
    LLVMDisposeMemoryBuffer(buf);
    wky_cg_match_module_target(cg, rt_mod);
    const char *rt_fns[256];
    size_t rt_fn_cnt = 0;
    const char *rt_globs[64];
    size_t rt_glob_cnt = 0;
    for (LLVMValueRef f = LLVMGetFirstFunction(rt_mod); f; f = LLVMGetNextFunction(f)) {
        if (LLVMCountBasicBlocks(f) && rt_fn_cnt < 256)
            rt_fns[rt_fn_cnt++] = arena_strdup(cg->arena, LLVMGetValueName(f));
    }
    for (LLVMValueRef g = LLVMGetFirstGlobal(rt_mod); g; g = LLVMGetNextGlobal(g)) {
        if (LLVMGetInitializer(g) && rt_glob_cnt < 64)
            rt_globs[rt_glob_cnt++] = arena_strdup(cg->arena, LLVMGetValueName(g));
    }
    if (LLVMLinkModules2(cg->mod, rt_mod)) {
        set_err(err_buf, err_cap, "failed to link embedded wky_kama_u64_fast bitcode");
        return 0;
    }
    unsigned ai = LLVMGetEnumAttributeKindForName("alwaysinline", 12);
    for (size_t i = 0; i < rt_fn_cnt; ++i) {
        LLVMValueRef f = LLVMGetNamedFunction(cg->mod, rt_fns[i]);
        if (f && LLVMCountBasicBlocks(f)) {
            LLVMSetLinkage(f, LLVMInternalLinkage);
            if (ai && (!strcmp(rt_fns[i], "wky_std_hash_word_get_ptr") ||
                       !strcmp(rt_fns[i], "wky_std_hash_word_put") ||
                       !strcmp(rt_fns[i], "wky_std_hash_word_pop"))) {
                LLVMAddAttributeAtIndex(f, LLVMAttributeFunctionIndex,
                                        LLVMCreateEnumAttribute(cg->ctx, ai, 0));
            }
        }
    }
    for (size_t i = 0; i < rt_glob_cnt; ++i) {
        LLVMValueRef g = LLVMGetNamedGlobal(cg->mod, rt_globs[i]);
        if (g && LLVMGetInitializer(g)) LLVMSetLinkage(g, LLVMInternalLinkage);
    }
    return 1;
}

static int link_native_bitcode_files(MirCodegen *cg, char *err_buf, size_t err_cap) {
    if (!cg->opts || !cg->opts->native_bitcode_count) return 1;
    for (size_t i = 0; i < cg->opts->native_bitcode_count; ++i) {
        const char *path = cg->opts->native_bitcode[i];
        LLVMMemoryBufferRef bytes = NULL;
        LLVMModuleRef lmod = NULL;
        char *lerr = NULL;
        if (LLVMCreateMemoryBufferWithContentsOfFile(path, &bytes, &lerr)) {
            snprintf(err_buf, err_cap, "cannot read native bitcode '%s': %s", path, lerr ? lerr : "?");
            if (lerr) LLVMDisposeMessage(lerr);
            return 0;
        }
        LLVMBool bad = LLVMParseBitcodeInContext2(cg->ctx, bytes, &lmod);
        LLVMDisposeMemoryBuffer(bytes);
        if (bad) {
            snprintf(err_buf, err_cap, "cannot parse native bitcode '%s'", path);
            return 0;
        }
        char *actual = LLVMNormalizeTargetTriple(LLVMGetTarget(lmod));
        char *expected = LLVMNormalizeTargetTriple(LLVMGetTarget(cg->mod));
        int same = !strcmp(actual, expected);
        const char *aos = strstr(actual, "-apple-macosx"), *eos = strstr(expected, "-apple-macosx");
        if (!same && aos && eos && (aos - actual) == (eos - expected) &&
            !memcmp(actual, expected, (size_t)(aos - actual))) {
            unsigned fm[3] = {0}, to[3] = {0};
            sscanf(aos + sizeof("-apple-macosx") - 1, "%u.%u.%u", &fm[0], &fm[1], &fm[2]);
            sscanf(eos + sizeof("-apple-macosx") - 1, "%u.%u.%u", &to[0], &to[1], &to[2]);
            same = fm[0] && (fm[0] < to[0] || (fm[0] == to[0] && (fm[1] < to[1] || (fm[1] == to[1] && fm[2] <= to[2]))));
        }
        if (!same) {
            snprintf(err_buf, err_cap, "native bitcode '%s' targets '%s'; expected '%s'", path, actual, expected);
            LLVMDisposeMessage(actual);
            LLVMDisposeMessage(expected);
            LLVMDisposeModule(lmod);
            return 0;
        }
        LLVMDisposeMessage(actual);
        LLVMDisposeMessage(expected);
        const char *layout = LLVMGetDataLayoutStr(lmod);
        if (!*layout || LLVMPointerSize(LLVMGetModuleDataLayout(lmod)) != LLVMPointerSize(cg->target_data) ||
            LLVMByteOrder(LLVMGetModuleDataLayout(lmod)) != LLVMByteOrder(cg->target_data)) {
            snprintf(err_buf, err_cap, "native bitcode '%s' has an incompatible data layout", path);
            LLVMDisposeModule(lmod);
            return 0;
        }
        wky_cg_match_module_target(cg, lmod);
        for (LLVMValueRef f = LLVMGetFirstFunction(lmod); f; f = LLVMGetNextFunction(f)) {
            if (!LLVMCountBasicBlocks(f)) continue;
            LLVMValueRef prior = LLVMGetNamedFunction(cg->mod, LLVMGetValueName(f));
            if (prior && !LLVMCountBasicBlocks(prior) &&
                (LLVMGlobalGetValueType(prior) != LLVMGlobalGetValueType(f) ||
                 LLVMGetFunctionCallConv(prior) != LLVMGetFunctionCallConv(f))) {
                snprintf(err_buf, err_cap, "native bitcode '%s' disagrees with declaration of '%s'",
                         path, LLVMGetValueName(f));
                LLVMDisposeModule(lmod);
                return 0;
            }
        }
        if (LLVMLinkModules2(cg->mod, lmod)) {
            snprintf(err_buf, err_cap, "cannot link native bitcode '%s'", path);
            return 0;
        }
    }
    return 1;
}

static void emit_global_ctors_if_needed(MirCodegen *cg) {
    LLVMValueRef ginit = LLVMGetNamedFunction(cg->mod, "__wky_globals_init");
    if (!ginit || !LLVMCountBasicBlocks(ginit)) return;
    LLVMTypeRef entry_fields[3] = { cg->i32_ty, cg->ptr_ty, cg->ptr_ty };
    LLVMTypeRef entry_ty = LLVMStructTypeInContext(cg->ctx, entry_fields, 3, 0);
    LLVMValueRef entry_vals[3] = { LLVMConstInt(cg->i32_ty, 65535, 0), ginit, LLVMConstNull(cg->ptr_ty) };
    LLVMValueRef elem = LLVMConstStructInContext(cg->ctx, entry_vals, 3, 0);
    LLVMValueRef arr = LLVMConstArray2(entry_ty, &elem, 1);
    LLVMValueRef ctors = LLVMAddGlobal(cg->mod, LLVMTypeOf(arr), "llvm.global_ctors");
    LLVMSetInitializer(ctors, arr);
    LLVMSetLinkage(ctors, LLVMAppendingLinkage);
}

static void emit_test_runner_if_needed(MirCodegen *cg) {
    if (!cg->mir->test_mode) return;
    LLVMValueRef user_main = LLVMGetNamedFunction(cg->mod, "main");
    if (user_main) {
        LLVMSetValueName2(user_main, "__wky_user_main", sizeof("__wky_user_main") - 1);
        LLVMSetLinkage(user_main, LLVMInternalLinkage);
    }
    LLVMTypeRef main_ty = LLVMFunctionType(cg->i32_ty, NULL, 0, 0);
    LLVMValueRef main_fn = LLVMAddFunction(cg->mod, "main", main_ty);
    LLVMBuilderRef b = LLVMCreateBuilderInContext(cg->ctx);
    LLVMPositionBuilderAtEnd(b, LLVMAppendBasicBlockInContext(cg->ctx, main_fn, "entry"));
    LLVMValueRef pfn = LLVMGetNamedFunction(cg->mod, "printf");
    if (!pfn) pfn = LLVMAddFunction(cg->mod, "printf", LLVMFunctionType(cg->i32_ty, &cg->ptr_ty, 1, 1));
    LLVMValueRef fail_slot = LLVMBuildAlloca(b, cg->i32_ty, "fails");
    LLVMBuildStore(b, LLVMConstNull(cg->i32_ty), fail_slot);

    /* Reverse order = declaration order */
    uint32_t fc = 0;
    for (const MirFunc *fn = cg->mir->funcs; fn; fn = fn->next) fc++;
    const MirFunc **farr = fc ? arena_alloc(cg->arena, sizeof(*farr) * fc) : NULL;
    { uint32_t i = fc; for (const MirFunc *fn = cg->mir->funcs; fn; fn = fn->next) farr[--i] = fn; }

    LLVMValueRef fmt_pass = make_const_cstr(cg, "  PASS %s\n", 10);
    LLVMValueRef fmt_fail = make_const_cstr(cg, "  FAIL %s\n", 10);
    LLVMValueRef fmt_skip = make_const_cstr(cg, "  SKIP %s\n", 10);

    for (uint32_t i = 0; i < fc; ++i) {
        const MirFunc *fn = farr[i];
        if (!fn->is_test || fn->is_extern) continue;
        LLVMValueRef nm = make_const_cstr(cg, fn->name, strlen(fn->name));
        if (fn->is_ignored) {
            LLVMBuildCall2(b, LLVMGlobalGetValueType(pfn), pfn, (LLVMValueRef[]){ fmt_skip, nm }, 2, "");
            continue;
        }
        LLVMValueRef tf = LLVMGetNamedFunction(cg->mod, fn->name);
        if (!tf) continue;
        LLVMTypeRef tft = LLVMGlobalGetValueType(tf);
        LLVMValueRef r = LLVMBuildCall2(b, tft, tf, NULL, 0, "");
        LLVMTypeRef rt = LLVMGetReturnType(tft);
        if (LLVMGetTypeKind(rt) == LLVMVoidTypeKind) {
            LLVMBuildCall2(b, LLVMGlobalGetValueType(pfn), pfn, (LLVMValueRef[]){ fmt_pass, nm }, 2, "");
        } else {
            LLVMValueRef ok = LLVMBuildICmp(b, LLVMIntEQ, r, LLVMConstNull(rt), "tok");
            LLVMBasicBlockRef pbb = LLVMAppendBasicBlockInContext(cg->ctx, main_fn, "tpass");
            LLVMBasicBlockRef fbb = LLVMAppendBasicBlockInContext(cg->ctx, main_fn, "tfail");
            LLVMBasicBlockRef nbb = LLVMAppendBasicBlockInContext(cg->ctx, main_fn, "tnext");
            LLVMBuildCondBr(b, ok, pbb, fbb);
            LLVMPositionBuilderAtEnd(b, pbb);
            LLVMBuildCall2(b, LLVMGlobalGetValueType(pfn), pfn, (LLVMValueRef[]){ fmt_pass, nm }, 2, "");
            LLVMBuildBr(b, nbb);
            LLVMPositionBuilderAtEnd(b, fbb);
            LLVMBuildCall2(b, LLVMGlobalGetValueType(pfn), pfn, (LLVMValueRef[]){ fmt_fail, nm }, 2, "");
            LLVMValueRef fc_v = LLVMBuildLoad2(b, cg->i32_ty, fail_slot, "fc");
            LLVMBuildStore(b, LLVMBuildAdd(b, fc_v, LLVMConstInt(cg->i32_ty, 1, 0), "fc1"), fail_slot);
            LLVMBuildBr(b, nbb);
            LLVMPositionBuilderAtEnd(b, nbb);
        }
    }
    LLVMValueRef fails = LLVMBuildLoad2(b, cg->i32_ty, fail_slot, "fails_out");
    LLVMBuildRet(b, LLVMBuildSelect(b, LLVMBuildICmp(b, LLVMIntNE, fails, LLVMConstNull(cg->i32_ty), "anyf"),
                                    LLVMConstInt(cg->i32_ty, 1, 0), LLVMConstNull(cg->i32_ty), "rc"));
    LLVMDisposeBuilder(b);
}

static int lower_module_into_cg(MirCodegen *cg, char *err_buf, size_t err_cap) {
    if (cg->mir->is_proof_only) {
        char *verify_err = NULL;
        if (LLVMVerifyModule(cg->mod, LLVMReturnStatusAction, &verify_err)) {
            set_err(err_buf, err_cap, verify_err);
            LLVMDisposeMessage(verify_err);
            return 0;
        }
        if (verify_err) LLVMDisposeMessage(verify_err);
        return 1;
    }
    declare_runtime_helpers(cg);
    define_struct_bodies(cg);
    define_enum_layouts(cg);
    wky_mir_di_init(cg, cg->opts && cg->opts->source_file ? cg->opts->source_file : cg->mir->source_file);

    /* Globals */
    for (const MirGlobal *g = cg->mir->globals; g; g = g->next) {
        if (!g->name || LLVMGetNamedGlobal(cg->mod, g->name)) continue;
        LLVMTypeRef gt = wky_cg_lower_type(cg, g->type);
        if (LLVMGetTypeKind(gt) == LLVMVoidTypeKind) gt = cg->i64_ty;
        LLVMValueRef gv = LLVMAddGlobal(cg->mod, gt, g->name);
        uint64_t al = wky_cg_type_align(cg, g->type);
        if (al > 1) LLVMSetAlignment(gv, (unsigned)al);
        LLVMValueRef init = LLVMConstNull(gt);
        if (g->init_kind == 1 && LLVMGetTypeKind(gt) == LLVMIntegerTypeKind) {
            if (LLVMGetIntTypeWidth(gt) == 128 && g->has_init_int_hi) {
                uint64_t words[2] = { (uint64_t)g->init_int, g->init_int_hi };
                init = LLVMConstIntOfArbitraryPrecision(gt, 2, words);
            } else {
                init = LLVMConstInt(gt, (unsigned long long)g->init_int,
                                    is_signed_mir_type(g->type));
            }
        }
        else if (g->init_kind == 2 && is_llvm_fp(LLVMGetTypeKind(gt)))
            init = LLVMConstReal(gt, g->init_float);
        else if (g->init_kind == 3 && LLVMGetTypeKind(gt) == LLVMPointerTypeKind) {
            init = make_const_cstr(cg, g->init_str ? g->init_str : "", g->init_str_len);
        } else if (g->init_kind == 3 && g->type && g->type->kind == MIR_TY_VIEW_SLICE) {
            LLVMValueRef cs = make_const_cstr(cg, g->init_str ? g->init_str : "", g->init_str_len);
            LLVMValueRef vals[2] = { cs, LLVMConstInt(cg->i64_ty, g->init_str_len, 0) };
            init = LLVMConstStructInContext(cg->ctx, vals, 2, 0);
        }
        LLVMSetInitializer(gv, init);
        /* Non-folded constants are written once by __wky_globals_init. */
        if (g->is_const && g->init_kind != 0) LLVMSetGlobalConstant(gv, 1);
        LLVMSetLinkage(gv, g->is_pub ? LLVMExternalLinkage : LLVMInternalLinkage);
    }

    int needs_cli_args = (mir_find_func(cg->mir, "__wky_arg_count") != NULL ||
                          mir_find_func(cg->mir, "__wky_arg_at") != NULL);

    /* Pre-declare all functions (erasing spec fn / proof fn completely). */
    for (const MirFunc *fn = cg->mir->funcs; fn; fn = fn->next) {
        if (fn->assurance.is_spec_fn || fn->assurance.is_proof_fn) continue;
        if (LLVMGetNamedFunction(cg->mod, fn->name)) continue;
        LLVMTypeRef ft;
        if (!strcmp(fn->name, "main") && fn->param_count == 0 && needs_cli_args &&
            !main_needs_wrapper(fn)) {
            LLVMTypeRef mps[2] = { cg->i32_ty, cg->ptr_ty };
            ft = LLVMFunctionType(wky_cg_lower_type(cg, fn->ret_type), mps, 2, 0);
        } else {
            ft = function_llvm_type(cg, fn);
        }
        LLVMValueRef ll_fn = LLVMAddFunction(cg->mod, fn->name, ft);
        int keep_ext = (fn->is_extern || !strcmp(fn->name, "main") || fn->is_c_abi ||
                        (!(cg->opts && cg->opts->internalize_exe) && fn->is_pub));
        LLVMSetLinkage(ll_fn, keep_ext ? LLVMExternalLinkage : LLVMInternalLinkage);
        int needs_wrap = mir_func_needs_checked_entry(cg->arena, cg->mir, fn);
        attach_param_attrs(cg, ll_fn, fn, !needs_wrap);
        if (needs_wrap) {
            char *pname = make_proven_func_name(cg->arena, fn->name);
            LLVMValueRef p_fn = LLVMAddFunction(cg->mod, pname, ft);
            LLVMSetLinkage(p_fn, LLVMPrivateLinkage);
            attach_param_attrs(cg, p_fn, fn, 1);
        }
    }
    synthesize_std_helpers(cg);

    for (const MirFunc *fn = cg->mir->funcs; fn; fn = fn->next) {
        if (fn->assurance.is_spec_fn || fn->assurance.is_proof_fn) continue;
        if (mir_func_needs_checked_entry(cg->arena, cg->mir, fn)) {
            char *pname = make_proven_func_name(cg->arena, fn->name);
            LLVMValueRef p_fn = LLVMGetNamedFunction(cg->mod, pname);
            if (!lower_func_body(cg, fn, p_fn, 0, err_buf, err_cap)) return 0;
            if (!emit_checked_entry_wrapper(cg, fn, p_fn, err_buf, err_cap)) return 0;
        } else {
            LLVMValueRef ll_fn = LLVMGetNamedFunction(cg->mod, fn->name);
            if (!lower_func_body(cg, fn, ll_fn, 1, err_buf, err_cap)) return 0;
        }
    }

    const MirFunc *main_fn = mir_find_func(cg->mir, "main");
    if (!cg->mir->test_mode && main_fn && !main_fn->is_extern && main_needs_wrapper(main_fn))
        emit_main_wrapper(cg, main_fn);
    emit_global_ctors_if_needed(cg);
    emit_test_runner_if_needed(cg);
    wky_mir_di_finalize(cg);

    if (!link_embedded_io_runtime(cg, err_buf, err_cap)) return 0;

    char *verify_err = NULL;
    if (LLVMVerifyModule(cg->mod, LLVMReturnStatusAction, &verify_err)) {
        set_err(err_buf, err_cap, verify_err);
        LLVMDisposeMessage(verify_err);
        return 0;
    }
    if (verify_err) LLVMDisposeMessage(verify_err);
    return 1;
}

const char *wky_llvm_features_for_simd(const char *triple, const char *feat) {
    if (!feat || !feat[0]) return "";
    int is_x86 = triple && (!strncmp(triple, "x86_64", 6) || !strncmp(triple, "amd64", 5));
    int is_arm = triple && (!strncmp(triple, "arm64", 5) || !strncmp(triple, "aarch64", 7));
    if (is_x86) {
        if (strstr(feat, "avx512")) return "+avx512f,+avx512bw,+avx512dq,+avx512vl";
        if (strstr(feat, "avx2")) return "+avx2";
        if (strstr(feat, "sse")) return "+sse4.2,+ssse3";
    } else if (is_arm) {
        if (strstr(feat, "neon")) return "+neon";
    }
    return "";
}

static int module_uses_atomic128(const MirModule *m) {
    if (!m) return 0;
    for (const MirFunc *fn = m->funcs; fn; fn = fn->next) {
        for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
            const MirBlock *b = &fn->blocks[bi];
            for (uint32_t ii = 0; ii < b->inst_count; ++ii) {
                const MirInst *in = &b->insts[ii];
                if (in->op != MIR_OP_ATOMIC_LOAD && in->op != MIR_OP_ATOMIC_STORE &&
                    in->op != MIR_OP_ATOMIC_CAS && in->op != MIR_OP_ATOMIC_RMW &&
                    in->op != MIR_OP_ATOMIC_WAIT)
                    continue;
                const MirPath *p = (in->op == MIR_OP_ATOMIC_LOAD || in->op == MIR_OP_ATOMIC_WAIT)
                    ? (in->has_src_path ? &in->src_path : NULL)
                    : (in->has_dst_path ? &in->dst_path : NULL);
                if (!p) continue;
                const MirType *ty = mir_resolve_path_type(m, fn, p);
                if (ty && ty->kind == MIR_TY_VIEW_REF) ty = ty->inner;
                if (ty && ty->kind == MIR_TY_ATOMIC) ty = ty->inner;
                if (ty && (ty->kind == MIR_TY_I128 || ty->kind == MIR_TY_U128))
                    return 1;
            }
        }
    }
    return 0;
}

static int llvm_module_uses_atomic128(LLVMModuleRef mod) {
    if (!mod) return 0;
    for (LLVMValueRef fn = LLVMGetFirstFunction(mod); fn; fn = LLVMGetNextFunction(fn)) {
        for (LLVMBasicBlockRef bb = LLVMGetFirstBasicBlock(fn); bb; bb = LLVMGetNextBasicBlock(bb)) {
            for (LLVMValueRef ins = LLVMGetFirstInstruction(bb); ins; ins = LLVMGetNextInstruction(ins)) {
                LLVMOpcode op = LLVMGetInstructionOpcode(ins);
                LLVMTypeRef ty = NULL;
                if (op == LLVMAtomicRMW) {
                    ty = LLVMTypeOf(LLVMGetOperand(ins, 1));
                } else if (op == LLVMAtomicCmpXchg) {
                    ty = LLVMTypeOf(LLVMGetOperand(ins, 1));
                } else if (op == LLVMLoad && LLVMGetOrdering(ins) != LLVMAtomicOrderingNotAtomic) {
                    ty = LLVMTypeOf(ins);
                } else if (op == LLVMStore && LLVMGetOrdering(ins) != LLVMAtomicOrderingNotAtomic) {
                    ty = LLVMTypeOf(LLVMGetOperand(ins, 0));
                }
                if (ty && LLVMGetTypeKind(ty) == LLVMIntegerTypeKind && LLVMGetIntTypeWidth(ty) >= 128u)
                    return 1;
            }
        }
    }
    return 0;
}

static void append_feature_if_missing(char *buf, size_t cap, const char *feat) {
    if (!buf || !feat || !*feat) return;
    const char *needle = (*feat == '+' || *feat == '-') ? (feat + 1) : feat;
    if (strstr(buf, needle)) return;
    size_t len = strlen(buf);
    if (len + strlen(feat) + 2 >= cap) return;
    if (len) { buf[len++] = ','; buf[len] = '\0'; }
    strcat(buf, feat);
}

LLVMModuleRef wky_mir_to_llvm(const MirModule *m, LLVMContextRef ctx,
                              const char *target_triple,
                              char *err_buf, size_t err_cap) {
    LLVMInitializeNativeTarget();
    LLVMInitializeNativeAsmPrinter();
    LLVMInitializeNativeAsmParser();
    char *triple = resolve_native_triple(target_triple, err_buf, err_cap);
    if (!triple) return NULL;
    LLVMTargetRef target = NULL;
    char *target_err = NULL;
    if (LLVMGetTargetFromTriple(triple, &target, &target_err)) {
        set_err(err_buf, err_cap, target_err);
        LLVMDisposeMessage(target_err);
        free(triple);
        return NULL;
    }
    char feat_buf[256];
    snprintf(feat_buf, sizeof(feat_buf), "%s", wky_llvm_features_for_simd(triple, m->target_simd_feature));
    if (module_uses_atomic128(m) && (!strncmp(triple, "x86_64", 6) || !strncmp(triple, "amd64", 5)))
        append_feature_if_missing(feat_buf, sizeof(feat_buf), "+cx16");
    LLVMTargetMachineRef tm = LLVMCreateTargetMachine(
        target, triple, "generic", feat_buf,
        LLVMCodeGenLevelDefault, LLVMRelocPIC, LLVMCodeModelDefault);
    LLVMTargetDataRef td = LLVMCreateTargetDataLayout(tm);
    LLVMModuleRef mod = LLVMModuleCreateWithNameInContext(m->name ? m->name : "wky_mir", ctx);
    LLVMSetTarget(mod, triple);
    LLVMSetModuleDataLayout(mod, td);
    free(triple);

    Arena local_arena;
    arena_init(&local_arena, 65536);
    MirCodegen cg = {
        .arena = &local_arena, .mir = m, .opts = NULL, .ctx = ctx, .mod = mod,
        .builder = LLVMCreateBuilderInContext(ctx), .target_data = td,
        .ptr_ty = LLVMPointerTypeInContext(ctx, 0),
        .i1_ty = LLVMInt1TypeInContext(ctx), .i8_ty = LLVMInt8TypeInContext(ctx),
        .i32_ty = LLVMInt32TypeInContext(ctx), .i64_ty = LLVMInt64TypeInContext(ctx)
    };
    int ok = lower_module_into_cg(&cg, err_buf, err_cap);
    if (ok) ok = wky_mir_emit_c_abi(&cg, err_buf, err_cap);
    LLVMDisposeBuilder(cg.builder);
    LLVMDisposeTargetData(td);
    LLVMDisposeTargetMachine(tm);
    arena_free(&local_arena);
    if (!ok) {
        LLVMDisposeModule(mod);
        return NULL;
    }
    return mod;
}

static LLVMValueRef extract_incoming_field(LLVMBuilderRef b, LLVMBasicBlockRef inc_bb,
                                           LLVMValueRef val, unsigned idx, int *ok) {
    LLVMValueRef cur = val;
    for (int depth = 0; depth < 8; ++depth) {
        if (LLVMIsConstant(cur)) {
            LLVMValueRef elem = LLVMGetAggregateElement(cur, idx);
            if (elem) return elem;
            break;
        }
        if (LLVMIsAInsertValueInst(cur) && LLVMGetNumIndices(cur) == 1) {
            const unsigned *inds = LLVMGetIndices(cur);
            if (inds[0] == idx) return LLVMGetOperand(cur, 1);
            cur = LLVMGetOperand(cur, 0);
            continue;
        }
        break;
    }
    LLVMValueRef term = LLVMGetBasicBlockTerminator(inc_bb);
    if (!term) { *ok = 0; return NULL; }
    LLVMPositionBuilderBefore(b, term);
    return LLVMBuildExtractValue(b, val, idx, idx == 0 ? "opt_f0" : "opt_f1");
}

static int wky_llvm_scalarize_option_phis(LLVMModuleRef mod) {
    int total_changed = 0;
    LLVMBuilderRef b = LLVMCreateBuilderInContext(LLVMGetModuleContext(mod));
    for (int pass = 0; pass < 4; ++pass) {
        int changed = 0;
        for (LLVMValueRef fn = LLVMGetFirstFunction(mod); fn; fn = LLVMGetNextFunction(fn)) {
            if (!LLVMCountBasicBlocks(fn)) continue;
            for (LLVMBasicBlockRef bb = LLVMGetFirstBasicBlock(fn); bb; bb = LLVMGetNextBasicBlock(bb)) {
                for (LLVMValueRef inst = LLVMGetFirstInstruction(bb); inst; ) {
                    LLVMValueRef next = LLVMGetNextInstruction(inst);
                    if (!LLVMIsAPHINode(inst)) break;
                    LLVMTypeRef ty = LLVMTypeOf(inst);
                    if (LLVMGetTypeKind(ty) != LLVMStructTypeKind ||
                        LLVMIsOpaqueStruct(ty) ||
                        LLVMIsPackedStruct(ty) ||
                        LLVMCountStructElementTypes(ty) != 2) {
                        inst = next;
                        continue;
                    }
                    unsigned n_inc = LLVMCountIncoming(inst);
                    if (n_inc == 0) { inst = next; continue; }
                    LLVMTypeRef f0_ty = LLVMStructGetTypeAtIndex(ty, 0);
                    LLVMTypeRef f1_ty = LLVMStructGetTypeAtIndex(ty, 1);
                    if (LLVMGetTypeKind(f0_ty) == LLVMVoidTypeKind ||
                        LLVMGetTypeKind(f1_ty) == LLVMVoidTypeKind) {
                        inst = next;
                        continue;
                    }
                    int all_ev = 1;
                    int has_f0 = 0, has_f1 = 0;
                    for (LLVMUseRef u = LLVMGetFirstUse(inst); u; u = LLVMGetNextUse(u)) {
                        LLVMValueRef user = LLVMGetUser(u);
                        if (!LLVMIsAExtractValueInst(user) || LLVMGetNumIndices(user) != 1) {
                            all_ev = 0;
                            break;
                        }
                        const unsigned *inds = LLVMGetIndices(user);
                        if (inds[0] == 0) has_f0 = 1;
                        else if (inds[0] == 1) has_f1 = 1;
                        else { all_ev = 0; break; }
                    }
                    if (!all_ev) { inst = next; continue; }
                    if (!has_f0 && !has_f1) {
                        LLVMInstructionEraseFromParent(inst);
                        changed = 1;
                        inst = next;
                        continue;
                    }
                    int ok = 1;
                    LLVMValueRef *v0 = has_f0 ? (LLVMValueRef *)malloc(sizeof(LLVMValueRef) * n_inc) : NULL;
                    LLVMValueRef *v1 = has_f1 ? (LLVMValueRef *)malloc(sizeof(LLVMValueRef) * n_inc) : NULL;
                    LLVMBasicBlockRef *bbs = (LLVMBasicBlockRef *)malloc(sizeof(LLVMBasicBlockRef) * n_inc);
                    if ((has_f0 && !v0) || (has_f1 && !v1) || !bbs) {
                        free(v0); free(v1); free(bbs);
                        continue;
                    }
                    for (unsigned k = 0; k < n_inc && ok; ++k) {
                        bbs[k] = LLVMGetIncomingBlock(inst, k);
                        LLVMValueRef iv = LLVMGetIncomingValue(inst, k);
                        if (!bbs[k] || !LLVMGetBasicBlockTerminator(bbs[k])) { ok = 0; break; }
                        if (has_f0) v0[k] = extract_incoming_field(b, bbs[k], iv, 0, &ok);
                        if (has_f1 && ok) v1[k] = extract_incoming_field(b, bbs[k], iv, 1, &ok);
                    }
                    if (!ok) {
                        free(v0); free(v1); free(bbs);
                        inst = next;
                        continue;
                    }
                    LLVMPositionBuilderBefore(b, inst);
                    LLVMValueRef p0 = has_f0 ? LLVMBuildPhi(b, f0_ty, "opt_phi0") : NULL;
                    LLVMValueRef p1 = has_f1 ? LLVMBuildPhi(b, f1_ty, "opt_phi1") : NULL;
                    if (p0) LLVMAddIncoming(p0, v0, bbs, n_inc);
                    if (p1) LLVMAddIncoming(p1, v1, bbs, n_inc);
                    free(v0); free(v1); free(bbs);
                    for (LLVMUseRef u = LLVMGetFirstUse(inst); u; ) {
                        LLVMValueRef user = LLVMGetUser(u);
                        LLVMUseRef unext = LLVMGetNextUse(u);
                        const unsigned *inds = LLVMGetIndices(user);
                        LLVMReplaceAllUsesWith(user, inds[0] == 0 ? p0 : p1);
                        LLVMInstructionEraseFromParent(user);
                        u = unext;
                    }
                    LLVMInstructionEraseFromParent(inst);
                    changed = 1;
                    total_changed = 1;
                    inst = next;
                }
            }
        }
        if (!changed) break;
    }
    LLVMDisposeBuilder(b);
    return total_changed;
}

static int is_wide_int_vec(LLVMTypeRef ty) {
    if (!ty || LLVMGetTypeKind(ty) != LLVMVectorTypeKind) return 0;
    LLVMTypeRef et = LLVMGetElementType(ty);
    if (!et || LLVMGetTypeKind(et) != LLVMIntegerTypeKind || LLVMGetIntTypeWidth(et) <= 64u)
        return 0;
    unsigned lanes = LLVMGetVectorSize(ty);
    return lanes >= 2u && lanes <= 16u;
}

static LLVMValueRef extract_vec_lane(LLVMBuilderRef b, LLVMBasicBlockRef inc_bb,
                                     LLVMValueRef val, unsigned lane, LLVMTypeRef i32_ty,
                                     LLVMValueRef self_phi, LLVMValueRef self_lane_phi,
                                     int *ok) {
    if (val == self_phi) return self_lane_phi;
    LLVMValueRef idx_c = LLVMConstInt(i32_ty, lane, 0);
    LLVMValueRef cur = val;
    for (int depth = 0; depth < 8; ++depth) {
        if (LLVMIsConstant(cur)) {
            return LLVMConstExtractElement(cur, idx_c);
        }
        if (LLVMIsAInsertElementInst(cur)) {
            LLVMValueRef ins_idx = LLVMGetOperand(cur, 2);
            if (LLVMIsAConstantInt(ins_idx)) {
                if ((unsigned)LLVMConstIntGetZExtValue(ins_idx) == lane)
                    return LLVMGetOperand(cur, 1);
                cur = LLVMGetOperand(cur, 0);
                continue;
            }
        }
        break;
    }
    LLVMValueRef term = LLVMGetBasicBlockTerminator(inc_bb);
    if (!term || val == term) { *ok = 0; return NULL; }
    LLVMPositionBuilderBefore(b, term);
    return LLVMBuildExtractElement(b, val, idx_c, "wvl");
}

/* Scalarize <N x i128> PHIs and integer vector reductions while leaving memory
 * load/store vectors and all <=64-bit / float SIMD vectors intact. Neither ARM64
 * NEON nor x86-64 SSE/AVX2/AVX-512 has native 128-bit vector integer ALU ops;
 * exposing scalar i128 lanes unlocks LLVM SCEV closed-form folding,
 * IndVarSimplify, and optimal add/adc scheduling. */
static int wky_llvm_scalarize_i128_vectors(LLVMModuleRef mod) {
    int total_changed = 0;
    LLVMContextRef ctx = LLVMGetModuleContext(mod);
    LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx);
    LLVMBuilderRef b = LLVMCreateBuilderInContext(ctx);

    for (LLVMValueRef fn = LLVMGetFirstFunction(mod); fn; fn = LLVMGetNextFunction(fn)) {
        if (!LLVMCountBasicBlocks(fn)) continue;

        /* Phase 1: split <N x i128> PHIs into N scalar i128 PHIs. */
        size_t phi_cap = 16, phi_cnt = 0;
        LLVMValueRef *phis = malloc(phi_cap * sizeof(*phis));
        if (!phis) continue;
        for (LLVMBasicBlockRef bb = LLVMGetFirstBasicBlock(fn); bb; bb = LLVMGetNextBasicBlock(bb)) {
            for (LLVMValueRef inst = LLVMGetFirstInstruction(bb); inst; inst = LLVMGetNextInstruction(inst)) {
                if (!LLVMIsAPHINode(inst)) break;
                if (is_wide_int_vec(LLVMTypeOf(inst)) && LLVMCountIncoming(inst) > 0) {
                    if (phi_cnt == phi_cap) {
                        size_t nc = phi_cap * 2;
                        LLVMValueRef *np = realloc(phis, nc * sizeof(*np));
                        if (!np) break;
                        phis = np; phi_cap = nc;
                    }
                    phis[phi_cnt++] = inst;
                }
            }
        }
        for (size_t pi = 0; pi < phi_cnt; ++pi) {
            LLVMValueRef phi = phis[pi];
            LLVMBasicBlockRef bb = LLVMGetInstructionParent(phi);
            LLVMValueRef first_non_phi = LLVMGetFirstInstruction(bb);
            while (first_non_phi && LLVMIsAPHINode(first_non_phi))
                first_non_phi = LLVMGetNextInstruction(first_non_phi);
            if (!first_non_phi || LLVMIsALandingPadInst(first_non_phi) || LLVMIsACatchSwitchInst(first_non_phi))
                continue;
            LLVMTypeRef vty = LLVMTypeOf(phi);
            LLVMTypeRef ety = LLVMGetElementType(vty);
            unsigned lanes = LLVMGetVectorSize(vty);
            unsigned n_inc = LLVMCountIncoming(phi);
            int safe = 1;
            for (unsigned i = 0; i < n_inc; ++i) {
                LLVMBasicBlockRef inc_bb = LLVMGetIncomingBlock(phi, i);
                LLVMValueRef inc_v = LLVMGetIncomingValue(phi, i);
                LLVMValueRef term = LLVMGetBasicBlockTerminator(inc_bb);
                if (!term || (inc_v != phi && inc_v == term)) { safe = 0; break; }
            }
            if (!safe) continue;

            LLVMValueRef lane_phis[16] = {0};
            LLVMValueRef inc_vals[16][64];
            LLVMValueRef *dyn_inc = NULL;
            if (n_inc > 64) {
                dyn_inc = malloc((size_t)lanes * n_inc * sizeof(*dyn_inc));
                if (!dyn_inc) continue;
            }
            int ok = 1;
            for (unsigned k = 0; k < lanes && ok; ++k) {
                LLVMPositionBuilderBefore(b, phi);
                lane_phis[k] = LLVMBuildPhi(b, ety, "wvp");
                for (unsigned i = 0; i < n_inc && ok; ++i) {
                    LLVMValueRef ev = extract_vec_lane(
                        b, LLVMGetIncomingBlock(phi, i), LLVMGetIncomingValue(phi, i),
                        k, i32_ty, phi, lane_phis[k], &ok);
                    if (dyn_inc) dyn_inc[(size_t)k * n_inc + i] = ev;
                    else inc_vals[k][i] = ev;
                }
            }
            if (!ok) {
                for (unsigned k = 0; k < lanes; ++k)
                    if (lane_phis[k]) LLVMInstructionEraseFromParent(lane_phis[k]);
                free(dyn_inc);
                continue;
            }
            for (unsigned k = 0; k < lanes; ++k) {
                for (unsigned i = 0; i < n_inc; ++i) {
                    LLVMValueRef ev = dyn_inc ? dyn_inc[(size_t)k * n_inc + i] : inc_vals[k][i];
                    LLVMBasicBlockRef inc_bb = LLVMGetIncomingBlock(phi, i);
                    LLVMAddIncoming(lane_phis[k], &ev, &inc_bb, 1);
                }
            }
            free(dyn_inc);
            LLVMPositionBuilderBefore(b, first_non_phi);
            LLVMValueRef rebuilt = LLVMGetPoison(vty);
            for (unsigned k = 0; k < lanes; ++k) {
                rebuilt = LLVMBuildInsertElement(b, rebuilt, lane_phis[k],
                                                 LLVMConstInt(i32_ty, k, 0), "wvr");
            }
            LLVMReplaceAllUsesWith(phi, rebuilt);
            LLVMInstructionEraseFromParent(phi);
            total_changed = 1;
        }
        free(phis);

        /* Phase 1b: scalarize lane-wise <N x i128> ALU, select, and shufflevector ops
         * (leaving vector load/store intact). Without this, InstCombine folds
         * extractelement(add <N x i128> rebuilt_a, rebuilt_b) back into vector PHIs
         * before IndVarSimplify/SCEV can analyze the scalar lanes. */
        size_t alu_cap = 32, alu_cnt = 0;
        LLVMValueRef *alus = malloc(alu_cap * sizeof(*alus));
        if (alus) {
            for (LLVMBasicBlockRef bb = LLVMGetFirstBasicBlock(fn); bb; bb = LLVMGetNextBasicBlock(bb)) {
                for (LLVMValueRef inst = LLVMGetFirstInstruction(bb); inst; inst = LLVMGetNextInstruction(inst)) {
                    if (!is_wide_int_vec(LLVMTypeOf(inst))) continue;
                    LLVMOpcode op = LLVMGetInstructionOpcode(inst);
                    int match = (op == LLVMAdd || op == LLVMSub || op == LLVMMul ||
                                 op == LLVMAnd || op == LLVMOr  || op == LLVMXor ||
                                 op == LLVMShl || op == LLVMLShr || op == LLVMAShr ||
                                 op == LLVMUDiv || op == LLVMSDiv || op == LLVMURem || op == LLVMSRem ||
                                 op == LLVMSelect || op == LLVMShuffleVector);
                    if (match) {
                        if (alu_cnt == alu_cap) {
                            size_t nc = alu_cap * 2;
                            LLVMValueRef *na = realloc(alus, nc * sizeof(*na));
                            if (!na) break;
                            alus = na; alu_cap = nc;
                        }
                        alus[alu_cnt++] = inst;
                    }
                }
            }
            for (size_t ai = 0; ai < alu_cnt; ++ai) {
                LLVMValueRef inst = alus[ai];
                LLVMOpcode op = LLVMGetInstructionOpcode(inst);
                LLVMTypeRef vty = LLVMTypeOf(inst);
                unsigned lanes = LLVMGetVectorSize(vty);
                LLVMPositionBuilderBefore(b, inst);
                LLVMValueRef rebuilt = LLVMGetPoison(vty);
                if (op == LLVMShuffleVector) {
                    LLVMValueRef v0 = LLVMGetOperand(inst, 0);
                    LLVMValueRef v1 = LLVMGetOperand(inst, 1);
                    unsigned n0 = LLVMGetVectorSize(LLVMTypeOf(v0));
                    for (unsigned k = 0; k < lanes; ++k) {
                        int mv = LLVMGetMaskValue(inst, k);
                        LLVMValueRef el;
                        if (mv == LLVMGetUndefMaskElem()) {
                            el = LLVMGetPoison(LLVMGetElementType(vty));
                        } else if ((unsigned)mv < n0) {
                            LLVMValueRef ic = LLVMConstInt(i32_ty, (unsigned)mv, 0);
                            el = LLVMIsConstant(v0) ? LLVMConstExtractElement(v0, ic)
                                                    : LLVMBuildExtractElement(b, v0, ic, "wvsl");
                        } else {
                            LLVMValueRef ic = LLVMConstInt(i32_ty, (unsigned)mv - n0, 0);
                            el = LLVMIsConstant(v1) ? LLVMConstExtractElement(v1, ic)
                                                    : LLVMBuildExtractElement(b, v1, ic, "wvsr");
                        }
                        rebuilt = LLVMBuildInsertElement(b, rebuilt, el, LLVMConstInt(i32_ty, k, 0), "wvs");
                    }
                } else if (op == LLVMSelect) {
                    LLVMValueRef m = LLVMGetOperand(inst, 0);
                    LLVMValueRef a = LLVMGetOperand(inst, 1);
                    LLVMValueRef c = LLVMGetOperand(inst, 2);
                    int m_vec = (LLVMGetTypeKind(LLVMTypeOf(m)) == LLVMVectorTypeKind);
                    for (unsigned k = 0; k < lanes; ++k) {
                        LLVMValueRef ic = LLVMConstInt(i32_ty, k, 0);
                        LLVMValueRef mk = !m_vec ? m : (LLVMIsConstant(m) ? LLVMConstExtractElement(m, ic)
                                                                          : LLVMBuildExtractElement(b, m, ic, "wvsm"));
                        LLVMValueRef ak = LLVMIsConstant(a) ? LLVMConstExtractElement(a, ic)
                                                            : LLVMBuildExtractElement(b, a, ic, "wvsa");
                        LLVMValueRef ck = LLVMIsConstant(c) ? LLVMConstExtractElement(c, ic)
                                                            : LLVMBuildExtractElement(b, c, ic, "wvsc");
                        LLVMValueRef sel = LLVMBuildSelect(b, mk, ak, ck, "wvsel");
                        rebuilt = LLVMBuildInsertElement(b, rebuilt, sel, ic, "wvs");
                    }
                } else {
                    LLVMValueRef a = LLVMGetOperand(inst, 0);
                    LLVMValueRef c = LLVMGetOperand(inst, 1);
                    int is_nuw = (op == LLVMAdd || op == LLVMSub || op == LLVMMul || op == LLVMShl) ? LLVMGetNUW(inst) : 0;
                    int is_nsw = (op == LLVMAdd || op == LLVMSub || op == LLVMMul || op == LLVMShl) ? LLVMGetNSW(inst) : 0;
                    int is_ex  = (op == LLVMLShr || op == LLVMAShr || op == LLVMUDiv || op == LLVMSDiv) ? LLVMGetExact(inst) : 0;
                    for (unsigned k = 0; k < lanes; ++k) {
                        LLVMValueRef ic = LLVMConstInt(i32_ty, k, 0);
                        LLVMValueRef ak = LLVMIsConstant(a) ? LLVMConstExtractElement(a, ic)
                                                            : LLVMBuildExtractElement(b, a, ic, "wva");
                        LLVMValueRef ck = LLVMIsConstant(c) ? LLVMConstExtractElement(c, ic)
                                                            : LLVMBuildExtractElement(b, c, ic, "wvb");
                        LLVMValueRef rk = LLVMBuildBinOp(b, op, ak, ck, "wvop");
                        if (is_nuw) LLVMSetNUW(rk, 1);
                        if (is_nsw) LLVMSetNSW(rk, 1);
                        if (is_ex)  LLVMSetExact(rk, 1);
                        rebuilt = LLVMBuildInsertElement(b, rebuilt, rk, ic, "wvr");
                    }
                }
                LLVMReplaceAllUsesWith(inst, rebuilt);
                LLVMInstructionEraseFromParent(inst);
                total_changed = 1;
            }
            free(alus);
        }

        /* Phase 2: expand llvm.vector.reduce.{add,and,or,xor,smin,smax,umin,umax}.vNi128. */
        size_t red_cap = 8, red_cnt = 0;
        LLVMValueRef *reds = malloc(red_cap * sizeof(*reds));
        if (!reds) continue;
        for (LLVMBasicBlockRef bb = LLVMGetFirstBasicBlock(fn); bb; bb = LLVMGetNextBasicBlock(bb)) {
            for (LLVMValueRef inst = LLVMGetFirstInstruction(bb); inst; inst = LLVMGetNextInstruction(inst)) {
                if (!LLVMIsACallInst(inst) || LLVMGetNumArgOperands(inst) != 1) continue;
                LLVMValueRef callee = LLVMGetCalledValue(inst);
                const char *nm = callee ? LLVMGetValueName(callee) : NULL;
                if (!nm || strncmp(nm, "llvm.vector.reduce.", 19) != 0) continue;
                if (!is_wide_int_vec(LLVMTypeOf(LLVMGetOperand(inst, 0)))) continue;
                const char *op = nm + 19;
                if (!strncmp(op, "add.", 4) || !strncmp(op, "and.", 4) ||
                    !strncmp(op, "or.", 3)  || !strncmp(op, "xor.", 4) ||
                    !strncmp(op, "smin.", 5) || !strncmp(op, "smax.", 5) ||
                    !strncmp(op, "umin.", 5) || !strncmp(op, "umax.", 5)) {
                    if (red_cnt == red_cap) {
                        size_t nc = red_cap * 2;
                        LLVMValueRef *nr = realloc(reds, nc * sizeof(*nr));
                        if (!nr) break;
                        reds = nr; red_cap = nc;
                    }
                    reds[red_cnt++] = inst;
                }
            }
        }
        for (size_t ri = 0; ri < red_cnt; ++ri) {
            LLVMValueRef call = reds[ri];
            LLVMValueRef vec = LLVMGetOperand(call, 0);
            LLVMTypeRef vty = LLVMTypeOf(vec);
            unsigned lanes = LLVMGetVectorSize(vty);
            if (lanes == 0 || lanes > 16) continue;
            const char *op = LLVMGetValueName(LLVMGetCalledValue(call)) + 19;
            LLVMPositionBuilderBefore(b, call);
            LLVMValueRef vals[16];
            for (unsigned k = 0; k < lanes; ++k)
                vals[k] = LLVMBuildExtractElement(b, vec, LLVMConstInt(i32_ty, k, 0), "wvre");
            LLVMValueRef acc = vals[0];
            for (unsigned k = 1; k < lanes; ++k) {
                if (!strncmp(op, "add.", 4)) acc = LLVMBuildAdd(b, acc, vals[k], "wvra");
                else if (!strncmp(op, "and.", 4)) acc = LLVMBuildAnd(b, acc, vals[k], "wvrand");
                else if (!strncmp(op, "or.", 3)) acc = LLVMBuildOr(b, acc, vals[k], "wvror");
                else if (!strncmp(op, "xor.", 4)) acc = LLVMBuildXor(b, acc, vals[k], "wvrxor");
                else {
                    LLVMIntPredicate p = !strncmp(op, "smin.", 5) ? LLVMIntSLT
                                       : !strncmp(op, "smax.", 5) ? LLVMIntSGT
                                       : !strncmp(op, "umin.", 5) ? LLVMIntULT : LLVMIntUGT;
                    LLVMValueRef c = LLVMBuildICmp(b, p, vals[k], acc, "wvrc");
                    acc = LLVMBuildSelect(b, c, vals[k], acc, "wvrs");
                }
            }
            LLVMReplaceAllUsesWith(call, acc);
            LLVMInstructionEraseFromParent(call);
            total_changed = 1;
        }
        free(reds);
    }
    LLVMDisposeBuilder(b);
    return total_changed;
}

/* Give ELF linkers a unit of garbage collection per function. A local
 * call can be relocated against the section instead of the symbol, so
 * keep the name recoverable by the post-link assembly checks. */
static int emit_object(LLVMTargetMachineRef tm, LLVMModuleRef mod,
                       const char *path, char **error) {
    if (strstr(LLVMGetTarget(mod), "linux")) {
        for (LLVMValueRef fn = LLVMGetFirstFunction(mod); fn; fn = LLVMGetNextFunction(fn)) {
            const char *section = LLVMGetSection(fn);
            if (LLVMIsDeclaration(fn) || (section && *section)) continue;
            size_t len;
            const char *name = LLVMGetValueName2(fn, &len);
            if (!len) continue;
            char *buf = malloc(sizeof(".text.wky.") + len);
            if (!buf) {
                *error = LLVMCreateMessage("out of memory assigning ELF function sections");
                return 1;
            }
            memcpy(buf, ".text.wky.", sizeof(".text.wky.") - 1);
            memcpy(buf + sizeof(".text.wky.") - 1, name, len + 1);
            LLVMSetSection(fn, buf);
            free(buf);
        }
    }
    return LLVMTargetMachineEmitToFile(tm, mod, (char *)path, LLVMObjectFile, error);
}

int wky_mir_optimize_and_emit(LLVMModuleRef mod, int opt_level,
                              const char *ir_path, const char *obj_path,
                              char *err_buf, size_t err_cap) {
    LLVMInitializeNativeTarget();
    LLVMInitializeNativeAsmPrinter();
    LLVMInitializeNativeAsmParser();
    const char *triple = LLVMGetTarget(mod);
    LLVMTargetRef target = NULL;
    char *target_err = NULL;
    if (LLVMGetTargetFromTriple(triple, &target, &target_err)) {
        set_err(err_buf, err_cap, target_err);
        LLVMDisposeMessage(target_err);
        return 0;
    }
    LLVMCodeGenOptLevel cg_opt = opt_level <= 0 ? LLVMCodeGenLevelNone :
                                 opt_level == 1 ? LLVMCodeGenLevelLess :
                                 opt_level == 2 ? LLVMCodeGenLevelDefault : LLVMCodeGenLevelAggressive;
    char feat_buf[256];
    snprintf(feat_buf, sizeof(feat_buf), "%s", wky_llvm_features_for_simd(triple, wky_get_simd_target_feature()));
    if (llvm_module_uses_atomic128(mod) && triple &&
        (!strncmp(triple, "x86_64", 6) || !strncmp(triple, "amd64", 5)))
        append_feature_if_missing(feat_buf, sizeof(feat_buf), "+cx16");
    LLVMTargetMachineRef tm = LLVMCreateTargetMachine(
        target, triple, "generic", feat_buf,
        cg_opt, LLVMRelocPIC, LLVMCodeModelDefault);
    if (opt_level > 0 && !getenv("STILL_NO_OPT")) {
        LLVMPassBuilderOptionsRef opts = LLVMCreatePassBuilderOptions();
        LLVMErrorRef err = NULL;
        if (opt_level >= 2) {
            err = LLVMRunPasses(mod, "default<O2>", tm, opts);
            if (!err) {
                int chg = wky_llvm_scalarize_option_phis(mod);
                chg |= wky_llvm_scalarize_i128_vectors(mod);
                if (chg) {
                    const char *pipe2 = opt_level == 2
                        ? "function(jump-threading,simplifycfg,instcombine<no-verify-fixpoint>,loop-simplify,lcssa),default<O2>"
                        : "function(jump-threading,simplifycfg,instcombine<no-verify-fixpoint>,loop-simplify,lcssa),default<O3>";
                    err = LLVMRunPasses(mod, pipe2, tm, opts);
                }
            }
        } else {
            err = LLVMRunPasses(mod, "default<O1>", tm, opts);
        }
        LLVMDisposePassBuilderOptions(opts);
        if (err) {
            char *msg = LLVMGetErrorMessage(err);
            set_err(err_buf, err_cap, msg);
            LLVMDisposeErrorMessage(msg);
            LLVMDisposeTargetMachine(tm);
            return 0;
        }
    }
    if (ir_path) {
        char *io_err = NULL;
        if (LLVMPrintModuleToFile(mod, ir_path, &io_err)) {
            set_err(err_buf, err_cap, io_err);
            LLVMDisposeMessage(io_err);
            LLVMDisposeTargetMachine(tm);
            return 0;
        }
    }
    if (obj_path) {
        char *emit_err = NULL;
        if (emit_object(tm, mod, obj_path, &emit_err)) {
            set_err(err_buf, err_cap, emit_err);
            LLVMDisposeMessage(emit_err);
            LLVMDisposeTargetMachine(tm);
            return 0;
        }
    }
    LLVMDisposeTargetMachine(tm);
    return 1;
}

static char *resolve_target_cpu_and_features(const char *triple, const char *req_cpu,
                                               const char *simd_feat, int need_cx16,
                                               char *feat_out, size_t feat_cap,
                                               int *need_free_cpu) {
    *need_free_cpu = 0;
    const char *sfeat = wky_llvm_features_for_simd(triple, simd_feat);
    int is_x86 = triple && (!strncmp(triple, "x86_64", 6) || !strncmp(triple, "amd64", 5));
    if (req_cpu && !strcmp(req_cpu, "native")) {
        char *hcpu = LLVMGetHostCPUName();
        char *hfeat = LLVMGetHostCPUFeatures();
        snprintf(feat_out, feat_cap, "%s%s%s",
                 hfeat ? hfeat : "",
                 (hfeat && *hfeat && sfeat && *sfeat) ? "," : "",
                 sfeat ? sfeat : "");
        if (need_cx16 && is_x86) append_feature_if_missing(feat_out, feat_cap, "+cx16");
        if (hfeat) LLVMDisposeMessage(hfeat);
        if (hcpu && *hcpu) {
            *need_free_cpu = 1;
            return hcpu;
        }
        if (hcpu) LLVMDisposeMessage(hcpu);
    }
    snprintf(feat_out, feat_cap, "%s", sfeat ? sfeat : "");
    if (need_cx16 && is_x86) append_feature_if_missing(feat_out, feat_cap, "+cx16");
    return (char *)((req_cpu && *req_cpu && strcmp(req_cpu, "native") != 0) ? req_cpu : "generic");
}

int wky_mir_emit_all(const MirModule *m, const WkyEmitOpts *opts,
                     char *target_out, size_t target_cap,
                     char *err_buf, size_t err_cap) {
    LLVMInitializeNativeTarget();
    LLVMInitializeNativeAsmPrinter();
    LLVMInitializeNativeAsmParser();
    char *triple = resolve_native_triple((opts && opts->target_triple) ? opts->target_triple : NULL, err_buf, err_cap);
    if (!triple) return 0;
    LLVMTargetRef target = NULL;
    char *target_err = NULL;
    if (LLVMGetTargetFromTriple(triple, &target, &target_err)) {
        set_err(err_buf, err_cap, target_err);
        LLVMDisposeMessage(target_err);
        free(triple);
        return 0;
    }
    int opt_level = opts ? opts->opt_level : 2;
    LLVMCodeGenOptLevel cg_opt = opt_level <= 0 ? LLVMCodeGenLevelNone :
                                 opt_level == 1 ? LLVMCodeGenLevelLess :
                                 opt_level == 2 ? LLVMCodeGenLevelDefault : LLVMCodeGenLevelAggressive;
    char cpu_feats[2048] = "";
    int free_cpu = 0;
    char *cpu_name = resolve_target_cpu_and_features(triple, opts ? opts->target_cpu : NULL,
                                                     m->target_simd_feature, module_uses_atomic128(m),
                                                     cpu_feats, sizeof(cpu_feats), &free_cpu);
    LLVMTargetMachineRef tm = LLVMCreateTargetMachine(
        target, triple, cpu_name, cpu_feats,
        cg_opt, LLVMRelocPIC, LLVMCodeModelDefault);
    if (free_cpu) LLVMDisposeMessage(cpu_name);
    LLVMTargetDataRef td = LLVMCreateTargetDataLayout(tm);
    LLVMContextRef ctx = LLVMContextCreate();
    LLVMModuleRef mod = LLVMModuleCreateWithNameInContext(m->name ? m->name : "wky_mir", ctx);
    LLVMSetTarget(mod, triple);
    LLVMSetModuleDataLayout(mod, td);
    if (target_out && target_cap) snprintf(target_out, target_cap, "%s", triple);
    free(triple);

    Arena local_arena;
    arena_init(&local_arena, 65536);
    MirCodegen cg = {
        .arena = &local_arena, .mir = m, .opts = opts, .ctx = ctx, .mod = mod,
        .builder = LLVMCreateBuilderInContext(ctx), .target_data = td,
        .ptr_ty = LLVMPointerTypeInContext(ctx, 0),
        .i1_ty = LLVMInt1TypeInContext(ctx), .i8_ty = LLVMInt8TypeInContext(ctx),
        .i32_ty = LLVMInt32TypeInContext(ctx), .i64_ty = LLVMInt64TypeInContext(ctx)
    };

    int ok = lower_module_into_cg(&cg, err_buf, err_cap);
    if (ok && opts && opts->check_only) goto cleanup;

    if (ok) ok = wky_mir_emit_c_abi(&cg, err_buf, err_cap);
    if (ok) ok = link_native_bitcode_files(&cg, err_buf, err_cap);
    if (ok) ok = link_embedded_kama_u64_runtime(&cg, opt_level, err_buf, err_cap);
    if (!ok) goto cleanup;

    MirOptSnapshot *report_before = wky_mir_report_snapshot(&cg);
    char pipeline[256] = "";
    if (!getenv("STILL_NO_OPT")) {
        if (opts && opts->pgo_gen) strcat(pipeline, "pgo-instr-gen,instrprof,");
        else if (opts && opts->pgo_use) {
            char pgo_opt[1024];
            snprintf(pgo_opt, sizeof(pgo_opt), "-pgo-test-profile-file=%s", opts->pgo_use);
            const char *pgo_argv[] = { "still", pgo_opt };
            LLVMParseCommandLineOptions(2, pgo_argv, "");
            strcat(pipeline, "pgo-instr-use,");
        }
        if (opt_level >= 2 && !m->draft_mode) {
            LLVMPassBuilderOptionsRef pre_opts = LLVMCreatePassBuilderOptions();
            LLVMErrorRef pre_err = LLVMRunPasses(mod, "default<O2>,function(loop-simplify,lcssa)", tm, pre_opts);
            LLVMDisposePassBuilderOptions(pre_opts);
            if (pre_err) {
                char *msg = LLVMGetErrorMessage(pre_err);
                set_err(err_buf, err_cap, msg);
                LLVMDisposeErrorMessage(msg);
                ok = 0;
                goto cleanup;
            }
            int chg = wky_llvm_scalarize_option_phis(mod);
            chg |= wky_llvm_scalarize_i128_vectors(mod);
            if (chg) {
                LLVMPassBuilderOptionsRef sp_opts = LLVMCreatePassBuilderOptions();
                LLVMErrorRef sp_err = LLVMRunPasses(mod, "function(jump-threading,simplifycfg,instcombine<no-verify-fixpoint>,loop-simplify,lcssa)", tm, sp_opts);
                LLVMDisposePassBuilderOptions(sp_opts);
                if (sp_err) {
                    char *msg = LLVMGetErrorMessage(sp_err);
                    set_err(err_buf, err_cap, msg);
                    LLVMDisposeErrorMessage(msg);
                    ok = 0;
                    goto cleanup;
                }
            }
            int periodic_unroll = wky_llvm_loop_version_module(mod);
            if (periodic_unroll) strcat(pipeline, "function(loop-unroll),");
            if (opt_level == 2) strcat(pipeline, "default<O2>");
            else strcat(pipeline, "default<O3>");
        } else if (opt_level == 1) {
            strcat(pipeline, "default<O1>");
        } else {
            int has_inline = 0;
            for (const MirFunc *mf = m->funcs; mf; mf = mf->next) {
                if (!mf->is_extern && mf->is_inline) { has_inline = 1; break; }
            }
            if (has_inline)
                strcat(pipeline, *pipeline ? ",always-inline" : "always-inline");
        }
        if (opts && (opts->enable_lto || opt_level >= 3)) {
            char lbuf[32];
            snprintf(lbuf, sizeof(lbuf), "%slto<O%d>", *pipeline ? "," : "", opt_level > 0 ? opt_level : 2);
            strcat(pipeline, lbuf);
        }
        if (*pipeline) {
            LLVMPassBuilderOptionsRef popts = LLVMCreatePassBuilderOptions();
            LLVMErrorRef perr = LLVMRunPasses(mod, pipeline, tm, popts);
            LLVMDisposePassBuilderOptions(popts);
            if (perr) {
                char *msg = LLVMGetErrorMessage(perr);
                set_err(err_buf, err_cap, msg);
                LLVMDisposeErrorMessage(msg);
                ok = 0;
                goto cleanup;
            }
        }
    }

    if (opts && opts->opt_report_path) {
        if (!wky_mir_report_write(&cg, report_before,
                                  *pipeline ? pipeline : (getenv("STILL_NO_OPT") ? "disabled by STILL_NO_OPT" : "O0"),
                                  err_buf, err_cap)) {
            ok = 0;
            goto cleanup;
        }
    }
    if (opts && opts->c_header_path) {
        if (!wky_mir_emit_c_header(&cg, opts->c_header_path, err_buf, err_cap)) {
            ok = 0;
            goto cleanup;
        }
    }
    if (opts && opts->interface_path) {
        if (!wky_mir_emit_interface(&cg, opts->interface_path, err_buf, err_cap)) {
            ok = 0;
            goto cleanup;
        }
    }
    if (opts && (opts->bc_path || opts->emit_hash)) {
        LLVMMemoryBufferRef mb = LLVMWriteBitcodeToMemoryBuffer(mod);
        if (!mb) {
            set_err(err_buf, err_cap, "error serializing bitcode");
            ok = 0;
            goto cleanup;
        }
        const char *bdata = LLVMGetBufferStart(mb);
        size_t blen = LLVMGetBufferSize(mb);
        if (opts->bc_path) {
            FILE *bf = fopen(opts->bc_path, "wb");
            if (!bf || (blen && fwrite(bdata, 1, blen, bf) != blen) || fclose(bf) != 0) {
                if (bf) fclose(bf);
                LLVMDisposeMemoryBuffer(mb);
                set_err(err_buf, err_cap, "error writing bitcode");
                ok = 0;
                goto cleanup;
            }
        }
        if (opts->emit_hash) {
            char hex[65];
            still_sha256_hex((const unsigned char *)bdata, blen, hex);
            printf("hash: %s\n", hex);
        }
        LLVMDisposeMemoryBuffer(mb);
    }
    if (opts && opts->ir_path) {
        char *io_err = NULL;
        if (LLVMPrintModuleToFile(mod, opts->ir_path, &io_err)) {
            char msg[512];
            snprintf(msg, sizeof(msg), "error writing IR '%s': %s", opts->ir_path, io_err ? io_err : "I/O error");
            set_err(err_buf, err_cap, msg);
            LLVMDisposeMessage(io_err);
            ok = 0;
            goto cleanup;
        }
    }
    if (opts && opts->obj_path) {
        char *eerr = NULL;
        if (emit_object(tm, mod, opts->obj_path, &eerr)) {
            char msg[512];
            snprintf(msg, sizeof(msg), "error writing object '%s': %s", opts->obj_path, eerr ? eerr : "I/O error");
            set_err(err_buf, err_cap, msg);
            LLVMDisposeMessage(eerr);
            ok = 0;
            goto cleanup;
        }
    }

cleanup:
    LLVMDisposeBuilder(cg.builder);
    LLVMDisposeTargetData(td);
    LLVMDisposeTargetMachine(tm);
    LLVMDisposeModule(mod);
    LLVMContextDispose(ctx);
    arena_free(&local_arena);
    return ok;
}
