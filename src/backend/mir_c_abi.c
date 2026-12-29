#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#include "backend/mir_backend_internal.h"
#include <errno.h>
#include <inttypes.h>
#include <llvm-c/BitReader.h>
#include <llvm-c/Linker.h>
#include <spawn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

extern char **environ;

typedef struct CRec {
    const MirStruct *ms;
    unsigned id;
    int writing;
    struct CRec *next;
} CRec;

typedef struct CCb {
    const MirType *type;
    uint64_t id;
    struct CCb *next;
} CCb;

typedef struct CAdapt {
    const MirFunc *fn;
    LLVMValueRef ll_fn;
    const char *transport;
    const char *export_sym;
    int is_cb_export;
    unsigned id;
    struct CAdapt *next;
} CAdapt;

typedef struct {
    MirCodegen *cg;
    FILE *out;
    CRec *recs;
    unsigned rec_count;
    CCb *cbs;
    int public_header;
} COut;

static uint64_t fnv1a_type(uint64_t h, const MirType *t) {
    if (!t) return (h ^ 0xffu) * UINT64_C(1099511628211);
    h = (h ^ (uint64_t)t->kind) * UINT64_C(1099511628211);
    if (t->name) {
        for (const unsigned char *p = (const unsigned char *)t->name; *p; ++p)
            h = (h ^ *p) * UINT64_C(1099511628211);
    }
    if (t->kind == MIR_TY_ARRAY) h = (h ^ t->array_len) * UINT64_C(1099511628211);
    if (t->inner) h = fnv1a_type(h, t->inner);
    if (t->kind == MIR_TY_CALLBACK) {
        h = fnv1a_type(h, t->cb_ret);
        for (uint32_t i = 0; i < t->cb_param_count; ++i)
            h = fnv1a_type(h, t->cb_params[i].type);
    }
    return h;
}

static uint64_t cb_type_id(const MirType *t) {
    return fnv1a_type(UINT64_C(14695981039346656037), t);
}

static int is_cb_direct(const MirType *t, int allow_void) {
    if (!t) return allow_void;
    switch (t->kind) {
    case MIR_TY_VOID: return allow_void;
    case MIR_TY_I32: case MIR_TY_U32: case MIR_TY_I64: case MIR_TY_U64:
    case MIR_TY_I128: case MIR_TY_U128:
    case MIR_TY_F32: case MIR_TY_F64:
    case MIR_TY_RAW_PTR: case MIR_TY_CALLBACK:
        return 1;
    default:
        return 0;
    }
}

int wky_mir_cb_needs_adapter(MirCodegen *cg, const MirType *cb_ty) {
    (void)cg;
    if (!cb_ty || cb_ty->kind != MIR_TY_CALLBACK) return 0;
    if (!is_cb_direct(cb_ty->cb_ret, 1)) return 1;
    for (uint32_t i = 0; i < cb_ty->cb_param_count; ++i)
        if (!is_cb_direct(cb_ty->cb_params[i].type, 0)) return 1;
    return 0;
}

static MirAdaptedCb *register_adapted_cb(MirCodegen *cg, const MirType *cb_ty) {
    uint64_t id = cb_type_id(cb_ty);
    for (MirAdaptedCb *e = cg->adapted_cbs; e; e = e->next)
        if (e->id == id && mir_types_equal(e->type, cb_ty)) return e;
    char hname[64], tname[64];
    snprintf(hname, sizeof(hname), "__wky_c_cb_call_%016" PRIx64, id);
    snprintf(tname, sizeof(tname), "__wky_c_cb_tramp_%016" PRIx64, id);
    MirAdaptedCb *e = arena_alloc(cg->arena, sizeof(*e));
    memset(e, 0, sizeof(*e));
    e->type = cb_ty;
    e->id = id;
    e->helper_name = arena_strdup(cg->arena, hname);
    e->tramp_name = arena_strdup(cg->arena, tname);
    e->next = cg->adapted_cbs;
    cg->adapted_cbs = e;
    return e;
}

static int cb_param_by_ptr(MirCodegen *cg, const MirCallbackParam *p) {
    return p && p->type && wky_cg_pass_by_ptr(cg, p->type, p->mode);
}

LLVMValueRef wky_mir_cb_func_addr(MirCodegen *cg, const MirFunc *fn) {
    LLVMValueRef body = LLVMGetNamedFunction(cg->mod, fn->name);
    if (!fn->is_c_abi && !wky_cg_return_via_sret(cg, fn)) return body;
    size_t slen = strlen(fn->name) + sizeof("__wky_callback_");
    char *sym = arena_alloc(cg->arena, slen);
    snprintf(sym, slen, "__wky_callback_%s", fn->name);
    LLVMValueRef entry = LLVMGetNamedFunction(cg->mod, sym);
    if (!entry) {
        entry = LLVMAddFunction(cg->mod, sym, LLVMGlobalGetValueType(body));
        LLVMAddTargetDependentFunctionAttr(entry, "wky.callback", fn->name);
        if (!fn->is_c_abi)
            LLVMAddTargetDependentFunctionAttr(entry, "wky.cb_export", "1");
    }
    return entry;
}

LLVMValueRef wky_mir_cb_emit_call_ex(MirCodegen *cg, LLVMValueRef ll_fn, const MirType *cb_ty,
                                     LLVMValueRef target, LLVMValueRef *argv, unsigned argc,
                                     LLVMValueRef sret_dst) {
    (void)ll_fn;
    LLVMTypeRef ret_ll = wky_cg_lower_type(cg, cb_ty->cb_ret);
    if (!wky_mir_cb_needs_adapter(cg, cb_ty)) {
        LLVMTypeRef *ptys = argc ? calloc(argc, sizeof(*ptys)) : NULL;
        for (unsigned i = 0; i < argc; ++i) ptys[i] = wky_cg_lower_type(cg, cb_ty->cb_params[i].type);
        LLVMTypeRef ft = LLVMFunctionType(ret_ll, ptys, argc, 0);
        free(ptys);
        return LLVMBuildCall2(cg->builder, ft, target, argv, argc, "");
    }
    MirAdaptedCb *ent = register_adapted_cb(cg, cb_ty);
    if (sret_dst) {
        if (!ent->tramp_sret_fn) {
            size_t sn = strlen(ent->tramp_name) + sizeof("_sret");
            char *sname = arena_alloc(cg->arena, sn);
            snprintf(sname, sn, "%s_sret", ent->tramp_name);
            LLVMTypeRef *tp = arena_alloc(cg->arena, sizeof(*tp) * (2u + argc));
            tp[0] = cg->ptr_ty;
            tp[1] = cg->ptr_ty;
            for (unsigned i = 0; i < argc; ++i)
                tp[2u + i] = cb_param_by_ptr(cg, &cb_ty->cb_params[i])
                                 ? cg->ptr_ty
                                 : wky_cg_lower_type(cg, cb_ty->cb_params[i].type);
            ent->tramp_sret_type = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), tp, 2u + argc, 0);
            ent->tramp_sret_fn = LLVMAddFunction(cg->mod, sname, ent->tramp_sret_type);
        }
        LLVMValueRef *ta = arena_alloc(cg->arena, sizeof(*ta) * (2u + argc));
        ta[0] = target;
        ta[1] = sret_dst;
        for (unsigned i = 0; i < argc; ++i) ta[2u + i] = argv[i];
        LLVMBuildCall2(cg->builder, ent->tramp_sret_type, ent->tramp_sret_fn, ta, 2u + argc, "");
        return NULL;
    }
    if (!ent->tramp_fn) {
        LLVMTypeRef *tp = arena_alloc(cg->arena, sizeof(*tp) * (1u + argc));
        tp[0] = cg->ptr_ty;
        for (unsigned i = 0; i < argc; ++i) tp[1u + i] = wky_cg_lower_type(cg, cb_ty->cb_params[i].type);
        ent->tramp_type = LLVMFunctionType(ret_ll, tp, 1u + argc, 0);
        ent->tramp_fn = LLVMAddFunction(cg->mod, ent->tramp_name, ent->tramp_type);
    }
    LLVMValueRef *ta = arena_alloc(cg->arena, sizeof(*ta) * (1u + argc));
    ta[0] = target;
    for (unsigned i = 0; i < argc; ++i) ta[1u + i] = argv[i];
    return LLVMBuildCall2(cg->builder, ent->tramp_type, ent->tramp_fn, ta, 1u + argc, "");
}

LLVMValueRef wky_mir_cb_emit_call(MirCodegen *cg, LLVMValueRef ll_fn, const MirType *cb_ty,
                                  LLVMValueRef target, LLVMValueRef *argv, unsigned argc) {
    return wky_mir_cb_emit_call_ex(cg, ll_fn, cb_ty, target, argv, argc, NULL);
}

/* --- C11 source & header writer --- */
static const char *c_scalar_name(MirTypeKind k, int public_hdr) {
    switch (k) {
    case MIR_TY_VOID: return "void";
    case MIR_TY_BOOL: return public_hdr ? "bool" : "_Bool";
    case MIR_TY_CHAR: return "char";
    case MIR_TY_I8:   return public_hdr ? "int8_t" : "__INT8_TYPE__";
    case MIR_TY_U8:   return public_hdr ? "uint8_t" : "__UINT8_TYPE__";
    case MIR_TY_I16:  return public_hdr ? "int16_t" : "__INT16_TYPE__";
    case MIR_TY_U16:  return public_hdr ? "uint16_t" : "__UINT16_TYPE__";
    case MIR_TY_I32:  return public_hdr ? "int32_t" : "__INT32_TYPE__";
    case MIR_TY_U32:  return public_hdr ? "uint32_t" : "__UINT32_TYPE__";
    case MIR_TY_I64:  return public_hdr ? "int64_t" : "__INT64_TYPE__";
    case MIR_TY_U64:  return public_hdr ? "uint64_t" : "__UINT64_TYPE__";
    case MIR_TY_I128: return "__int128";
    case MIR_TY_U128: return "unsigned __int128";
    case MIR_TY_F32:  return "float";
    case MIR_TY_F64:  return "double";
    case MIR_TY_ENUM: return public_hdr ? "int32_t" : "__INT32_TYPE__";
    default: return NULL;
    }
}

static CRec *find_crec(COut *o, const MirStruct *ms) {
    for (CRec *r = o->recs; r; r = r->next)
        if (r->ms == ms) return r;
    return NULL;
}

static void write_c_type(COut *o, const MirType *t);
static void write_c_decl(COut *o, const MirType *t, const char *name);
static CCb *ensure_c_cb(COut *o, const MirType *t);
static CRec *ensure_c_record(COut *o, const MirStruct *ms, int need_body);

static void write_c_record_name(COut *o, CRec *r) {
    const char *kw = r->ms->is_c_union ? "union" : "struct";
    if (o->public_header) fprintf(o->out, "%s %s", kw, r->ms->name);
    else fprintf(o->out, "%s wky_c_r%u", kw, r->id);
}

static CRec *ensure_c_record(COut *o, const MirStruct *ms, int need_body) {
    CRec *r = find_crec(o, ms);
    if (r) {
        if (!need_body || r->writing == 2 || ms->is_opaque) return r;
        if (r->writing == 1) return r;
    } else {
        r = arena_alloc(o->cg->arena, sizeof(*r));
        r->ms = ms;
        r->id = o->rec_count++;
        r->writing = 0;
        r->next = o->recs;
        o->recs = r;
        write_c_record_name(o, r);
        fputs(";\n", o->out);
        if (!need_body || ms->is_opaque) {
            return r;
        }
    }
    r->writing = 1;
    /* Emit dependencies first */
    for (uint32_t i = 0; i < ms->field_count; ++i) {
        const MirType *ft = ms->fields[i].type;
        while (ft && ft->kind == MIR_TY_ARRAY) ft = ft->inner;
        if (ft && ft->kind == MIR_TY_STRUCT) {
            const MirStruct *sub = mir_find_struct(o->cg->mir, ft->name);
            if (sub) ensure_c_record(o, sub, !sub->is_opaque);
        } else if (ft && (ft->kind == MIR_TY_RAW_PTR || ft->kind == MIR_TY_VIEW_REF) &&
                   ft->inner && ft->inner->kind == MIR_TY_STRUCT) {
            const MirStruct *sub = mir_find_struct(o->cg->mir, ft->inner->name);
            if (sub) ensure_c_record(o, sub, 0);
        } else if (ft && ft->kind == MIR_TY_CALLBACK) {
            ensure_c_cb(o, ft);
        }
    }
    const char *kw = ms->is_c_union ? "union" : "struct";
    fprintf(o->out, "%s", kw);
    if (ms->is_packed || ms->align_bytes) {
        fputs(" __attribute__((", o->out);
        if (ms->is_packed) fputs("packed", o->out);
        if (ms->is_packed && ms->align_bytes) fputs(", ", o->out);
        if (ms->align_bytes) fprintf(o->out, "aligned(%u)", ms->align_bytes);
        fputs("))", o->out);
    }
    if (o->public_header) fprintf(o->out, " %s {\n", ms->name);
    else fprintf(o->out, " wky_c_r%u {\n", r->id);
    for (uint32_t i = 0; i < ms->field_count; ++i) {
        fputs("    ", o->out);
        write_c_decl(o, ms->fields[i].type, ms->fields[i].name);
        fputs(";\n", o->out);
    }
    fputs("};\n", o->out);
    r->writing = 2;
    return r;
}

static void prepare_c_type(COut *o, const MirType *t) {
    if (!t) return;
    if (t->kind == MIR_TY_ARRAY) { prepare_c_type(o, t->inner); return; }
    if (t->kind == MIR_TY_STRUCT) {
        const MirStruct *ms = mir_find_struct(o->cg->mir, t->name);
        if (ms) ensure_c_record(o, ms, !ms->is_opaque);
        return;
    }
    if (t->kind == MIR_TY_RAW_PTR || t->kind == MIR_TY_VIEW_REF) {
        if (t->inner && t->inner->kind == MIR_TY_STRUCT) {
            const MirStruct *ms = mir_find_struct(o->cg->mir, t->inner->name);
            if (ms) ensure_c_record(o, ms, 0);
        } else if (t->inner) {
            prepare_c_type(o, t->inner);
        }
        return;
    }
    if (t->kind == MIR_TY_CALLBACK) ensure_c_cb(o, t);
}

static CCb *ensure_c_cb(COut *o, const MirType *t) {
    uint64_t id = cb_type_id(t);
    for (CCb *c = o->cbs; c; c = c->next)
        if (c->id == id && mir_types_equal(c->type, t)) return c;
    prepare_c_type(o, t->cb_ret);
    for (uint32_t i = 0; i < t->cb_param_count; ++i)
        prepare_c_type(o, t->cb_params[i].type);
    CCb *c = arena_alloc(o->cg->arena, sizeof(*c));
    c->type = t;
    c->id = id;
    c->next = o->cbs;
    o->cbs = c;
    if (o->public_header) {
        fprintf(o->out, "#ifndef STILL_CALLBACK_%016" PRIx64 "_DEFINED\n", id);
        fprintf(o->out, "#define STILL_CALLBACK_%016" PRIx64 "_DEFINED\n", id);
    }
    fputs("typedef ", o->out);
    write_c_type(o, t->cb_ret);
    fprintf(o->out, " (*still_callback_%016" PRIx64 ")(", id);
    if (!t->cb_param_count) {
        fputs("void", o->out);
    } else {
        for (uint32_t i = 0; i < t->cb_param_count; ++i) {
            if (i) fputs(", ", o->out);
            write_c_type(o, t->cb_params[i].type);
        }
    }
    fputs(");\n", o->out);
    if (o->public_header) fputs("#endif\n", o->out);
    return c;
}

static void write_c_type(COut *o, const MirType *t) {
    if (!t) { fputs("void", o->out); return; }
    const char *sc = c_scalar_name(t->kind, o->public_header);
    if (sc) { fputs(sc, o->out); return; }
    if (t->kind == MIR_TY_STRUCT) {
        const MirStruct *ms = mir_find_struct(o->cg->mir, t->name);
        if (ms) {
            CRec *r = find_crec(o, ms);
            if (!r) r = ensure_c_record(o, ms, !ms->is_opaque);
            write_c_record_name(o, r);
            return;
        }
        fputs("void", o->out);
        return;
    }
    if (t->kind == MIR_TY_RAW_PTR || t->kind == MIR_TY_VIEW_REF ||
        t->kind == MIR_TY_OWNER || t->kind == MIR_TY_HEAP) {
        if (t->inner && t->inner->kind != MIR_TY_VOID) {
            write_c_type(o, t->inner);
            fputs(" *", o->out);
        } else {
            fputs("void *", o->out);
        }
        return;
    }
    if (t->kind == MIR_TY_CALLBACK) {
        CCb *c = ensure_c_cb(o, t);
        fprintf(o->out, "still_callback_%016" PRIx64, c->id);
        return;
    }
    fputs("void *", o->out);
}

static void write_c_decl(COut *o, const MirType *t, const char *name) {
    if (t && t->kind == MIR_TY_ARRAY) {
        const MirType *elem = t;
        uint64_t dims[16];
        unsigned dc = 0;
        while (elem && elem->kind == MIR_TY_ARRAY && dc < 16) {
            dims[dc++] = elem->array_len;
            elem = elem->inner;
        }
        write_c_type(o, elem);
        fprintf(o->out, " %s", name);
        for (unsigned i = 0; i < dc; ++i)
            fprintf(o->out, "[%llu]", (unsigned long long)dims[i]);
        return;
    }
    write_c_type(o, t);
    fprintf(o->out, " %s", name);
}

static int type_needs_c_adapter(const MirType *t) {
    if (!t) return 0;
    return t->kind == MIR_TY_STRUCT || t->kind == MIR_TY_ARRAY ||
           t->kind == MIR_TY_CALLBACK || t->kind == MIR_TY_BOOL;
}

static int func_needs_c_adapter(const MirFunc *fn) {
    if (fn->is_variadic) return 0;
    if (!fn->is_extern) return fn->is_c_abi;
    /* Imported extern: only wrap if marked @c_abi or passes/returns struct/array/callback by value */
    if (fn->is_c_abi) return 1;
    if (type_needs_c_adapter(fn->ret_type)) return 1;
    for (uint32_t i = 0; i < fn->param_count; ++i)
        if (type_needs_c_adapter(fn->params[i].type)) return 1;
    return 0;
}

static LLVMTypeRef slot_ty(LLVMTypeRef t) {
    if (LLVMGetTypeKind(t) == LLVMIntegerTypeKind && LLVMGetIntTypeWidth(t) == 1)
        return LLVMInt8TypeInContext(LLVMGetTypeContext(t));
    return t;
}

static LLVMValueRef read_slot(LLVMBuilderRef b, LLVMTypeRef t, LLVMValueRef slot) {
    if (LLVMGetTypeKind(t) == LLVMIntegerTypeKind && LLVMGetIntTypeWidth(t) == 1) {
        LLVMValueRef bv = LLVMBuildLoad2(b, LLVMInt8TypeInContext(LLVMGetTypeContext(t)), slot, "nb");
        return LLVMBuildTrunc(b, bv, t, "b");
    }
    return LLVMBuildLoad2(b, t, slot, "nv");
}

static void write_slot(LLVMBuilderRef b, LLVMValueRef v, LLVMValueRef slot) {
    LLVMTypeRef nt = slot_ty(LLVMTypeOf(v));
    if (nt != LLVMTypeOf(v)) v = LLVMBuildZExt(b, v, nt, "nb");
    LLVMBuildStore(b, v, slot);
}

static unsigned abi_slot_align(MirCodegen *cg, const MirType *mt) {
    uint64_t a = mt ? wky_cg_type_align(cg, mt) : 16;
    return a > 16 ? (unsigned)a : 16u;
}

static void write_c_adapter(COut *o, CAdapt *ad) {
    const MirFunc *fn = ad->fn;
    prepare_c_type(o, fn->ret_type);
    for (uint32_t i = 0; i < fn->param_count; ++i)
        prepare_c_type(o, fn->params[i].type);

    int ret_val = (fn->ret_type && fn->ret_type->kind != MIR_TY_VOID);
    FILE *f = o->out;
    if (fn->is_extern) {
        /* C calls the real external C symbol; Whisky calls __wky_c_transport_N */
        fputs("extern ", f);
        write_c_type(o, fn->ret_type);
        fprintf(f, " %s(", fn->name);
        if (!fn->param_count) fputs("void", f);
        for (uint32_t i = 0; i < fn->param_count; ++i) {
            if (i) fputs(", ", f);
            write_c_type(o, fn->params[i].type);
        }
        fputs(");\n", f);
        fprintf(f, "__attribute__((visibility(\"hidden\"))) void %s(", ad->transport);
        int first = 1;
        if (ret_val) { fputs("void *result", f); first = 0; }
        for (uint32_t i = 0; i < fn->param_count; ++i) {
            if (!first) fputs(", ", f); first = 0;
            fprintf(f, "const void *p%u", i);
        }
        if (first) fputs("void", f);
        fputs(") {\n    ", f);
        if (ret_val) {
            fputs("*(", f);
            write_c_type(o, fn->ret_type);
            fputs(" *)result = ", f);
        }
        fprintf(f, "%s(", fn->name);
        for (uint32_t i = 0; i < fn->param_count; ++i) {
            if (i) fputs(", ", f);
            fputs("*(", f);
            write_c_type(o, fn->params[i].type);
            fprintf(f, " const *)p%u", i);
        }
        fputs(");\n}\n", f);
    } else {
        /* C exports `ad->export_sym` using true C11 ABI; calls Whisky's `__wky_c_transport_N` */
        fprintf(f, "extern void %s(", ad->transport);
        int first = 1;
        if (ret_val) { fputs("void *", f); first = 0; }
        for (uint32_t i = 0; i < fn->param_count; ++i) {
            if (!first) fputs(", ", f); first = 0;
            fputs("const void *", f);
        }
        if (first) fputs("void", f);
        fputs(");\n", f);
        if (ad->is_cb_export) fputs("__attribute__((visibility(\"hidden\"))) ", f);
        write_c_type(o, fn->ret_type);
        fprintf(f, " %s(", ad->export_sym);
        if (!fn->param_count) fputs("void", f);
        for (uint32_t i = 0; i < fn->param_count; ++i) {
            if (i) fputs(", ", f);
            char pn[32];
            snprintf(pn, sizeof(pn), "p%u", i);
            if (ad->is_cb_export && (fn->params[i].mode == MIR_MODE_MUT || fn->params[i].mode == MIR_MODE_OUT)) {
                write_c_type(o, fn->params[i].type);
                fprintf(f, " *%s", pn);
            } else {
                write_c_decl(o, fn->params[i].type, pn);
            }
        }
        fputs(") {\n", f);
        if (ret_val) {
            fputs("    ", f);
            write_c_decl(o, fn->ret_type, "result");
            fputs(";\n", f);
        }
        fprintf(f, "    %s(", ad->transport);
        first = 1;
        if (ret_val) { fputs("&result", f); first = 0; }
        for (uint32_t i = 0; i < fn->param_count; ++i) {
            if (!first) fputs(", ", f); first = 0;
            if (ad->is_cb_export && (fn->params[i].mode == MIR_MODE_MUT || fn->params[i].mode == MIR_MODE_OUT))
                fprintf(f, "p%u", i);
            else
                fprintf(f, "&p%u", i);
        }
        fputs(");\n", f);
        if (ret_val) fputs("    return result;\n", f);
        fputs("}\n", f);
    }
}

static void lower_ir_adapter(MirCodegen *cg, CAdapt *ad) {
    LLVMValueRef whisky = ad->ll_fn;
    LLVMTypeRef wty = LLVMGlobalGetValueType(whisky);
    LLVMTypeRef rty = LLVMGetReturnType(wty);
    int whisky_sret = (!ad->fn->is_extern && wky_cg_return_via_sret(cg, ad->fn));
    unsigned ret_val = whisky_sret ? 1u : (LLVMGetTypeKind(rty) != LLVMVoidTypeKind);
    unsigned cnt = ad->fn->param_count;
    unsigned slots = cnt + ret_val;
    LLVMTypeRef *ps = arena_alloc(cg->arena, sizeof(*ps) * (slots ? slots : 1));
    LLVMValueRef *as = arena_alloc(cg->arena, sizeof(*as) * (slots ? slots : 1));
    for (unsigned i = 0; i < slots; ++i) ps[i] = cg->ptr_ty;
    LLVMTypeRef tty = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), ps, slots, 0);
    LLVMValueRef tr = LLVMAddFunction(cg->mod, ad->transport, tty);
    LLVMBuilderRef b = LLVMCreateBuilderInContext(cg->ctx);
    if (!ad->is_cb_export) {
        LLVMSetLinkage(whisky, LLVMInternalLinkage);
        LLVMSetValueName2(whisky, "__wky_c_body", sizeof("__wky_c_body") - 1);
    }

    if (ad->fn->is_extern) {
        LLVMPositionBuilderAtEnd(b, LLVMAppendBasicBlockInContext(cg->ctx, whisky, "entry"));
        if (ret_val) {
            as[0] = LLVMBuildAlloca(b, slot_ty(rty), "res");
            LLVMSetAlignment(as[0], abi_slot_align(cg, ad->fn->ret_type));
        }
        for (unsigned i = 0; i < cnt; ++i) {
            LLVMValueRef pv = LLVMGetParam(whisky, i);
            if (wky_cg_pass_by_ptr(cg, ad->fn->params[i].type, ad->fn->params[i].mode)) {
                as[i + ret_val] = pv;
            } else {
                as[i + ret_val] = LLVMBuildAlloca(b, slot_ty(LLVMTypeOf(pv)), "arg");
                LLVMSetAlignment(as[i + ret_val], abi_slot_align(cg, ad->fn->params[i].type));
                write_slot(b, pv, as[i + ret_val]);
            }
        }
        LLVMBuildCall2(b, tty, tr, as, slots, "");
        if (ret_val) LLVMBuildRet(b, read_slot(b, rty, as[0]));
        else LLVMBuildRetVoid(b);
    } else if (whisky_sret) {
        LLVMPositionBuilderAtEnd(b, LLVMAppendBasicBlockInContext(cg->ctx, tr, "entry"));
        as[0] = LLVMGetParam(tr, 0);
        for (unsigned i = 0; i < cnt; ++i) {
            LLVMValueRef sl = LLVMGetParam(tr, i + 1u);
            LLVMTypeRef pty = LLVMTypeOf(LLVMGetParam(whisky, i + 1u));
            int is_p = wky_cg_pass_by_ptr(cg, ad->fn->params[i].type, ad->fn->params[i].mode);
            as[i + 1u] = is_p ? sl : read_slot(b, pty, sl);
        }
        LLVMBuildCall2(b, wty, whisky, as, cnt + 1u, "");
        LLVMBuildRetVoid(b);
    } else {
        LLVMPositionBuilderAtEnd(b, LLVMAppendBasicBlockInContext(cg->ctx, tr, "entry"));
        for (unsigned i = 0; i < cnt; ++i) {
            LLVMValueRef sl = LLVMGetParam(tr, i + ret_val);
            int is_p = wky_cg_pass_by_ptr(cg, ad->fn->params[i].type, ad->fn->params[i].mode);
            as[i] = is_p ? sl : read_slot(b, LLVMTypeOf(LLVMGetParam(whisky, i)), sl);
        }
        LLVMValueRef rv = LLVMBuildCall2(b, wty, whisky, as, cnt, "");
        if (ret_val) write_slot(b, rv, LLVMGetParam(tr, 0));
        LLVMBuildRetVoid(b);
    }
    LLVMDisposeBuilder(b);
}

static void write_c_adapted_cb(COut *o, MirAdaptedCb *ent) {
    const MirType *t = ent->type;
    CCb *cb = ensure_c_cb(o, t);
    int ret_val = (t->cb_ret && t->cb_ret->kind != MIR_TY_VOID);
    FILE *f = o->out;
    fprintf(f, "__attribute__((visibility(\"hidden\"))) void %s(void *fn", ent->helper_name);
    if (ret_val) fputs(", void *result", f);
    for (uint32_t i = 0; i < t->cb_param_count; ++i)
        fprintf(f, ", const void *p%u", i);
    fputs(") {\n    ", f);
    if (ret_val) {
        fputs("*(", f);
        write_c_type(o, t->cb_ret);
        fputs(" *)result = ", f);
    }
    fprintf(f, "((still_callback_%016" PRIx64 ")fn)(", cb->id);
    for (uint32_t i = 0; i < t->cb_param_count; ++i) {
        if (i) fputs(", ", f);
        fputs("*(", f);
        write_c_type(o, t->cb_params[i].type);
        fprintf(f, " const *)p%u", i);
    }
    fputs(");\n}\n", f);
}

static LLVMModuleRef compile_c_adapters(COut *o, char *err_buf, size_t err_cap) {
    MirCodegen *cg = o->cg;
    if (fflush(o->out) || fseek(o->out, 0, SEEK_SET)) {
        snprintf(err_buf, err_cap, "C ABI bridge: failed to rewind temporary C source");
        return NULL;
    }
    const char *tmp = getenv("TMPDIR");
    if (!tmp || !*tmp) tmp = "/tmp";
    size_t sz = strlen(tmp) + sizeof("/still-mir-abi-XXXXXX");
    char *bc_file = arena_alloc(cg->arena, sz);
    snprintf(bc_file, sz, "%s/still-mir-abi-XXXXXX", tmp);
    int fd = mkstemp(bc_file);
    if (fd < 0) {
        snprintf(err_buf, err_cap, "C ABI bridge: cannot create temporary bitcode");
        return NULL;
    }
    close(fd);

    char *args[] = { "clang-21", "-x", "c", "-std=c11", "-target", (char *)LLVMGetTarget(cg->mod),
                     "-O2", "-fPIC", "-fno-stack-protector", "-emit-llvm", "-c", "-", "-o", bc_file, NULL };
    posix_spawn_file_actions_t act;
    int st = posix_spawn_file_actions_init(&act);
    int res = st ? st : posix_spawn_file_actions_adddup2(&act, fileno(o->out), STDIN_FILENO);
    pid_t pid;
    if (!res) {
        res = posix_spawnp(&pid, args[0], &act, NULL, args, environ);
        if (res == ENOENT) {
            args[0] = "clang";
            res = posix_spawnp(&pid, args[0], &act, NULL, args, environ);
        }
    }
    if (!st) posix_spawn_file_actions_destroy(&act);
    int wstatus = 0;
    if (!res) {
        pid_t w;
        do { w = waitpid(pid, &wstatus, 0); } while (w < 0 && errno == EINTR);
        if (w < 0 || !WIFEXITED(wstatus) || WEXITSTATUS(wstatus)) res = EIO;
    }
    LLVMMemoryBufferRef mem = NULL;
    if (!res && LLVMCreateMemoryBufferWithContentsOfFile(bc_file, &mem, NULL)) res = EIO;
    unlink(bc_file);
    if (res) {
        snprintf(err_buf, err_cap, "C ABI bridge: %s",
                 res == ENOENT ? "Clang 21 is required on PATH" : "Clang failed to compile C11 ABI adapter");
        return NULL;
    }
    LLVMModuleRef mod = NULL;
    if (LLVMParseBitcodeInContext2(cg->ctx, mem, &mod)) {
        LLVMDisposeMemoryBuffer(mem);
        snprintf(err_buf, err_cap, "C ABI bridge: incompatible LLVM bitcode from Clang");
        return NULL;
    }
    LLVMDisposeMemoryBuffer(mem);
    return mod;
}

int wky_mir_emit_c_abi(MirCodegen *cg, char *err_buf, size_t err_cap) {
    CAdapt *adapters = NULL, **tail = &adapters;
    unsigned count = 0;
    for (const MirFunc *fn = cg->mir->funcs; fn; fn = fn->next) {
        int is_cb_export = 0;
        if (!func_needs_c_adapter(fn)) {
            if (fn->is_c_abi || fn->is_extern || !wky_cg_return_via_sret(cg, fn)) continue;
            size_t slen = strlen(fn->name) + sizeof("__wky_callback_");
            char *sym = arena_alloc(cg->arena, slen);
            snprintf(sym, slen, "__wky_callback_%s", fn->name);
            LLVMValueRef ph = LLVMGetNamedFunction(cg->mod, sym);
            if (!ph || !LLVMGetStringAttributeAtIndex(ph, LLVMAttributeFunctionIndex, "wky.cb_export", 13))
                continue;
            is_cb_export = 1;
        }
        LLVMValueRef ll_fn = LLVMGetNamedFunction(cg->mod, fn->name);
        if (!ll_fn) continue;
        if (fn->is_extern && !LLVMGetFirstUse(ll_fn)) continue;
        char tname[48];
        snprintf(tname, sizeof(tname), "__wky_c_transport_%u", count);
        const char *esym = fn->name;
        if (is_cb_export) {
            size_t elen = strlen(fn->name) + sizeof("__wky_c_cb_export_");
            char *ebuf = arena_alloc(cg->arena, elen);
            snprintf(ebuf, elen, "__wky_c_cb_export_%s", fn->name);
            esym = ebuf;
        }
        CAdapt *ad = arena_alloc(cg->arena, sizeof(*ad));
        *ad = (CAdapt){ fn, ll_fn, arena_strdup(cg->arena, tname), esym, is_cb_export, count++, NULL };
        *tail = ad;
        tail = &ad->next;
    }
    if (!adapters && !cg->adapted_cbs) return 1;

    COut out = { .cg = cg, .out = tmpfile(), .public_header = 0 };
    if (!out.out) {
        snprintf(err_buf, err_cap, "C ABI bridge: cannot open tmpfile");
        return 0;
    }
    for (CAdapt *ad = adapters; ad; ad = ad->next) {
        write_c_adapter(&out, ad);
        lower_ir_adapter(cg, ad);
    }
    for (MirAdaptedCb *e = cg->adapted_cbs; e; e = e->next)
        write_c_adapted_cb(&out, e);

    LLVMModuleRef linked = compile_c_adapters(&out, err_buf, err_cap);
    fclose(out.out);
    if (!linked) return 0;
    wky_cg_match_module_target(cg, linked);
    if (LLVMLinkModules2(cg->mod, linked)) {
        snprintf(err_buf, err_cap, "C ABI bridge: failed to link adapter module");
        return 0;
    }

    /* Resolve `__wky_callback_<name>` placeholders to the exported C11 ABI symbols! */
    for (LLVMValueRef p = LLVMGetFirstFunction(cg->mod); p;) {
        LLVMValueRef nxt = LLVMGetNextFunction(p);
        LLVMAttributeRef attr = LLVMGetStringAttributeAtIndex(p, LLVMAttributeFunctionIndex, "wky.callback", 12);
        if (attr) {
            unsigned len = 0;
            const char *nm = LLVMGetStringAttributeValue(attr, &len);
            char *cname = arena_alloc(cg->arena, len + 1);
            memcpy(cname, nm, len);
            cname[len] = '\0';
            int is_cbe = (LLVMGetStringAttributeAtIndex(p, LLVMAttributeFunctionIndex, "wky.cb_export", 13) != NULL);
            const char *target_sym = cname;
            if (is_cbe) {
                size_t elen = strlen(cname) + sizeof("__wky_c_cb_export_");
                char *ebuf = arena_alloc(cg->arena, elen);
                snprintf(ebuf, elen, "__wky_c_cb_export_%s", cname);
                target_sym = ebuf;
            }
            LLVMValueRef entry = LLVMGetNamedFunction(cg->mod, target_sym);
            if (!entry) {
                snprintf(err_buf, err_cap, "C ABI bridge: missing callback entry '%s'", target_sym);
                return 0;
            }
            if (is_cbe) {
                LLVMSetVisibility(entry, LLVMDefaultVisibility);
                LLVMSetLinkage(entry, LLVMInternalLinkage);
            }
            LLVMReplaceAllUsesWith(p, entry);
            LLVMDeleteFunction(p);
        }
        p = nxt;
    }
    for (CAdapt *ad = adapters; ad; ad = ad->next) {
        LLVMValueRef tr = LLVMGetNamedFunction(cg->mod, ad->transport);
        if (tr && LLVMCountBasicBlocks(tr)) {
            LLVMSetVisibility(tr, LLVMDefaultVisibility);
            LLVMSetLinkage(tr, LLVMInternalLinkage);
        }
    }
    for (MirAdaptedCb *e = cg->adapted_cbs; e; e = e->next) {
        LLVMValueRef h = LLVMGetNamedFunction(cg->mod, e->helper_name);
        if (h && LLVMCountBasicBlocks(h)) {
            LLVMSetVisibility(h, LLVMDefaultVisibility);
            LLVMSetLinkage(h, LLVMInternalLinkage);
        }
        if (e->tramp_fn && h && LLVMCountBasicBlocks(h)) {
            LLVMTypeRef rty = LLVMGetReturnType(e->tramp_type);
            unsigned ret_val = LLVMGetTypeKind(rty) != LLVMVoidTypeKind;
            unsigned ac = e->type->cb_param_count;
            unsigned slots = 1u + ret_val + ac;
            LLVMTypeRef *sps = arena_alloc(cg->arena, sizeof(*sps) * slots);
            LLVMValueRef *sas = arena_alloc(cg->arena, sizeof(*sas) * slots);
            for (unsigned i = 0; i < slots; ++i) sps[i] = cg->ptr_ty;
            LLVMTypeRef hty = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), sps, slots, 0);
            LLVMBuilderRef b = LLVMCreateBuilderInContext(cg->ctx);
            LLVMPositionBuilderAtEnd(b, LLVMAppendBasicBlockInContext(cg->ctx, e->tramp_fn, "entry"));
            sas[0] = LLVMGetParam(e->tramp_fn, 0);
            LLVMValueRef rslot = NULL;
            if (ret_val) {
                rslot = LLVMBuildAlloca(b, slot_ty(rty), "cb_res");
                LLVMSetAlignment(rslot, abi_slot_align(cg, e->type->cb_ret));
                sas[1] = rslot;
            }
            for (unsigned i = 0; i < ac; ++i) {
                LLVMValueRef v = LLVMGetParam(e->tramp_fn, 1u + i);
                LLVMValueRef aslot = LLVMBuildAlloca(b, slot_ty(LLVMTypeOf(v)), "cb_arg");
                LLVMSetAlignment(aslot, abi_slot_align(cg, e->type->cb_params[i].type));
                write_slot(b, v, aslot);
                sas[1u + ret_val + i] = aslot;
            }
            LLVMBuildCall2(b, hty, h, sas, slots, "");
            if (ret_val) LLVMBuildRet(b, read_slot(b, rty, rslot));
            else LLVMBuildRetVoid(b);
            LLVMDisposeBuilder(b);
            LLVMSetLinkage(e->tramp_fn, LLVMInternalLinkage);
        }
        if (e->tramp_sret_fn && h && LLVMCountBasicBlocks(h)) {
            unsigned ac = e->type->cb_param_count;
            unsigned slots = 2u + ac;
            LLVMTypeRef *sps = arena_alloc(cg->arena, sizeof(*sps) * slots);
            LLVMValueRef *sas = arena_alloc(cg->arena, sizeof(*sas) * slots);
            for (unsigned i = 0; i < slots; ++i) sps[i] = cg->ptr_ty;
            LLVMTypeRef hty = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), sps, slots, 0);
            LLVMBuilderRef b = LLVMCreateBuilderInContext(cg->ctx);
            LLVMPositionBuilderAtEnd(b, LLVMAppendBasicBlockInContext(cg->ctx, e->tramp_sret_fn, "entry"));
            sas[0] = LLVMGetParam(e->tramp_sret_fn, 0);
            sas[1] = LLVMGetParam(e->tramp_sret_fn, 1);
            for (unsigned i = 0; i < ac; ++i) {
                LLVMValueRef v = LLVMGetParam(e->tramp_sret_fn, 2u + i);
                if (cb_param_by_ptr(cg, &e->type->cb_params[i])) {
                    sas[2u + i] = v;
                } else {
                    LLVMValueRef aslot = LLVMBuildAlloca(b, slot_ty(LLVMTypeOf(v)), "cb_arg");
                    LLVMSetAlignment(aslot, abi_slot_align(cg, e->type->cb_params[i].type));
                    write_slot(b, v, aslot);
                    sas[2u + i] = aslot;
                }
            }
            LLVMBuildCall2(b, hty, h, sas, slots, "");
            LLVMBuildRetVoid(b);
            LLVMDisposeBuilder(b);
            LLVMSetLinkage(e->tramp_sret_fn, LLVMInternalLinkage);
        }
    }
    return 1;
}

int wky_mir_emit_c_header(MirCodegen *cg, const char *path, char *err_buf, size_t err_cap) {
    if (!path) return 1;
    FILE *f = fopen(path, "w");
    if (!f) {
        snprintf(err_buf, err_cap, "cannot write C header '%s': %s", path, strerror(errno));
        return 0;
    }
    COut out = { .cg = cg, .out = f, .public_header = 1 };
    fputs("#pragma once\n#include <stdbool.h>\n#include <stdint.h>\n\n", f);
    fputs("#ifdef __cplusplus\nextern \"C\" {\n#endif\n\n", f);

    /* Emit declarations in deterministic source order. */
    uint32_t fc = 0;
    for (const MirFunc *fn = cg->mir->funcs; fn; fn = fn->next) fc++;
    const MirFunc **farr = fc ? arena_alloc(cg->arena, sizeof(*farr) * fc) : NULL;
    { uint32_t i = fc; for (const MirFunc *fn = cg->mir->funcs; fn; fn = fn->next) farr[--i] = fn; }

    for (uint32_t i = 0; i < fc; ++i) {
        const MirFunc *fn = farr[i];
        if (fn->is_extern || !fn->is_c_abi || !fn->is_pub) continue;
        prepare_c_type(&out, fn->ret_type);
        for (uint32_t pi = 0; pi < fn->param_count; ++pi)
            prepare_c_type(&out, fn->params[pi].type);
    }
    for (uint32_t i = 0; i < fc; ++i) {
        const MirFunc *fn = farr[i];
        if (fn->is_extern || !fn->is_c_abi || !fn->is_pub) continue;
        write_c_type(&out, fn->ret_type);
        fprintf(f, " %s(", fn->name);
        if (!fn->param_count) {
            fputs("void", f);
        } else {
            for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                if (pi) fputs(", ", f);
                write_c_decl(&out, fn->params[pi].type, fn->params[pi].name);
            }
        }
        fputs(");\n", f);
    }
    fputs("\n#ifdef __cplusplus\n}\n#endif\n", f);
    if (ferror(f) || fclose(f) != 0) {
        snprintf(err_buf, err_cap, "failed writing C header '%s'", path);
        return 0;
    }
    return 1;
}
