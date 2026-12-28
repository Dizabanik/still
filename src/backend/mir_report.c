#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#include "backend/mir_backend_internal.h"
#include <errno.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

#ifndef STILL_VERSION
#define STILL_VERSION "0.1.0"
#endif

typedef struct CallFacts {
    const char *callee;
    unsigned count;
    struct CallFacts *next;
} CallFacts;

typedef struct FunctionFacts {
    const char *name;
    const char *role;
    unsigned blocks;
    unsigned instructions;
    unsigned conditional_branches;
    CallFacts *calls;
    struct FunctionFacts *next;
} FunctionFacts;

struct MirOptSnapshot {
    FunctionFacts *functions;
};

LLVMMetadataRef wky_mir_report_site(MirCodegen *cg, const char *func_name,
                                    uint32_t line, uint32_t col,
                                    const char *kind, const char *detail,
                                    const char *omission) {
    if (!cg->opts || !cg->opts->opt_report_path) return NULL;
    MirOptSite *s = arena_alloc(cg->arena, sizeof(*s));
    memset(s, 0, sizeof(*s));
    s->id = ++cg->opt_site_count;
    s->function = arena_strdup(cg->arena, func_name ? func_name : "<global>");
    s->kind = kind;
    s->detail = detail;
    s->omission = omission;
    const MirFunc *mf = func_name ? mir_find_func(cg->mir, func_name) : NULL;
    const char *f = (mf && mf->file) ? mf->file
                    : (cg->opts->source_file ? cg->opts->source_file
                       : (cg->mir->source_file ? cg->mir->source_file : "<wky>"));
    s->file = arena_strdup(cg->arena, f ? f : "<generated>");
    s->line = line;
    s->col = col;
    s->next = cg->opt_sites;
    cg->opt_sites = s;
    LLVMMetadataRef id = LLVMValueAsMetadata(LLVMConstInt(cg->i64_ty, s->id, 0));
    return LLVMMDNodeInContext2(cg->ctx, &id, 1);
}

void wky_mir_report_attach(MirCodegen *cg, LLVMValueRef inst, LLVMMetadataRef site) {
    if (!site || !inst) return;
    unsigned kid = LLVMGetMDKindIDInContext(cg->ctx, "wky.site", sizeof("wky.site") - 1);
    LLVMSetMetadata(inst, kid, LLVMMetadataAsValue(cg->ctx, site));
}

static MirOptSite **site_index(MirCodegen *cg) {
    MirOptSite **idx = arena_alloc(cg->arena, sizeof(*idx) * (cg->opt_site_count + 1));
    memset(idx, 0, sizeof(*idx) * (cg->opt_site_count + 1));
    for (MirOptSite *s = cg->opt_sites; s; s = s->next) idx[s->id] = s;
    return idx;
}

static void observe_inst(MirCodegen *cg, LLVMValueRef inst, MirOptSite **idx, int after) {
    unsigned kid = LLVMGetMDKindIDInContext(cg->ctx, "wky.site", sizeof("wky.site") - 1);
    LLVMValueRef md = LLVMGetMetadata(inst, kid);
    if (!md || LLVMGetMDNodeNumOperands(md) != 1) return;
    LLVMValueRef op = NULL;
    LLVMGetMDNodeOperands(md, &op);
    if (!LLVMIsAConstantInt(op)) return;
    uint64_t id = LLVMConstIntGetZExtValue(op);
    if (!id || id > cg->opt_site_count || !idx[id]) return;
    MirSiteFacts *f = after ? &idx[id]->after : &idx[id]->before;
    ++f->instructions;
    if (LLVMIsACallInst(inst) || LLVMIsAInvokeInst(inst)) ++f->calls;
    if (LLVMIsABranchInst(inst) && LLVMIsConditional(inst)) {
        ++f->branches;
        if (!f->condition) {
            char *cs = LLVMPrintValueToString(LLVMGetCondition(inst));
            f->condition = arena_strdup(cg->arena, cs);
            LLVMDisposeMessage(cs);
        }
    }
}

static void add_call_fact(MirCodegen *cg, FunctionFacts *ff, LLVMValueRef inst) {
    LLVMValueRef callee = LLVMGetCalledValue(inst);
    const char *nm = LLVMIsAFunction(callee) ? LLVMGetValueName(callee) : "<indirect>";
    CallFacts **tail = &ff->calls;
    while (*tail) {
        if (!strcmp((*tail)->callee, nm)) { ++(*tail)->count; return; }
        tail = &(*tail)->next;
    }
    CallFacts *c = arena_alloc(cg->arena, sizeof(*c));
    c->callee = arena_strdup(cg->arena, nm);
    c->count = 1;
    c->next = NULL;
    *tail = c;
}

static MirOptSnapshot *take_snapshot(MirCodegen *cg, int after) {
    MirOptSnapshot *snap = arena_alloc(cg->arena, sizeof(*snap));
    snap->functions = NULL;
    FunctionFacts **tail = &snap->functions;
    MirOptSite **idx = site_index(cg);
    for (LLVMValueRef fn = LLVMGetFirstFunction(cg->mod); fn; fn = LLVMGetNextFunction(fn)) {
        if (!LLVMCountBasicBlocks(fn)) continue;
        FunctionFacts *ff = arena_alloc(cg->arena, sizeof(*ff));
        memset(ff, 0, sizeof(*ff));
        ff->name = arena_strdup(cg->arena, LLVMGetValueName(fn));
        ff->role = LLVMGetStringAttributeAtIndex(fn, LLVMAttributeFunctionIndex,
                                                 "wky.source", sizeof("wky.source") - 1)
                       ? "source"
                       : (strncmp(ff->name, "__wky_", 6) == 0 ? "embedded_runtime" : "generated");
        *tail = ff;
        tail = &ff->next;
        for (LLVMBasicBlockRef bb = LLVMGetFirstBasicBlock(fn); bb; bb = LLVMGetNextBasicBlock(bb)) {
            ++ff->blocks;
            for (LLVMValueRef in = LLVMGetFirstInstruction(bb); in; in = LLVMGetNextInstruction(in)) {
                ++ff->instructions;
                if (LLVMIsABranchInst(in) && LLVMIsConditional(in)) ++ff->conditional_branches;
                if (LLVMIsACallInst(in) || LLVMIsAInvokeInst(in)) add_call_fact(cg, ff, in);
                observe_inst(cg, in, idx, after);
            }
        }
    }
    return snap;
}

MirOptSnapshot *wky_mir_report_snapshot(MirCodegen *cg) {
    if (!cg->opts || !cg->opts->opt_report_path) return NULL;
    return take_snapshot(cg, 0);
}

static const char *canonical_key(Arena *a, const char *path) {
    char buf[PATH_MAX];
    if (realpath(path, buf)) return arena_strdup(a, buf);
    char *copy = arena_strdup(a, path);
    char *slash = strrchr(copy, '/');
    const char *dir = ".", *base = copy;
    if (slash) {
        base = slash + 1;
        *slash = '\0';
        dir = *copy ? copy : "/";
    }
    if (!realpath(dir, buf)) return NULL;
    size_t len = strlen(buf) + strlen(base) + 2;
    char *k = arena_alloc(a, len);
    snprintf(k, len, "%s/%s", buf, base);
    return k;
}

static int collides_path(Arena *a, const char *rkey, const struct stat *rst, int rexists,
                         const char *other, char *err_buf, size_t err_cap) {
    if (!other) return 0;
    const char *okey = canonical_key(a, other);
    struct stat ost;
    int col = (okey && rkey && !strcmp(okey, rkey)) ||
              (rexists && !stat(other, &ost) && rst->st_dev == ost.st_dev && rst->st_ino == ost.st_ino);
    if (col) {
        if (err_buf && err_cap)
            snprintf(err_buf, err_cap, "optimization report conflicts with input or build artifact '%s'", other);
        return 1;
    }
    return 0;
}

static void write_fn_facts(FILE *out, const FunctionFacts *f) {
    if (!f) { fputs("null", out); return; }
    fprintf(out, "{\"blocks\":%u,\"instructions\":%u,\"conditional_branches\":%u,\"calls\":[",
            f->blocks, f->instructions, f->conditional_branches);
    for (const CallFacts *c = f->calls; c; c = c->next) {
        if (c != f->calls) fputc(',', out);
        fputs("{\"callee\":", out); still_diag_json_string(out, c->callee);
        fprintf(out, ",\"count\":%u}", c->count);
    }
    fputs("]}", out);
}

static void write_site_facts(FILE *out, const MirSiteFacts *f) {
    fprintf(out, "{\"tagged_instructions\":%u,\"conditional_branches\":%u,\"calls\":%u,\"condition_ir\":",
            f->instructions, f->branches, f->calls);
    if (f->condition) still_diag_json_string(out, f->condition);
    else fputs("null", out);
    fputc('}', out);
}

static FunctionFacts *find_fn_facts(MirOptSnapshot *s, const char *name) {
    for (FunctionFacts *f = s ? s->functions : NULL; f; f = f->next)
        if (!strcmp(f->name, name)) return f;
    return NULL;
}

static void write_fn_pair(FILE *out, const MirModule *m, FunctionFacts *b, FunctionFacts *a) {
    const char *nm = b ? b->name : a->name;
    const MirFunc *mf = mir_find_func(m, nm);
    unsigned proved_cnt = 0, total_cnt = 0;
    if (mf) {
        for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
            for (uint32_t ii = 0; ii < mf->blocks[bi].inst_count; ++ii) {
                total_cnt++;
                if (mf->blocks[bi].insts[ii].proof_flags & MIR_INSN_PROVED_TRAP_FREE) proved_cnt++;
            }
        }
    }
    fputs("{\"name\":", out); still_diag_json_string(out, nm);
    fputs(",\"role\":", out); still_diag_json_string(out, b ? b->role : a->role);
    if (mf) {
        fprintf(out, ",\"mir_assurance\":{\"boundary\":%s,\"no_abort\":%s,\"secret\":%s,\"proved_trap_free_insns\":%u,\"total_insns\":%u}",
                mf->assurance.is_boundary ? "true" : "false",
                mf->assurance.is_no_abort ? "true" : "false",
                mf->assurance.is_secret ? "true" : "false",
                proved_cnt, total_cnt);
    }
    fputs(",\"before\":", out); write_fn_facts(out, b);
    fputs(",\"after\":", out); write_fn_facts(out, a);
    fputc('}', out);
}

int wky_mir_report_write(MirCodegen *cg, MirOptSnapshot *before, const char *pipeline,
                         char *err_buf, size_t err_cap) {
    if (!cg->opts || !cg->opts->opt_report_path) return 1;
    const char *rpath = cg->opts->opt_report_path;
    const char *rkey = canonical_key(cg->arena, rpath);
    struct stat rst;
    int rexists = !stat(rpath, &rst);
    const char *checks[] = {
        cg->opts->source_file, cg->opts->bc_path, cg->opts->ir_path, cg->opts->obj_path, cg->opts->published_obj_path,
        cg->opts->executable_path, cg->opts->c_header_path, cg->opts->deps_path, cg->opts->interface_path
    };
    for (size_t i = 0; i < sizeof(checks) / sizeof(*checks); ++i)
        if (collides_path(cg->arena, rkey, &rst, rexists, checks[i], err_buf, err_cap)) return 0;
    for (size_t i = 0; i < cg->opts->import_dep_count; ++i)
        if (collides_path(cg->arena, rkey, &rst, rexists, cg->opts->import_deps[i], err_buf, err_cap)) return 0;
    for (size_t i = 0; i < cg->opts->native_bitcode_count; ++i)
        if (collides_path(cg->arena, rkey, &rst, rexists, cg->opts->native_bitcode[i], err_buf, err_cap)) return 0;

    MirOptSnapshot *after = take_snapshot(cg, 1);
    size_t tsz = strlen(rpath) + 8;
    char *tmp = arena_alloc(cg->arena, tsz);
    snprintf(tmp, tsz, "%s.XXXXXX", rpath);
    int fd = mkstemp(tmp);
    FILE *out = fd < 0 ? NULL : fdopen(fd, "w");
    if (!out) {
        int e = errno;
        if (fd >= 0) { close(fd); unlink(tmp); }
        if (err_buf && err_cap) snprintf(err_buf, err_cap, "cannot write optimization report: %s", strerror(e));
        return 0;
    }

    fprintf(out, "{\n  \"schema_version\":1,\n  \"backend\":\"wky_mir\",\n  \"optimization_level\":%d,\n  \"target\":",
            cg->opts->opt_level);
    still_diag_json_string(out, LLVMGetTarget(cg->mod));
    fputs(",\n  \"pipeline\":", out); still_diag_json_string(out, pipeline ? pipeline : "");
    fprintf(out, ",\n  \"contracts_verified\":%s,\n  \"draft_mode\":%s,\n  \"runtime_counts\":null,\n  ",
            cg->mir->contracts_verified ? "true" : "false",
            cg->mir->draft_mode ? "true" : "false");
    fputs("\"measurement\":\"Static wky_mir + LLVM IR instruction sites, including embedded runtime bodies; not executed-operation counts.\",", out);
    fputs("\n  \"limitations\":\"Tags cover bounds, overflow, div/mod, and shift checks emitted by mir_to_llvm. Tags can be lost during inlining, merging, cloning or removal. An unobserved tag or missing direct call is not proof that a check was eliminated unless status is omitted_during_lowering (proved by MIR/SMT). Function facts are exact for the emitted IR.\",\n  \"functions\":[\n    ", out);
    int first = 1;
    for (FunctionFacts *f = before ? before->functions : NULL; f; f = f->next) {
        if (!first) fputs(",\n    ", out); first = 0;
        write_fn_pair(out, cg->mir, f, find_fn_facts(after, f->name));
    }
    for (FunctionFacts *f = after ? after->functions : NULL; f; f = f->next) {
        if (find_fn_facts(before, f->name)) continue;
        if (!first) fputs(",\n    ", out); first = 0;
        write_fn_pair(out, cg->mir, NULL, f);
    }
    fputs("\n  ],\n  \"sites\":[\n    ", out);
    MirOptSite **idx = site_index(cg);
    for (unsigned id = 1; id <= cg->opt_site_count; ++id) {
        if (id != 1) fputs(",\n    ", out);
        MirOptSite *s = idx[id];
        fprintf(out, "{\"id\":%u,\"function\":", id); still_diag_json_string(out, s->function);
        fputs(",\"kind\":", out); still_diag_json_string(out, s->kind);
        fputs(",\"detail\":", out); still_diag_json_string(out, s->detail);
        fputs(",\"location\":{\"file\":", out); still_diag_json_string(out, s->file);
        fprintf(out, ",\"line\":%u,\"column\":", s->line);
        if (s->col) fprintf(out, "%u", s->col);
        else fputs("null", out);
        fputs(",\"column_unit\":\"byte\"},\"before\":", out); write_site_facts(out, &s->before);
        fputs(",\"after\":", out); write_site_facts(out, &s->after);
        fprintf(out, ",\"delta\":{\"tagged_instructions\":%d,\"conditional_branches\":%d,\"calls\":%d}",
                (int)s->after.instructions - (int)s->before.instructions,
                (int)s->after.branches - (int)s->before.branches,
                (int)s->after.calls - (int)s->before.calls);
        const char *status = s->omission ? "omitted_during_lowering" :
                             s->after.instructions ? "observed_in_final_ir" : "unobserved_in_final_ir";
        const char *reason = s->omission ? s->omission : s->after.branches ?
            "A conditional check remains. condition_ir shows the predicate LLVM retained." : s->after.calls ?
            "At least one tagged operation remains as a call in final IR." :
            s->after.instructions ? "At least one tagged instruction remains without an associated branch or call." :
            "No tagged instruction remains. Inlining, merging, removal or metadata loss can cause this; no runtime elimination is inferred.";
        fputs(",\"status\":", out); still_diag_json_string(out, status);
        fputs(",\"reason\":", out); still_diag_json_string(out, reason);
        fputc('}', out);
    }
    fputs("\n  ]\n}\n", out);
    int failed = ferror(out) != 0;
    if (fclose(out) != 0) failed = 1;
    if (failed || rename(tmp, rpath) != 0) {
        unlink(tmp);
        if (err_buf && err_cap) snprintf(err_buf, err_cap, "writing optimization report failed");
        return 0;
    }
    return 1;
}

static const char *iface_type_name(Arena *a, const MirType *t) {
    if (!t) return "void";
    if (t->kind == MIR_TY_STRUCT || t->kind == MIR_TY_ENUM)
        return t->name ? t->name : "record";
    if (t->kind == MIR_TY_VIEW_SLICE && t->inner) {
        const char *in = iface_type_name(a, t->inner);
        size_t n = strlen(in) + 4;
        char *b = arena_alloc(a, n);
        snprintf(b, n, "[]%s", in);
        return b;
    }
    if (t->kind == MIR_TY_ARRAY && t->inner) {
        const char *in = iface_type_name(a, t->inner);
        size_t n = strlen(in) + 32;
        char *b = arena_alloc(a, n);
        snprintf(b, n, "[%llu]%s", (unsigned long long)t->array_len, in);
        return b;
    }
    if (t->kind == MIR_TY_RAW_PTR && t->inner) {
        const char *in = iface_type_name(a, t->inner);
        size_t n = strlen(in) + 4;
        char *b = arena_alloc(a, n);
        snprintf(b, n, "%s*", in);
        return b;
    }
    return mir_type_kind_name(t->kind);
}

int wky_mir_emit_interface(MirCodegen *cg, const char *path, char *err_buf, size_t err_cap) {
    if (!path) return 1;
    size_t tsz = strlen(path) + 8;
    char *tmp = arena_alloc(cg->arena, tsz);
    snprintf(tmp, tsz, "%s.XXXXXX", path);
    int fd = mkstemp(tmp);
    FILE *out = fd < 0 ? NULL : fdopen(fd, "w");
    if (!out) {
        int e = errno;
        if (fd >= 0) { close(fd); unlink(tmp); }
        if (err_buf && err_cap) snprintf(err_buf, err_cap, "cannot write module interface '%s': %s", path, strerror(e));
        return 0;
    }
    fputs("{\n  \"schema_version\":1,\n  \"still_version\":", out);
    still_diag_json_string(out, STILL_VERSION);
    fputs(",\n  \"target\":", out);
    still_diag_json_string(out, LLVMGetTarget(cg->mod));
    fputs(",\n  \"module\":", out);
    still_diag_json_string(out, cg->opts && cg->opts->source_file ? cg->opts->source_file : "");
    fputs(",\n  \"source_hash\":", out);
    still_diag_json_string(out, cg->opts && cg->opts->source_hash_hex ? cg->opts->source_hash_hex : "");
    fprintf(out, ",\n  \"runtime\":{\"mode\":\"%s\",\"uses_print\":%s},\n  \"dependencies\":[",
            (cg->opts && cg->opts->runtime_external) ? "external" : "embed",
            cg->mir->uses_print ? "true" : "false");
    if (cg->opts) {
        for (size_t i = 0; i < cg->opts->import_dep_count; ++i) {
            if (i) fputc(',', out);
            still_diag_json_string(out, cg->opts->import_deps[i]);
        }
    }
    fputs("],\n  \"public_functions\":[", out);
    /* Reverse declaration order to match source order deterministically */
    uint32_t fc = 0;
    for (const MirFunc *fn = cg->mir->funcs; fn; fn = fn->next) fc++;
    const MirFunc **farr = fc ? arena_alloc(cg->arena, sizeof(*farr) * fc) : NULL;
    { uint32_t i = fc; for (const MirFunc *fn = cg->mir->funcs; fn; fn = fn->next) farr[--i] = fn; }
    int first = 1;
    for (uint32_t i = 0; i < fc; ++i) {
        const MirFunc *fn = farr[i];
        if (!fn->is_pub || fn->is_extern) continue;
        if (!first) fputc(',', out); first = 0;
        fputs("{\"name\":", out); still_diag_json_string(out, fn->name);
        fprintf(out, ",\"c_abi\":%s,\"unsafe\":%s,\"boundary\":%s,\"ret\":",
                fn->is_c_abi ? "true" : "false",
                fn->is_unsafe ? "true" : "false",
                fn->assurance.is_boundary ? "true" : "false");
        still_diag_json_string(out, iface_type_name(cg->arena, fn->ret_type));
        fputs(",\"params\":[", out);
        for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
            if (pi) fputc(',', out);
            still_diag_json_string(out, iface_type_name(cg->arena, fn->params[pi].type));
        }
        fputs("]}", out);
    }
    fputs("],\n  \"public_structs\":[", out);
    uint32_t sc = 0;
    for (const MirStruct *s = cg->mir->structs; s; s = s->next) sc++;
    const MirStruct **sarr = sc ? arena_alloc(cg->arena, sizeof(*sarr) * sc) : NULL;
    { uint32_t i = sc; for (const MirStruct *s = cg->mir->structs; s; s = s->next) sarr[--i] = s; }
    first = 1;
    for (uint32_t i = 0; i < sc; ++i) {
        const MirStruct *s = sarr[i];
        if (!s->is_pub) continue;
        if (!first) fputc(',', out); first = 0;
        fputs("{\"name\":", out); still_diag_json_string(out, s->name);
        fprintf(out, ",\"c_layout\":%s,\"c_union\":%s,\"packed\":%s,\"opaque\":%s,\"unique\":%s,\"view\":%s,\"align\":%u,\"fields\":[",
                s->is_c_layout ? "true" : "false", s->is_c_union ? "true" : "false",
                s->is_packed ? "true" : "false", s->is_opaque ? "true" : "false",
                s->is_unique ? "true" : "false", s->is_view ? "true" : "false",
                s->align_bytes);
        for (uint32_t fi = 0; fi < s->field_count; ++fi) {
            if (fi) fputc(',', out);
            fputs("{\"name\":", out); still_diag_json_string(out, s->fields[fi].name);
            fprintf(out, ",\"pub\":%s,\"type\":", s->fields[fi].is_pub ? "true" : "false");
            still_diag_json_string(out, iface_type_name(cg->arena, s->fields[fi].type));
            fputc('}', out);
        }
        fputs("]}", out);
    }
    fputs("],\n  \"public_enums\":[", out);
    uint32_t ec = 0;
    for (const MirEnum *e = cg->mir->enums; e; e = e->next) ec++;
    const MirEnum **earr = ec ? arena_alloc(cg->arena, sizeof(*earr) * ec) : NULL;
    { uint32_t i = ec; for (const MirEnum *e = cg->mir->enums; e; e = e->next) earr[--i] = e; }
    first = 1;
    for (uint32_t i = 0; i < ec; ++i) {
        const MirEnum *e = earr[i];
        if (!e->is_pub) continue;
        if (!first) fputc(',', out); first = 0;
        fputs("{\"name\":", out); still_diag_json_string(out, e->name);
        fputs(",\"variants\":[", out);
        for (uint32_t vi = 0; vi < e->variant_count; ++vi) {
            if (vi) fputc(',', out);
            still_diag_json_string(out, e->variants[vi].name);
        }
        fputs("]}", out);
    }
    fputs("]\n}\n", out);
    int failed = ferror(out) != 0;
    if (fclose(out) != 0) failed = 1;
    if (failed || rename(tmp, path) != 0) {
        unlink(tmp);
        if (err_buf && err_cap) snprintf(err_buf, err_cap, "writing module interface '%s' failed", path);
        return 0;
    }
    return 1;
}
