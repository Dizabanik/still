#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#include "still/spec_binder.h"
#include "support/sha256.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t align_up(uint64_t v, uint64_t a) {
    return a ? ((v + a - 1u) & ~(a - 1u)) : v;
}

static int mir_type_abi_sa(const MirModule *mod, const MirType *t,
                           uint64_t *size_out, uint64_t *align_out, uint32_t depth) {
    if (!t || depth > 32) return 0;
    switch (t->kind) {
    case MIR_TY_BOOL:
    case MIR_TY_I8:
    case MIR_TY_U8:   *size_out = 1; *align_out = 1; return 1;
    case MIR_TY_I16:
    case MIR_TY_U16:  *size_out = 2; *align_out = 2; return 1;
    case MIR_TY_CHAR:
    case MIR_TY_I32:
    case MIR_TY_U32:
    case MIR_TY_F32:
    case MIR_TY_ENUM:
    case MIR_TY_FAULT:*size_out = 4; *align_out = 4; return 1;
    case MIR_TY_I64:
    case MIR_TY_U64:
    case MIR_TY_F64:
    case MIR_TY_OWNER:
    case MIR_TY_HEAP:
    case MIR_TY_SHARED:
    case MIR_TY_ATOMIC_SHARED:
    case MIR_TY_VIEW_REF:
    case MIR_TY_RAW_PTR:
    case MIR_TY_CALLBACK:
        *size_out = 8; *align_out = 8; return 1;
    case MIR_TY_I128:
    case MIR_TY_U128:
        *size_out = 16; *align_out = 16; return 1;
    case MIR_TY_ATOMIC:
        return mir_type_abi_sa(mod, t->inner, size_out, align_out, depth + 1);
    case MIR_TY_VIEW_SLICE:
        *size_out = 16; *align_out = 8; return 1;
    case MIR_TY_VEC:
        *size_out = 24; *align_out = 8; return 1;
    case MIR_TY_ARRAY: {
        uint64_t es = 0, ea = 0;
        if (!mir_type_abi_sa(mod, t->inner, &es, &ea, depth + 1)) return 0;
        *size_out = es * t->array_len;
        *align_out = ea;
        return 1;
    }
    case MIR_TY_STRUCT: {
        const MirStruct *s = mir_find_struct(mod, t->name);
        if (!s || s->is_opaque) return 0;
        uint64_t off = 0, max_a = 1, max_sz = 0;
        for (uint32_t i = 0; i < s->field_count; ++i) {
            uint64_t fs = 0, fa = 0;
            if (!mir_type_abi_sa(mod, s->fields[i].type, &fs, &fa, depth + 1)) return 0;
            if (s->is_packed) fa = 1;
            if (s->is_c_union) {
                if (fs > max_sz) max_sz = fs;
            } else {
                off = align_up(off, fa) + fs;
            }
            if (fa > max_a) max_a = fa;
        }
        if (s->align_bytes > max_a) max_a = s->align_bytes;
        uint64_t raw = s->is_c_union ? max_sz : off;
        *size_out = align_up(raw, max_a);
        *align_out = max_a;
        return 1;
    }
    default:
        return 0;
    }
}

int wky_abi_compute_layout(const MirModule *mod, const MirStruct *st, WkyAbiLayout *out) {
    if (!mod || !st || !out || st->is_opaque || st->field_count > 64) return 0;
    memset(out, 0, sizeof(*out));
    out->struct_name = st->name;
    out->field_count = st->field_count;
    uint64_t off = 0, max_a = 1, data_bytes = 0;
    for (uint32_t i = 0; i < st->field_count; ++i) {
        uint64_t fs = 0, fa = 0;
        if (!mir_type_abi_sa(mod, st->fields[i].type, &fs, &fa, 0)) return 0;
        off = align_up(off, fa);
        out->field_offsets[i] = (uint32_t)off;
        off += fs;
        data_bytes += fs;
        if (fa > max_a) max_a = fa;
    }
    out->align = max_a;
    out->total_size = align_up(off, max_a);
    out->pad_bytes = out->total_size >= data_bytes ? (out->total_size - data_bytes) : 0;
    return 1;
}

static int type_has_secret_rec(const MirType *t, uint32_t depth) {
    if (!t || depth > 32) return 0;
    if (t->is_secret) return 1;
    return type_has_secret_rec(t->inner, depth + 1) || type_has_secret_rec(t->error, depth + 1);
}

static int str_eq_opt(const char *a, const char *b) {
    if (!a && !b) return 1;
    if (!a || !b) return 0;
    return !strcmp(a, b);
}

WkyBindStatus wky_spec_bind_modules(Arena *arena,
                                    const MirModule *spec_mod,
                                    const MirModule *impl_mod,
                                    WkyBindReport *report_out,
                                    char *err_buf, size_t err_cap) {
    (void)arena;
    WkyBindReport rep;
    memset(&rep, 0, sizeof(rep));

    char *digest_buf = NULL;
    size_t digest_sz = 0;
    FILE *df = open_memstream(&digest_buf, &digest_sz);
    if (!df) {
        snprintf(err_buf, err_cap, "open_memstream failed in spec_binder");
        return WKY_BIND_ABI_MISMATCH;
    }
    fprintf(df, "wky_spec_bind v%u cpc=%s\n", WKY_MIR_CHECKER_VERSION, WKY_CPC_TREE_SHA256);

    /* 1. Value-ABI & opaque-module `(Inv_M, View_M)` simulation checks on structs. */
    for (const MirStruct *ss = spec_mod->structs; ss; ss = ss->next) {
        const MirStruct *is = mir_find_struct(impl_mod, ss->name);
        if (!is) {
            fclose(df); free(digest_buf);
            snprintf(err_buf, err_cap, "spec-binder: impl missing exported struct '%s'", ss->name);
            return WKY_BIND_MISSING_EXPORT;
        }
        if (ss->is_opaque) {
            /* Module-level Reynolds existential simulation: require `@inv(...)` on impl state. */
            if (!is->inv_expr) {
                fclose(df); free(digest_buf);
                snprintf(err_buf, err_cap,
                         "spec-binder: opaque module '%s' lacks required @inv(...) state invariant (Inv_M)",
                         ss->name);
                return WKY_BIND_SIMULATION_MISSING;
            }
            rep.opaque_modules_checked++;
            fprintf(df, "opaque %s inv=%s\n", ss->name, is->inv_expr);
            continue;
        }
        if (ss->align_bytes && is->align_bytes < ss->align_bytes) {
            fclose(df); free(digest_buf);
            snprintf(err_buf, err_cap,
                     "spec-binder: struct '%s' @align(%u) downgraded to %u (cache-line false-sharing violation)",
                     ss->name, ss->align_bytes, is->align_bytes);
            return WKY_BIND_ABI_MISMATCH;
        }
        if (ss->is_unique && !is->is_unique) {
            fclose(df); free(digest_buf);
            snprintf(err_buf, err_cap,
                     "spec-binder: struct '%s' dropped `unique` ownership qualifier required by spec",
                     ss->name);
            return WKY_BIND_ABI_MISMATCH;
        }
        if (ss->is_view != is->is_view) {
            fclose(df); free(digest_buf);
            snprintf(err_buf, err_cap,
                     "spec-binder: struct '%s' `view` qualifier mismatch against spec",
                     ss->name);
            return WKY_BIND_ABI_MISMATCH;
        }
        if (ss->is_c_layout || is->is_c_layout) {
            if (!ss->is_c_layout || !is->is_c_layout) {
                fclose(df); free(digest_buf);
                snprintf(err_buf, err_cap, "spec-binder: @c_layout mismatch on struct '%s'", ss->name);
                return WKY_BIND_ABI_MISMATCH;
            }
            for (uint32_t fi = 0; fi < is->field_count; ++fi) {
                if (type_has_secret_rec(is->fields[fi].type, 0)) {
                    fclose(df); free(digest_buf);
                    snprintf(err_buf, err_cap,
                             "spec-binder: secret<T> field '%s.%s' forbidden on Value-ABI boundary",
                             is->name, is->fields[fi].name);
                    return WKY_BIND_ABI_MISMATCH;
                }
            }
            WkyAbiLayout sl, il;
            if (!wky_abi_compute_layout(spec_mod, ss, &sl) ||
                !wky_abi_compute_layout(impl_mod, is, &il)) {
                fclose(df); free(digest_buf);
                snprintf(err_buf, err_cap,
                         "spec-binder: cannot compute Value-ABI layout for '%s'", ss->name);
                return WKY_BIND_ABI_MISMATCH;
            }
            if (sl.total_size != il.total_size || sl.align != il.align ||
                sl.field_count != il.field_count || sl.pad_bytes != il.pad_bytes) {
                fclose(df); free(digest_buf);
                snprintf(err_buf, err_cap,
                         "spec-binder: Value-ABI layout mismatch for '%s' (size %llu/%llu align %llu/%llu pad %llu/%llu)",
                         ss->name,
                         (unsigned long long)sl.total_size, (unsigned long long)il.total_size,
                         (unsigned long long)sl.align, (unsigned long long)il.align,
                         (unsigned long long)sl.pad_bytes, (unsigned long long)il.pad_bytes);
                return WKY_BIND_ABI_MISMATCH;
            }
            for (uint32_t fi = 0; fi < sl.field_count; ++fi) {
                if (sl.field_offsets[fi] != il.field_offsets[fi] ||
                    !mir_types_equal(ss->fields[fi].type, is->fields[fi].type)) {
                    fclose(df); free(digest_buf);
                    snprintf(err_buf, err_cap,
                             "spec-binder: field %u ('%s') layout/type mismatch in '%s' (off %u vs %u)",
                             fi, ss->fields[fi].name, ss->name,
                             sl.field_offsets[fi], il.field_offsets[fi]);
                    return WKY_BIND_ABI_MISMATCH;
                }
            }
            if (ss->inv_expr && !str_eq_opt(ss->inv_expr, is->inv_expr)) {
                fclose(df); free(digest_buf);
                snprintf(err_buf, err_cap,
                         "spec-binder: @inv(...) mismatch on @c_layout struct '%s'", ss->name);
                return WKY_BIND_ABI_MISMATCH;
            }
            rep.abi_structs_checked++;
            fprintf(df, "abi %s sz=%llu al=%llu pad=%llu\n",
                    ss->name,
                    (unsigned long long)il.total_size,
                    (unsigned long long)il.align,
                    (unsigned long long)il.pad_bytes);
        } else {
            if (ss->inv_expr && !str_eq_opt(ss->inv_expr, is->inv_expr)) {
                fclose(df); free(digest_buf);
                snprintf(err_buf, err_cap,
                         "spec-binder: refined type @inv(...) mismatch on struct '%s'", ss->name);
                return WKY_BIND_ABI_MISMATCH;
            }
            if (!ss->is_opaque && ss->field_count > 0) {
                if (ss->field_count != is->field_count) {
                    fclose(df); free(digest_buf);
                    snprintf(err_buf, err_cap,
                             "spec-binder: struct '%s' field count mismatch (%u in spec vs %u in impl)",
                             ss->name, ss->field_count, is->field_count);
                    return WKY_BIND_ABI_MISMATCH;
                }
                for (uint32_t fi = 0; fi < ss->field_count; ++fi) {
                    if (strcmp(ss->fields[fi].name, is->fields[fi].name) != 0 ||
                        !mir_types_equal(ss->fields[fi].type, is->fields[fi].type)) {
                        fclose(df); free(digest_buf);
                        snprintf(err_buf, err_cap,
                                 "spec-binder: struct '%s' field %u ('%s') mismatch against spec",
                                 ss->name, fi, ss->fields[fi].name);
                        return WKY_BIND_ABI_MISMATCH;
                    }
                }
            }
        }
    }

    /* 2. Function signature, access-mode, origin-clause, and assurance tuple binding. */
    for (const MirFunc *sf = spec_mod->funcs; sf; sf = sf->next) {
        if (!sf->is_pub && !sf->assurance.is_boundary) continue;
        const MirFunc *im = mir_find_func(impl_mod, sf->name);
        if (!im) {
            fclose(df); free(digest_buf);
            snprintf(err_buf, err_cap, "spec-binder: impl missing exported boundary '%s'", sf->name);
            return WKY_BIND_MISSING_EXPORT;
        }
        if (sf->param_count != im->param_count || !mir_types_equal(sf->ret_type, im->ret_type)) {
            fclose(df); free(digest_buf);
            snprintf(err_buf, err_cap, "spec-binder: signature arity/return mismatch on '%s'", sf->name);
            return WKY_BIND_SIGNATURE_MISMATCH;
        }
        for (uint32_t pi = 0; pi < sf->param_count; ++pi) {
            if (sf->params[pi].mode != im->params[pi].mode ||
                !mir_types_equal(sf->params[pi].type, im->params[pi].type) ||
                strcmp(sf->params[pi].name, im->params[pi].name) != 0) {
                fclose(df); free(digest_buf);
                snprintf(err_buf, err_cap,
                         "spec-binder: parameter %u mismatch on '%s' (%s vs %s)",
                         pi, sf->name, sf->params[pi].name, im->params[pi].name);
                return WKY_BIND_SIGNATURE_MISMATCH;
            }
        }
        if (sf->has_explicit_from != im->has_explicit_from ||
            sf->from_dep_count != im->from_dep_count ||
            sf->holds_dep_count != im->holds_dep_count) {
            fclose(df); free(digest_buf);
            snprintf(err_buf, err_cap, "spec-binder: origin contract mismatch on '%s'", sf->name);
            return WKY_BIND_SIGNATURE_MISMATCH;
        }
        for (uint32_t i = 0; i < sf->from_dep_count; ++i) {
            if (sf->from_deps[i].param_index != im->from_deps[i].param_index) {
                fclose(df); free(digest_buf);
                snprintf(err_buf, err_cap, "spec-binder: from(...) mismatch on '%s'", sf->name);
                return WKY_BIND_SIGNATURE_MISMATCH;
            }
        }
        for (uint32_t i = 0; i < sf->holds_dep_count; ++i) {
            if (sf->holds_deps[i].dst_param != im->holds_deps[i].dst_param ||
                sf->holds_deps[i].src_param != im->holds_deps[i].src_param) {
                fclose(df); free(digest_buf);
                snprintf(err_buf, err_cap, "spec-binder: holds(...) mismatch on '%s'", sf->name);
                return WKY_BIND_SIGNATURE_MISMATCH;
            }
        }
        const MirAssurance *sa = &sf->assurance, *ia = &im->assurance;
        if (!str_eq_opt(sf->requires_expr, im->requires_expr) ||
            !str_eq_opt(sf->ensures_expr, im->ensures_expr) ||
            !str_eq_opt(sf->ensures_ok_expr, im->ensures_ok_expr) ||
            !str_eq_opt(sf->ensures_err_expr, im->ensures_err_expr) ||
            !str_eq_opt(sf->unique_mod_expr, im->unique_mod_expr) ||
            !str_eq_opt(sa->logical_size_fn, ia->logical_size_fn) ||
            !str_eq_opt(sa->proof_shard, ia->proof_shard) ||
            sa->is_deterministic != ia->is_deterministic ||
            sa->is_total != ia->is_total ||
            (sa->is_noalloc && !ia->is_noalloc) ||
            sa->is_no_abort != ia->is_no_abort ||
            sa->is_fallible_alloc != ia->is_fallible_alloc ||
            sa->is_strong_fault_rollback != ia->is_strong_fault_rollback ||
            sa->is_nondeterministic != ia->is_nondeterministic ||
            sa->is_secret != ia->is_secret ||
            sa->is_lemma != ia->is_lemma ||
            (ia->is_draft && !sa->is_draft) ||
            (ia->has_unsafe && !sa->has_unsafe) ||
            (ia->has_unverified_ffi && !sa->has_unverified_ffi) ||
            (ia->is_abort_on_oom && !sa->is_abort_on_oom) ||
            (ia->effect_mask & ~sa->effect_mask) != 0 ||
            (sa->has_space_bounds &&
             (!ia->has_space_bounds ||
              ia->space_c1 > sa->space_c1 || ia->space_c2 > sa->space_c2 || ia->space_c0 > sa->space_c0)) ||
            (sa->max_depth && (!ia->max_depth || ia->max_depth > sa->max_depth)) ||
            (sa->max_stack_bytes && (!ia->max_stack_bytes || ia->max_stack_bytes > sa->max_stack_bytes)) ||
            (sa->has_lock_level && (!ia->has_lock_level || ia->lock_level > sa->lock_level)) ||
            !str_eq_opt(sa->linearizable_state, ia->linearizable_state) ||
            (sa->progress_class == WKY_PROG_WAIT_FREE && ia->progress_class != WKY_PROG_WAIT_FREE) ||
            (sa->progress_class == WKY_PROG_LOCK_FREE &&
             ia->progress_class != WKY_PROG_WAIT_FREE && ia->progress_class != WKY_PROG_LOCK_FREE) ||
            (sa->progress_class == WKY_PROG_SHARDED &&
             (ia->progress_class == WKY_PROG_NONE ||
              (ia->progress_class == WKY_PROG_SHARDED && ia->progress_shards < sa->progress_shards))) ||
            !str_eq_opt(sa->shard_struct_name, ia->shard_struct_name) ||
            (sa->is_certified_binary && !ia->is_certified_binary) ||
            (ia->is_asm_verified && !sa->is_asm_verified) ||
            (sa->is_asm_verified && (!ia->is_asm_verified ||
                !str_eq_opt(sa->asm_verified_arch, ia->asm_verified_arch) ||
                !str_eq_opt(sa->asm_verified_hex, ia->asm_verified_hex)))) {
            fclose(df); free(digest_buf);
            snprintf(err_buf, err_cap,
                     "spec-binder: Assurance Tuple or contract mismatch on '%s'", sf->name);
            return WKY_BIND_ASSURANCE_MISMATCH;
        }
        rep.bound_funcs++;
        fprintf(df, "fn %s params=%u eff=0x%x space=%d:%llu:%llu:%llu certbin=%d asmv=%d\n",
                sf->name, sf->param_count, ia->effect_mask,
                ia->has_space_bounds,
                (unsigned long long)ia->space_c1,
                (unsigned long long)ia->space_c2,
                (unsigned long long)ia->space_c0,
                ia->is_certified_binary, ia->is_asm_verified);
    }

    /* 3. Closed-world public export boundary: reject extra `pub` / `@boundary` functions in
     *    impl that are not declared in spec (private helper `fn`s remain 100% fluid). */
    for (const MirFunc *im = impl_mod->funcs; im; im = im->next) {
        if (!im->is_pub && !im->assurance.is_boundary) continue;
        const MirFunc *sf = mir_find_func(spec_mod, im->name);
        if (!sf || (!sf->is_pub && !sf->assurance.is_boundary)) {
            fclose(df); free(digest_buf);
            snprintf(err_buf, err_cap,
                     "spec-binder: impl exports undeclared public/boundary function '%s' not present in spec (closed-world export boundary violation)",
                     im->name);
            return WKY_BIND_SIGNATURE_MISMATCH;
        }
    }

    fclose(df);
    still_sha256_hex((const unsigned char *)digest_buf, digest_sz, rep.abi_digest_hex);
    free(digest_buf);
    if (report_out) *report_out = rep;
    return WKY_BIND_OK;
}

static const char *c_type_name(const MirModule *mod, const MirType *t, char buf[128]) {
    if (!t) return "void";
    switch (t->kind) {
    case MIR_TY_VOID: return "void";
    case MIR_TY_BOOL: return "_Bool";
    case MIR_TY_I8:   return "int8_t";
    case MIR_TY_I16:  return "int16_t";
    case MIR_TY_I32:  return "int32_t";
    case MIR_TY_I64:  return "int64_t";
    case MIR_TY_I128: return "__int128";
    case MIR_TY_U8:   return "uint8_t";
    case MIR_TY_U16:  return "uint16_t";
    case MIR_TY_U32:  return "uint32_t";
    case MIR_TY_U64:  return "uint64_t";
    case MIR_TY_U128: return "unsigned __int128";
    case MIR_TY_F32:  return "float";
    case MIR_TY_F64:  return "double";
    case MIR_TY_STRUCT:
        if (mod && t->name) {
            const MirStruct *s = mir_find_struct(mod, t->name);
            if (s && s->is_c_layout && !s->is_opaque) {
                snprintf(buf, 128, "__wky_abi_%s", s->name);
                return buf;
            }
        }
        return "void";
    case MIR_TY_OWNER:
    case MIR_TY_HEAP:
    case MIR_TY_VIEW_REF:
    case MIR_TY_RAW_PTR:
        return "void *";
    default:
        return "uint64_t";
    }
}

static int param_is_ptr_abi(const MirParam *p) {
    return p->mode == MIR_MODE_MUT || p->mode == MIR_MODE_OUT ||
           (p->type &&
            (p->type->kind == MIR_TY_VIEW_REF ||
             p->type->kind == MIR_TY_OWNER ||
             p->type->kind == MIR_TY_RAW_PTR));
}

int wky_emit_c_entrypoint_shells(const MirModule *mod, const char *out_path,
                                 char *err_buf, size_t err_cap) {
    FILE *f = fopen(out_path, "w");
    if (!f) {
        snprintf(err_buf, err_cap, "cannot write C entrypoint shell '%s'", out_path);
        return 0;
    }
    fputs("/* Auto-generated by still wky-spec-binder: hardened extern \"C\" shells.\n"
          " * Enforces requires(true) at raw C ABI via NULL checks, overflow-safe\n"
          " * pairwise disjointness, 1-bit atomic reentrancy guards, and zeroed\n"
          " * outbound padding. */\n"
          "#include <stdatomic.h>\n"
          "#include <stddef.h>\n"
          "#include <stdint.h>\n"
          "#include <stdlib.h>\n"
          "#include <string.h>\n\n"
          "static inline int __wky_ranges_disjoint(const void *a, size_t an,\n"
          "                                        const void *b, size_t bn) {\n"
          "    uintptr_t ua = (uintptr_t)a, ub = (uintptr_t)b;\n"
          "    if (ua > UINTPTR_MAX - an || ub > UINTPTR_MAX - bn) return 0;\n"
          "    return (ua + an <= ub) || (ub + bn <= ua);\n"
          "}\n\n", f);

    for (const MirStruct *s = mod->structs; s; s = s->next) {
        if (!s->is_c_layout || s->is_opaque) continue;
        WkyAbiLayout lay;
        if (!wky_abi_compute_layout(mod, s, &lay)) continue;
        fprintf(f, "typedef struct { _Alignas(%llu) uint8_t bytes[%llu]; } __wky_abi_%s;\n",
                (unsigned long long)(lay.align ? lay.align : 1u),
                (unsigned long long)(lay.total_size ? lay.total_size : 1u),
                s->name);
        fprintf(f, "static inline void __wky_zero_pad_%s(void *ptr) {\n", s->name);
        uint64_t cursor = 0;
        for (uint32_t i = 0; i < s->field_count; ++i) {
            uint64_t fs = 0, fa = 0;
            if (!mir_type_abi_sa(mod, s->fields[i].type, &fs, &fa, 0)) continue;
            if (lay.field_offsets[i] > cursor) {
                fprintf(f, "    memset((uint8_t *)ptr + %llu, 0, %llu);\n",
                        (unsigned long long)cursor,
                        (unsigned long long)(lay.field_offsets[i] - cursor));
            }
            cursor = lay.field_offsets[i] + fs;
        }
        if (lay.total_size > cursor) {
            fprintf(f, "    memset((uint8_t *)ptr + %llu, 0, %llu);\n",
                    (unsigned long long)cursor,
                    (unsigned long long)(lay.total_size - cursor));
        }
        fputs("}\n\n", f);
    }

    char rtbuf[128], ptbuf[128];
    for (const MirFunc *fn = mod->funcs; fn; fn = fn->next) {
        if (!fn->is_pub && !fn->assurance.is_boundary) continue;
        const char *rt = c_type_name(mod, fn->ret_type, rtbuf);
        int is_void = (fn->ret_type && fn->ret_type->kind == MIR_TY_VOID);
        fprintf(f, "extern %s %s(", rt, fn->name);
        for (uint32_t i = 0; i < fn->param_count; ++i) {
            if (i) fputs(", ", f);
            int by_ptr = (fn->params[i].mode == MIR_MODE_MUT || fn->params[i].mode == MIR_MODE_OUT);
            const char *pt = c_type_name(mod, fn->params[i].type, ptbuf);
            if (by_ptr) fprintf(f, "%s *%s", pt, fn->params[i].name);
            else fprintf(f, "%s %s", pt, fn->params[i].name);
        }
        if (!fn->param_count) fputs("void", f);
        fputs(");\n", f);

        fprintf(f, "static _Atomic int __wky_reent_%s = 0;\n", fn->name);
        fprintf(f, "%s __wky_c_entry_%s(", rt, fn->name);
        for (uint32_t i = 0; i < fn->param_count; ++i) {
            if (i) fputs(", ", f);
            int by_ptr = (fn->params[i].mode == MIR_MODE_MUT || fn->params[i].mode == MIR_MODE_OUT);
            const char *pt = c_type_name(mod, fn->params[i].type, ptbuf);
            if (by_ptr) fprintf(f, "%s *%s", pt, fn->params[i].name);
            else fprintf(f, "%s %s", pt, fn->params[i].name);
        }
        if (!fn->param_count) fputs("void", f);
        fputs(") {\n", f);
        fprintf(f, "    if (atomic_exchange_explicit(&__wky_reent_%s, 1, memory_order_acquire)) abort();\n", fn->name);
        for (uint32_t i = 0; i < fn->param_count; ++i) {
            if (param_is_ptr_abi(&fn->params[i]))
                fprintf(f, "    if (!%s) { atomic_store_explicit(&__wky_reent_%s, 0, memory_order_release); abort(); }\n",
                        fn->params[i].name, fn->name);
        }
        /* Pairwise disjointness: every MUT/OUT pointer must be disjoint from every other pointer param. */
        for (uint32_t i = 0; i < fn->param_count; ++i) {
            if (!param_is_ptr_abi(&fn->params[i])) continue;
            int iw = (fn->params[i].mode == MIR_MODE_MUT || fn->params[i].mode == MIR_MODE_OUT);
            for (uint32_t j = i + 1; j < fn->param_count; ++j) {
                if (!param_is_ptr_abi(&fn->params[j])) continue;
                int jw = (fn->params[j].mode == MIR_MODE_MUT || fn->params[j].mode == MIR_MODE_OUT);
                if (!iw && !jw) continue;
                uint64_t si = 8, ai = 8, sj = 8, aj = 8;
                (void)mir_type_abi_sa(mod, fn->params[i].type, &si, &ai, 0);
                (void)mir_type_abi_sa(mod, fn->params[j].type, &sj, &aj, 0);
                fprintf(f, "    if (!__wky_ranges_disjoint(%s, %llu, %s, %llu)) { atomic_store_explicit(&__wky_reent_%s, 0, memory_order_release); abort(); }\n",
                        fn->params[i].name, (unsigned long long)si,
                        fn->params[j].name, (unsigned long long)sj,
                        fn->name);
            }
        }
        if (is_void) {
            fprintf(f, "    %s(", fn->name);
        } else {
            fprintf(f, "    %s __ret = %s(", rt, fn->name);
        }
        for (uint32_t i = 0; i < fn->param_count; ++i) {
            if (i) fputs(", ", f);
            fputs(fn->params[i].name, f);
        }
        fputs(");\n", f);
        for (uint32_t i = 0; i < fn->param_count; ++i) {
            if ((fn->params[i].mode == MIR_MODE_MUT || fn->params[i].mode == MIR_MODE_OUT) &&
                fn->params[i].type && fn->params[i].type->kind == MIR_TY_STRUCT) {
                const MirStruct *st = mir_find_struct(mod, fn->params[i].type->name);
                if (st && st->is_c_layout && !st->is_opaque)
                    fprintf(f, "    __wky_zero_pad_%s(%s);\n", st->name, fn->params[i].name);
            }
        }
        fprintf(f, "    atomic_store_explicit(&__wky_reent_%s, 0, memory_order_release);\n", fn->name);
        if (!is_void) fputs("    return __ret;\n", f);
        fputs("}\n\n", f);
    }

    if (fclose(f) != 0) {
        snprintf(err_buf, err_cap, "failed closing C entrypoint shell '%s'", out_path);
        return 0;
    }
    return 1;
}
