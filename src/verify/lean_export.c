#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#include "still/lean_export.h"
#include "still/delta_expr.h"
#include "support/sha256.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const char *lean_type_str(const MirType *t, char buf[64]) {
    if (!t) return "Unit";
    switch (t->kind) {
    case MIR_TY_VOID:     return "Unit";
    case MIR_TY_BOOL:     return "Bool";
    case MIR_TY_MATH_INT: return "Int";
    case MIR_TY_I8:       return "Int8";
    case MIR_TY_I16:      return "Int16";
    case MIR_TY_I32:      return "Int32";
    case MIR_TY_I64:      return "Int64";
    case MIR_TY_U8:       return "BitVec 8";
    case MIR_TY_U16:      return "BitVec 16";
    case MIR_TY_U32:      return "BitVec 32";
    case MIR_TY_U64:      return "BitVec 64";
    default:
        snprintf(buf, 64, "BitVec 64");
        return buf;
    }
}

static void emit_lean_val(FILE *f, const DxNode *n) {
    if (!n) { fputs("0", f); return; }
    switch (n->kind) {
    case DX_BOOL:
        fputs(n->uval ? "true" : "false", f);
        break;
    case DX_INT:
        if (n->sort.kind == DX_SORT_INT) {
            fprintf(f, "%llu", (unsigned long long)n->uval);
        } else if (n->sort.is_signed) {
            uint32_t w = n->sort.width ? n->sort.width : 64u;
            fprintf(f, "(%llu : Int%u)", (unsigned long long)n->uval, w);
        } else {
            fprintf(f, "(BitVec.ofNat %u %llu)", n->sort.width ? n->sort.width : 64u,
                    (unsigned long long)n->uval);
        }
        break;
    case DX_VAR:
        fputs(n->name, f);
        break;
    case DX_FIELD:
        emit_lean_val(f, n->lhs);
        fprintf(f, ".%s", n->field);
        break;
    case DX_INDEX:
        emit_lean_val(f, n->lhs);
        fputc('[', f);
        emit_lean_val(f, n->rhs);
        fputc(']', f);
        break;
    case DX_ITE:
        fputs("(if ", f);
        emit_lean_val(f, n->cond);
        fputs(" then ", f);
        emit_lean_val(f, n->lhs);
        fputs(" else ", f);
        emit_lean_val(f, n->rhs);
        fputc(')', f);
        break;
    case DX_UNOP:
        if (n->op == DOP_NOT) { fputs("(!", f); emit_lean_val(f, n->lhs); fputc(')', f); }
        else if (n->op == DOP_BNOT) { fputs("(~~~", f); emit_lean_val(f, n->lhs); fputc(')', f); }
        else { fputs("(-", f); emit_lean_val(f, n->lhs); fputc(')', f); }
        break;
    case DX_BINOP: {
        const char *op = "+";
        switch (n->op) {
        case DOP_BOR:  op = "|||"; break;
        case DOP_BXOR: op = "^^^"; break;
        case DOP_BAND: op = "&&&"; break;
        case DOP_SHL:  op = "<<<"; break;
        case DOP_SHR:  op = ">>>"; break;
        case DOP_ADD:  op = "+"; break;
        case DOP_SUB:  op = "-"; break;
        case DOP_MUL:  op = "*"; break;
        case DOP_DIV:  op = "/"; break;
        case DOP_MOD:  op = "%"; break;
        case DOP_OR:   op = "||"; break;
        case DOP_AND:  op = "&&"; break;
        default:       op = "=="; break;
        }
        fputc('(', f);
        emit_lean_val(f, n->lhs);
        fprintf(f, " %s ", op);
        emit_lean_val(f, n->rhs);
        fputc(')', f);
        break;
    }
    }
}

static void emit_lean_prop(FILE *f, const DxNode *n) {
    if (!n) { fputs("True", f); return; }
    if (n->kind == DX_BOOL) {
        fputs(n->uval ? "True" : "False", f);
        return;
    }
    if (n->kind == DX_UNOP && n->op == DOP_NOT) {
        fputs("(¬ ", f);
        emit_lean_prop(f, n->lhs);
        fputc(')', f);
        return;
    }
    if (n->kind == DX_ITE) {
        fputs("(if ", f);
        emit_lean_val(f, n->cond);
        fputs(" then ", f);
        emit_lean_prop(f, n->lhs);
        fputs(" else ", f);
        emit_lean_prop(f, n->rhs);
        fputc(')', f);
        return;
    }
    if (n->kind == DX_BINOP) {
        if (n->op == DOP_AND) {
            fputc('(', f); emit_lean_prop(f, n->lhs); fputs(" ∧ ", f); emit_lean_prop(f, n->rhs); fputc(')', f);
            return;
        }
        if (n->op == DOP_OR) {
            fputc('(', f); emit_lean_prop(f, n->lhs); fputs(" ∨ ", f); emit_lean_prop(f, n->rhs); fputc(')', f);
            return;
        }
        int is_bv_sgn = (n->lhs && n->lhs->sort.kind == DX_SORT_BV && n->lhs->sort.is_signed);
        if (is_bv_sgn && n->op >= DOP_LT && n->op <= DOP_GE) {
            /* Lean 4 defines BitVec.slt / BitVec.sle (not sgt / sge). */
            int swap = (n->op == DOP_GT || n->op == DOP_GE);
            const char *fn = (n->op == DOP_LT || n->op == DOP_GT) ? "BitVec.slt" : "BitVec.sle";
            fprintf(f, "(%s ", fn);
            emit_lean_val(f, swap ? n->rhs : n->lhs);
            fputs(".toBitVec ", f);
            emit_lean_val(f, swap ? n->lhs : n->rhs);
            fputs(".toBitVec = true)", f);
            return;
        }
        const char *op = "=";
        switch (n->op) {
        case DOP_EQ: op = "="; break;
        case DOP_NE: op = "≠"; break;
        case DOP_LT: op = "<"; break;
        case DOP_LE: op = "≤"; break;
        case DOP_GT: op = ">"; break;
        case DOP_GE: op = "≥"; break;
        default:
            fputc('(', f); emit_lean_val(f, n); fputs(" = true)", f);
            return;
        }
        fputc('(', f);
        emit_lean_val(f, n->lhs);
        fprintf(f, " %s ", op);
        emit_lean_val(f, n->rhs);
        fputc(')', f);
        return;
    }
    fputc('(', f);
    emit_lean_val(f, n);
    fputs(" = true)", f);
}

int wky_emit_lean_challenge(Arena *arena,
                            const MirModule *spec_mod,
                            int only_lean_shards,
                            const char *out_path,
                            char out_digest_hex[65],
                            char *err_buf, size_t err_cap) {
    char *body = NULL;
    size_t body_sz = 0;
    FILE *mf = open_memstream(&body, &body_sz);
    if (!mf) {
        snprintf(err_buf, err_cap, "open_memstream failed in lean_export");
        return 0;
    }
    fprintf(mf, "namespace Whisky.Challenge\n");
    fprintf(mf, "/-- CheckerVersionID: %u cpc_tree=%s -/\n\n",
            WKY_MIR_CHECKER_VERSION, WKY_CPC_TREE_SHA256);

    uint32_t emitted = 0;
    for (const MirFunc *fn = spec_mod->funcs; fn; fn = fn->next) {
        int is_lean = fn->assurance.proof_shard && !strcmp(fn->assurance.proof_shard, "lean");
        if (!only_lean_shards ? !(fn->assurance.is_boundary || is_lean) : !is_lean)
            continue;
        if (fn->ensures_ok_expr || fn->ensures_err_expr) {
            fclose(mf); free(body);
            snprintf(err_buf, err_cap,
                     "lean-export: '%s' uses @ensures_ok/@ensures_err which are not yet supported in Challenge.lean export (fail-closed)",
                     fn->name);
            return 0;
        }

        DxVar pvars[16], qvars[17];
        uint32_t pc = fn->param_count < 16 ? fn->param_count : 16;
        for (uint32_t i = 0; i < pc; ++i) {
            DxSort s;
            if (!dx_sort_from_mir_type(fn->params[i].type, 0, &s))
                s = (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
            pvars[i] = (DxVar){ .name = fn->params[i].name, .sort = s, .mir_type = fn->params[i].type };
        }
        DxSort rs = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
        if (fn->ret_type && fn->ret_type->kind != MIR_TY_VOID)
            dx_sort_from_mir_type(fn->ret_type, 0, &rs);
        memcpy(qvars, pvars, sizeof(DxVar) * pc);
        qvars[pc] = (DxVar){ .name = "ret", .sort = rs, .mir_type = fn->ret_type };

        DxNode *req_n = NULL, *ens_n = NULL;
        int esc = 0;
        const char *req_s = fn->requires_expr ? fn->requires_expr : "true";
        const char *ens_s = fn->ensures_expr ? fn->ensures_expr : "true";
        if (!dx_parse_and_check(arena, spec_mod, req_s, pvars, pc, 0, 0, 1, &req_n, NULL, &esc, err_buf, err_cap) ||
            !dx_parse_and_check(arena, spec_mod, ens_s, qvars, pc + 1, 0, 0, 1, &ens_n, NULL, &esc, err_buf, err_cap)) {
            fclose(mf); free(body);
            return 0;
        }

        char tbuf[64];
        /* Emit .wky source provenance comment for Lean failure diagnostics. */
        fprintf(mf, "-- wky-src: %s:%u:%u fn=%s\n",
                spec_mod->source_file ? spec_mod->source_file : "<wky>",
                fn->line, fn->col ? fn->col : 1u, fn->name);
        /* Emit opaque spec predicate signatures (enforces Challenge/Solution split). */
        fprintf(mf, "def %s_pre", fn->name);
        for (uint32_t i = 0; i < pc; ++i)
            fprintf(mf, " (%s : %s)", fn->params[i].name, lean_type_str(fn->params[i].type, tbuf));
        fputs(" : Prop :=\n  ", mf);
        emit_lean_prop(mf, req_n);
        fputs("\n\n", mf);

        fprintf(mf, "def %s_post", fn->name);
        for (uint32_t i = 0; i < pc; ++i)
            fprintf(mf, " (%s : %s)", fn->params[i].name, lean_type_str(fn->params[i].type, tbuf));
        fprintf(mf, " (ret : %s) : Prop :=\n  ", lean_type_str(fn->ret_type, tbuf));
        emit_lean_prop(mf, ens_n);
        fputs("\n\n", mf);

        fprintf(mf, "def %s_spec_ok (impl :", fn->name);
        for (uint32_t i = 0; i < pc; ++i)
            fprintf(mf, " %s →", lean_type_str(fn->params[i].type, tbuf));
        fprintf(mf, " %s) : Prop :=\n  ∀", lean_type_str(fn->ret_type, tbuf));
        for (uint32_t i = 0; i < pc; ++i)
            fprintf(mf, " (%s : %s)", fn->params[i].name, lean_type_str(fn->params[i].type, tbuf));
        fprintf(mf, ", %s_pre", fn->name);
        for (uint32_t i = 0; i < pc; ++i) fprintf(mf, " %s", fn->params[i].name);
        fprintf(mf, " → %s_post", fn->name);
        for (uint32_t i = 0; i < pc; ++i) fprintf(mf, " %s", fn->params[i].name);
        fprintf(mf, " (impl");
        for (uint32_t i = 0; i < pc; ++i) fprintf(mf, " %s", fn->params[i].name);
        fputs(")\n\n", mf);

        if (!fn->unique_mod_expr) {
            fprintf(mf, "def %s_unique : Prop :=\n  ∀", fn->name);
            for (uint32_t i = 0; i < pc; ++i)
                fprintf(mf, " (%s : %s)", fn->params[i].name, lean_type_str(fn->params[i].type, tbuf));
            fprintf(mf, " (y1 y2 : %s), %s_pre", lean_type_str(fn->ret_type, tbuf), fn->name);
            for (uint32_t i = 0; i < pc; ++i) fprintf(mf, " %s", fn->params[i].name);
            fprintf(mf, " → %s_post", fn->name);
            for (uint32_t i = 0; i < pc; ++i) fprintf(mf, " %s", fn->params[i].name);
            fprintf(mf, " y1 → %s_post", fn->name);
            for (uint32_t i = 0; i < pc; ++i) fprintf(mf, " %s", fn->params[i].name);
            fputs(" y2 → y1 = y2\n\n", mf);
        }
        emitted++;
    }
    fputs("end Whisky.Challenge\n", mf);
    fclose(mf);

    still_sha256_hex((const unsigned char *)body, body_sz, out_digest_hex);
    if (out_path) {
        FILE *wf = fopen(out_path, "w");
        if (!wf) {
            free(body);
            snprintf(err_buf, err_cap, "cannot write Lean challenge file '%s'", out_path);
            return 0;
        }
        fprintf(wf, "-- Auto-generated by Whisky wky-lean-export (DO NOT EDIT)\n"
                    "-- ChallengeSHA256: %s\n"
                    "-- Boundaries: %u\n\n", out_digest_hex, emitted);
        fputs(body, wf);
        if (fclose(wf) != 0) {
            free(body);
            snprintf(err_buf, err_cap, "failed closing Lean challenge file '%s'", out_path);
            return 0;
        }
    }
    free(body);
    return 1;
}
