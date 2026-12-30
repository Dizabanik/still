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
    case MIR_TY_I128:     return "BitVec 128";
    case MIR_TY_U8:       return "BitVec 8";
    case MIR_TY_U16:      return "BitVec 16";
    case MIR_TY_U32:      return "BitVec 32";
    case MIR_TY_U64:      return "BitVec 64";
    case MIR_TY_U128:     return "BitVec 128";
    default:
        snprintf(buf, 64, "BitVec 64");
        return buf;
    }
}

static void emit_lean_prop(FILE *f, const DxNode *n);

static void fmt_u128_dec(unsigned __int128 v, char buf[48]) {
    if (v == 0) { buf[0] = '0'; buf[1] = '\0'; return; }
    char tmp[48];
    int n = 0;
    while (v > 0 && n < 47) {
        tmp[n++] = (char)('0' + (unsigned)(v % 10u));
        v /= 10u;
    }
    for (int i = 0; i < n; ++i) buf[i] = tmp[n - 1 - i];
    buf[n] = '\0';
}

static void emit_lean_val(FILE *f, const DxNode *n);

static int lean_lit_fits_bv(const DxNode *n, DxSort target) {
    if (!n || target.kind != DX_SORT_BV || target.width == 0) return 0;
    unsigned __int128 mag = 0;
    int neg = 0;
    if (n->kind == DX_INT) {
        mag = n->has_uval_hi
                  ? ((((unsigned __int128)n->uval_hi) << 64) | (unsigned __int128)n->uval)
                  : (unsigned __int128)n->uval;
    } else if (n->kind == DX_UNOP && n->op == DOP_NEG && n->lhs && n->lhs->kind == DX_INT) {
        neg = 1;
        mag = n->lhs->has_uval_hi
                  ? ((((unsigned __int128)n->lhs->uval_hi) << 64) | (unsigned __int128)n->lhs->uval)
                  : (unsigned __int128)n->lhs->uval;
    } else {
        return 0;
    }
    if (!target.is_signed) {
        if (neg && mag != 0) return 0;
        if (target.width >= 128u) return 1;
        return mag < (((unsigned __int128)1) << target.width);
    }
    unsigned __int128 lim = (((unsigned __int128)1) << (target.width - 1u));
    return neg ? (mag <= lim) : (mag < lim);
}

static void emit_lean_raw_int_as(FILE *f, const DxNode *n, DxSort hint) {
    unsigned __int128 uv = n->has_uval_hi
        ? ((((unsigned __int128)n->uval_hi) << 64) | (unsigned __int128)n->uval)
        : (unsigned __int128)n->uval;
    char dbuf[48];
    fmt_u128_dec(uv, dbuf);
    if (hint.is_signed && hint.width != 128u)
        fprintf(f, "(%s : Int%u)", dbuf, hint.width);
    else
        fprintf(f, "(BitVec.ofNat %u %s)", hint.width, dbuf);
}

static void emit_lean_val_as(FILE *f, const DxNode *n, DxSort hint) {
    if (n && n->sort.kind == DX_SORT_LIT_INT && hint.kind == DX_SORT_BV &&
        lean_lit_fits_bv(n, hint)) {
        if (n->kind == DX_INT) {
            emit_lean_raw_int_as(f, n, hint);
            return;
        }
        if (n->kind == DX_UNOP && n->op == DOP_NEG && n->lhs && n->lhs->kind == DX_INT) {
            fputs("(-", f);
            emit_lean_raw_int_as(f, n->lhs, hint);
            fputc(')', f);
            return;
        }
    }
    emit_lean_val(f, n);
}

static int lean_is_sint_type(DxSort s) {
    return s.kind == DX_SORT_BV && s.is_signed && s.width != 128u;
}

static void emit_lean_as_bv(FILE *f, const DxNode *n) {
    emit_lean_val(f, n);
    if (n && lean_is_sint_type(n->sort)) fputs(".toBitVec", f);
}

static void emit_lean_as_int(FILE *f, const DxNode *n) {
    if (!n) { fputs("(0 : Int)", f); return; }
    if (n->kind == DX_INT) {
        unsigned __int128 uv = n->has_uval_hi
            ? ((((unsigned __int128)n->uval_hi) << 64) | (unsigned __int128)n->uval)
            : (unsigned __int128)n->uval;
        char dbuf[48];
        fmt_u128_dec(uv, dbuf);
        fprintf(f, "(%s : Int)", dbuf);
        return;
    }
    if (n->kind == DX_UNOP && n->op == DOP_NEG && n->lhs && n->lhs->kind == DX_INT) {
        unsigned __int128 uv = n->lhs->has_uval_hi
            ? ((((unsigned __int128)n->lhs->uval_hi) << 64) | (unsigned __int128)n->lhs->uval)
            : (unsigned __int128)n->lhs->uval;
        char dbuf[48];
        fmt_u128_dec(uv, dbuf);
        fprintf(f, "(-(%s : Int))", dbuf);
        return;
    }
    if (n->sort.kind == DX_SORT_INT) {
        emit_lean_val(f, n);
        return;
    }
    if (n->sort.kind == DX_SORT_BV) {
        if (n->sort.is_signed) {
            fputs("(", f);
            emit_lean_as_bv(f, n);
            fputs(").toInt", f);
        } else {
            fputs("(Int.ofNat (", f);
            emit_lean_val(f, n);
            fputs(").toNat)", f);
        }
        return;
    }
    emit_lean_val(f, n);
}

static void emit_lean_val(FILE *f, const DxNode *n) {
    if (!n) { fputs("0", f); return; }
    switch (n->kind) {
    case DX_BOOL:
        fputs(n->uval ? "true" : "false", f);
        break;
    case DX_INT: {
        unsigned __int128 uv = n->has_uval_hi
            ? ((((unsigned __int128)n->uval_hi) << 64) | (unsigned __int128)n->uval)
            : (unsigned __int128)n->uval;
        char dbuf[48];
        fmt_u128_dec(uv, dbuf);
        uint32_t w = n->sort.width ? n->sort.width : (n->has_uval_hi ? 128u : 64u);
        if (n->sort.kind == DX_SORT_INT) {
            fputs(dbuf, f);
        } else if (n->sort.is_signed && w != 128u) {
            fprintf(f, "(%s : Int%u)", dbuf, w);
        } else {
            fprintf(f, "(BitVec.ofNat %u %s)", w, dbuf);
        }
        break;
    }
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
        if (n->cond &&
            ((n->cond->kind == DX_BINOP &&
              ((n->cond->op >= DOP_EQ && n->cond->op <= DOP_GE) ||
               n->cond->op == DOP_AND || n->cond->op == DOP_OR)) ||
             (n->cond->kind == DX_UNOP && n->cond->op == DOP_NOT))) {
            emit_lean_prop(f, n->cond);
        } else {
            emit_lean_val(f, n->cond);
        }
        fputs(" then ", f);
        emit_lean_val(f, n->lhs);
        fputs(" else ", f);
        emit_lean_val(f, n->rhs);
        fputc(')', f);
        break;
    case DX_CAST:
        if (n->sort.kind == DX_SORT_BV && n->lhs && n->lhs->sort.kind == DX_SORT_BV) {
            if (lean_is_sint_type(n->sort))
                fprintf(f, "(Int%u.ofBitVec (BitVec.%s %u ",
                        n->sort.width,
                        n->lhs->sort.is_signed ? "signExtend" : "zeroExtend", n->sort.width);
            else
                fprintf(f, "(BitVec.%s %u ",
                        n->lhs->sort.is_signed ? "signExtend" : "zeroExtend", n->sort.width);
            emit_lean_as_bv(f, n->lhs);
            fputs(lean_is_sint_type(n->sort) ? "))" : ")", f);
        } else {
            emit_lean_val(f, n->lhs);
        }
        break;
    case DX_UNOP:
        if (n->op == DOP_NOT) { fputs("(!", f); emit_lean_val(f, n->lhs); fputc(')', f); }
        else if (n->op == DOP_BNOT) { fputs("(~~~", f); emit_lean_val(f, n->lhs); fputc(')', f); }
        else { fputs("(-", f); emit_lean_val(f, n->lhs); fputc(')', f); }
        break;
    case DX_BINOP: {
        if (n->lhs && n->lhs->sort.kind == DX_SORT_BV && n->lhs->sort.width == 128u && n->lhs->sort.is_signed) {
            if (n->op == DOP_DIV) {
                fputs("(BitVec.sdiv ", f);
                emit_lean_val(f, n->lhs); fputc(' ', f); emit_lean_val(f, n->rhs);
                fputc(')', f);
                break;
            }
            if (n->op == DOP_MOD) {
                fputs("(BitVec.srem ", f);
                emit_lean_val(f, n->lhs); fputc(' ', f); emit_lean_val(f, n->rhs);
                fputc(')', f);
                break;
            }
            if (n->op == DOP_SHR) {
                fputs("(BitVec.sshiftRight ", f);
                emit_lean_val(f, n->lhs); fputs(" (", f); emit_lean_val(f, n->rhs);
                fputs(").toNat)", f);
                break;
            }
        }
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
    case DX_FORALL:
    case DX_EXISTS:
        fputs(n->kind == DX_FORALL ? "(∀ " : "(∃ ", f);
        fputs(n->name ? n->name : "_i", f);
        fputs(" : ", f);
        if (n->cond && n->cond->sort.kind == DX_SORT_INT) fputs("Int", f);
        else fputs("BitVec 64", f);
        fputs(", (", f);
        emit_lean_val(f, n->cond);
        fputs(" ≤ ", f);
        fputs(n->name ? n->name : "_i", f);
        fputs(" ∧ ", f);
        fputs(n->name ? n->name : "_i", f);
        fputs(n->uval ? " ≤ " : " < ", f);
        emit_lean_val(f, n->lhs);
        fputs(n->kind == DX_FORALL ? ") → " : ") ∧ ", f);
        emit_lean_prop(f, n->rhs);
        fputc(')', f);
        break;
    case DX_SEQ_EMPTY:
        fputs("[]", f);
        break;
    case DX_SEQ_CONTENTS:
        emit_lean_val(f, n->lhs);
        fputs(".toList", f);
        break;
    case DX_SEQ_LEN:
        fputs("(List.length ", f);
        emit_lean_val(f, n->lhs);
        fputc(')', f);
        break;
    case DX_SEQ_SLICE:
        fputs("(List.take (", f);
        emit_lean_val(f, n->rhs);
        fputs(" - ", f);
        emit_lean_val(f, n->lhs);
        fputs(") (List.drop ", f);
        emit_lean_val(f, n->lhs);
        fputc(' ', f);
        emit_lean_val(f, n->cond);
        fputs("))", f);
        break;
    case DX_SEQ_CONCAT:
        fputc('(', f);
        emit_lean_val(f, n->lhs);
        fputs(" ++ ", f);
        emit_lean_val(f, n->rhs);
        fputc(')', f);
        break;
    case DX_SEQ_PUSH:
        fputc('(', f);
        emit_lean_val(f, n->lhs);
        fputs(" ++ [", f);
        emit_lean_val(f, n->rhs);
        fputs("])", f);
        break;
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
        int is_bv_sgn = ((n->lhs && n->lhs->sort.kind == DX_SORT_BV && n->lhs->sort.is_signed) ||
                         (n->rhs && n->rhs->sort.kind == DX_SORT_BV && n->rhs->sort.is_signed));
        DxSort chint = (n->lhs && n->lhs->sort.kind == DX_SORT_BV)
                           ? n->lhs->sort
                           : ((n->rhs && n->rhs->sort.kind == DX_SORT_BV)
                                  ? n->rhs->sort
                                  : (DxSort){ .kind = DX_SORT_UNKNOWN });
        /* If a literal exceeds the peer BitVec width (e.g. `u8 < 256` or `u128 >= -1`),
         * or if the two BitVec operands differ in width or signedness (e.g. `i32 == (i64)a + 1`),
         * compare in mathematical Lean `Int` so Lean 4 typechecks accurately with zero truncation. */
        int lhs_wide = (n->lhs && n->lhs->sort.kind == DX_SORT_LIT_INT &&
                        chint.kind == DX_SORT_BV && !lean_lit_fits_bv(n->lhs, chint));
        int rhs_wide = (n->rhs && n->rhs->sort.kind == DX_SORT_LIT_INT &&
                        chint.kind == DX_SORT_BV && !lean_lit_fits_bv(n->rhs, chint));
        int bv_mismatch = (n->lhs && n->rhs &&
                           n->lhs->sort.kind == DX_SORT_BV && n->rhs->sort.kind == DX_SORT_BV &&
                           (n->lhs->sort.width != n->rhs->sort.width ||
                            n->lhs->sort.is_signed != n->rhs->sort.is_signed));
        if ((lhs_wide || rhs_wide || bv_mismatch) && n->op >= DOP_EQ && n->op <= DOP_GE) {
            const char *op = "=";
            switch (n->op) {
            case DOP_EQ: op = "="; break;
            case DOP_NE: op = "≠"; break;
            case DOP_LT: op = "<"; break;
            case DOP_LE: op = "≤"; break;
            case DOP_GT: op = ">"; break;
            case DOP_GE: op = "≥"; break;
            default: break;
            }
            fputc('(', f);
            emit_lean_as_int(f, n->lhs);
            fprintf(f, " %s ", op);
            emit_lean_as_int(f, n->rhs);
            fputc(')', f);
            return;
        }
        if (is_bv_sgn && n->op >= DOP_LT && n->op <= DOP_GE) {
            /* Lean 4 defines BitVec.slt / BitVec.sle (not sgt / sge).
             * BitVec 128 is already a BitVec (no .toBitVec wrapper). */
            int swap = (n->op == DOP_GT || n->op == DOP_GE);
            const char *fn = (n->op == DOP_LT || n->op == DOP_GT) ? "BitVec.slt" : "BitVec.sle";
            const char *suf = (chint.width == 128u) ? "" : ".toBitVec";
            fprintf(f, "(%s ", fn);
            emit_lean_val_as(f, swap ? n->rhs : n->lhs, chint);
            fputs(suf, f);
            fputc(' ', f);
            emit_lean_val_as(f, swap ? n->lhs : n->rhs, chint);
            fputs(suf, f);
            fputs(" = true)", f);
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
        emit_lean_val_as(f, n->lhs, chint);
        fprintf(f, " %s ", op);
        emit_lean_val_as(f, n->rhs, chint);
        fputc(')', f);
        return;
    }
    if (n->kind == DX_FORALL || n->kind == DX_EXISTS) {
        fputs(n->kind == DX_FORALL ? "(∀ " : "(∃ ", f);
        fputs(n->name ? n->name : "_i", f);
        fputs(" : ", f);
        if (n->cond && n->cond->sort.kind == DX_SORT_INT) fputs("Int", f);
        else fputs("BitVec 64", f);
        fputs(", (", f);
        emit_lean_val(f, n->cond);
        fputs(" ≤ ", f);
        fputs(n->name ? n->name : "_i", f);
        fputs(" ∧ ", f);
        fputs(n->name ? n->name : "_i", f);
        fputs(n->uval ? " ≤ " : " < ", f);
        emit_lean_val(f, n->lhs);
        fputs(n->kind == DX_FORALL ? ") → " : ") ∧ ", f);
        emit_lean_prop(f, n->rhs);
        fputc(')', f);
        return;
    }
    fputc('(', f);
    emit_lean_val(f, n);
    fputs(" = true)", f);
}

static int lean_dx_uses_var(const DxNode *n, const char *name) {
    if (!n || !name) return 0;
    if (n->kind == DX_VAR) return n->name && !strcmp(n->name, name);
    if (n->kind == DX_FORALL || n->kind == DX_EXISTS) {
        if (lean_dx_uses_var(n->cond, name) || lean_dx_uses_var(n->lhs, name)) return 1;
        if (n->name && !strcmp(n->name, name)) return 0; /* shadowed */
        return lean_dx_uses_var(n->rhs, name);
    }
    return lean_dx_uses_var(n->cond, name) ||
           lean_dx_uses_var(n->lhs, name) ||
           lean_dx_uses_var(n->rhs, name);
}

static int lean_dx_all_bound(const DxNode *n, const DxVar *vars, uint32_t vc, const char **bad_out) {
    if (!n) return 1;
    switch (n->kind) {
    case DX_BOOL:
    case DX_INT:
        return 1;
    case DX_VAR:
        for (uint32_t i = 0; i < vc; ++i) {
            if (vars[i].name && n->name && !strcmp(vars[i].name, n->name)) return 1;
        }
        if (bad_out) *bad_out = n->name ? n->name : "?";
        return 0;
    case DX_CAST:
    case DX_UNOP:
        return lean_dx_all_bound(n->lhs, vars, vc, bad_out);
    case DX_FIELD:
        return lean_dx_all_bound(n->lhs, vars, vc, bad_out);
    case DX_INDEX:
    case DX_BINOP:
        return lean_dx_all_bound(n->lhs, vars, vc, bad_out) &&
               lean_dx_all_bound(n->rhs, vars, vc, bad_out);
    case DX_ITE:
        return lean_dx_all_bound(n->cond, vars, vc, bad_out) &&
               lean_dx_all_bound(n->lhs, vars, vc, bad_out) &&
               lean_dx_all_bound(n->rhs, vars, vc, bad_out);
    case DX_FORALL:
    case DX_EXISTS: {
        if (!lean_dx_all_bound(n->cond, vars, vc, bad_out) ||
            !lean_dx_all_bound(n->lhs, vars, vc, bad_out))
            return 0;
        DxVar *nv = malloc(sizeof(*nv) * ((size_t)vc + 1u));
        if (!nv) return 0;
        if (vc) memcpy(nv, vars, sizeof(*nv) * vc);
        nv[vc] = (DxVar){ .name = n->name };
        int ok = lean_dx_all_bound(n->rhs, nv, vc + 1u, bad_out);
        free(nv);
        return ok;
    }
    case DX_SEQ_EMPTY:
        return 1;
    case DX_SEQ_CONTENTS:
    case DX_SEQ_LEN:
        return lean_dx_all_bound(n->lhs, vars, vc, bad_out);
    case DX_SEQ_CONCAT:
    case DX_SEQ_PUSH:
        return lean_dx_all_bound(n->lhs, vars, vc, bad_out) &&
               lean_dx_all_bound(n->rhs, vars, vc, bad_out);
    case DX_SEQ_SLICE:
        return lean_dx_all_bound(n->cond, vars, vc, bad_out) &&
               lean_dx_all_bound(n->lhs, vars, vc, bad_out) &&
               lean_dx_all_bound(n->rhs, vars, vc, bad_out);
    }
    return 0;
}

static int lean_scalar_supported(const MirType *t) {
    if (!t) return 1;
    switch (t->kind) {
    case MIR_TY_VOID:
    case MIR_TY_BOOL:
    case MIR_TY_MATH_INT:
    case MIR_TY_I8:
    case MIR_TY_I16:
    case MIR_TY_I32:
    case MIR_TY_I64:
    case MIR_TY_I128:
    case MIR_TY_U8:
    case MIR_TY_U16:
    case MIR_TY_U32:
    case MIR_TY_U64:
    case MIR_TY_U128:
    case MIR_TY_CHAR:
        return 1;
    default:
        return 0;
    }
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
    fprintf(mf, "/- CheckerVersionID: %u cpc_tree=%s -/\n\n",
            WKY_MIR_CHECKER_VERSION, WKY_CPC_TREE_SHA256);

    uint32_t emitted = 0;
    for (const MirFunc *fn = spec_mod->funcs; fn; fn = fn->next) {
        int is_lean = fn->assurance.proof_shard && !strcmp(fn->assurance.proof_shard, "lean");
        if (!only_lean_shards ? !(fn->assurance.is_boundary || is_lean) : !is_lean)
            continue;
        int is_result = (fn->ret_type && fn->ret_type->kind == MIR_TY_RESULT);
        int has_ok = (fn->ensures_ok_expr && fn->ensures_ok_expr[0]);
        int has_err = (fn->ensures_err_expr && fn->ensures_err_expr[0]);
        int has_err_outcome = (is_result || has_err);

        const MirType *ok_ty = is_result ? fn->ret_type->inner : fn->ret_type;
        const MirType *err_ty = is_result
                                    ? (fn->ret_type->error ? fn->ret_type->error : mir_type_prim((MirModule *)spec_mod, MIR_TY_I32))
                                    : mir_type_prim((MirModule *)spec_mod, MIR_TY_I32);
        if (!lean_scalar_supported(ok_ty) || (has_err_outcome && !lean_scalar_supported(err_ty))) {
            fclose(mf); free(body);
            snprintf(err_buf, err_cap,
                     "lean-export: '%s' uses an unsupported return type in Challenge.lean export (fail-closed)",
                     fn->name);
            return 0;
        }
        for (uint32_t i = 0; i < fn->param_count && i < 16; ++i) {
            if (!lean_scalar_supported(fn->params[i].type)) {
                fclose(mf); free(body);
                snprintf(err_buf, err_cap,
                         "lean-export: '%s' param '%s' has unsupported type in Challenge.lean export (fail-closed)",
                         fn->name, fn->params[i].name ? fn->params[i].name : "?");
                return 0;
            }
        }

        DxVar pvars[16], ok_qvars[17], err_qvars[17];
        uint32_t pc = fn->param_count < 16 ? fn->param_count : 16;
        for (uint32_t i = 0; i < pc; ++i) {
            DxSort s;
            if (!dx_sort_from_mir_type(fn->params[i].type, 0, &s))
                s = (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
            pvars[i] = (DxVar){ .name = fn->params[i].name, .sort = s, .mir_type = fn->params[i].type };
        }
        DxSort ok_rs = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
        if (ok_ty && ok_ty->kind != MIR_TY_VOID)
            dx_sort_from_mir_type(ok_ty, 0, &ok_rs);
        DxSort err_rs = { .kind = DX_SORT_BV, .width = 32, .is_signed = 1 };
        if (err_ty && err_ty->kind != MIR_TY_VOID)
            dx_sort_from_mir_type(err_ty, 0, &err_rs);
        memcpy(ok_qvars, pvars, sizeof(DxVar) * pc);
        ok_qvars[pc] = (DxVar){ .name = "ret", .sort = ok_rs, .mir_type = ok_ty };
        memcpy(err_qvars, pvars, sizeof(DxVar) * pc);
        err_qvars[pc] = (DxVar){ .name = "ret", .sort = err_rs, .mir_type = err_ty };

        DxNode *req_n = NULL, *ens_n = NULL, *ok_n = NULL, *err_n = NULL;
        int esc = 0;
        const char *req_s = fn->requires_expr ? fn->requires_expr : "true";
        const char *ens_s = fn->ensures_expr ? fn->ensures_expr : "true";
        if (!dx_parse_and_check(arena, spec_mod, req_s, pvars, pc, 0, 0, 1, &req_n, NULL, &esc, err_buf, err_cap) ||
            !dx_parse_and_check(arena, spec_mod, ens_s, ok_qvars, pc + 1, 0, 0, 1, &ens_n, NULL, &esc, err_buf, err_cap) ||
            (has_ok && !dx_parse_and_check(arena, spec_mod, fn->ensures_ok_expr, ok_qvars, pc + 1, 0, 0, 1, &ok_n, NULL, &esc, err_buf, err_cap)) ||
            (has_err && !dx_parse_and_check(arena, spec_mod, fn->ensures_err_expr, err_qvars, pc + 1, 0, 0, 1, &err_n, NULL, &esc, err_buf, err_cap))) {
            fclose(mf); free(body);
            return 0;
        }
        const char *unbound_v = NULL;
        if (!lean_dx_all_bound(req_n, pvars, pc, &unbound_v) ||
            !lean_dx_all_bound(ens_n, ok_qvars, pc + 1, &unbound_v) ||
            (has_ok && !lean_dx_all_bound(ok_n, ok_qvars, pc + 1, &unbound_v)) ||
            (has_err && !lean_dx_all_bound(err_n, err_qvars, pc + 1, &unbound_v))) {
            fclose(mf); free(body);
            snprintf(err_buf, err_cap,
                     "lean-export: '%s' references unbound/post-state variable '%s' (e.g. mut/out post(...) in @ensures/@ensures_ok/@ensures_err) unsupported in Challenge.lean export (fail-closed)",
                     fn->name, unbound_v ? unbound_v : "?");
            return 0;
        }

        char tbuf[64], ok_tbuf[64], err_tbuf[64];
        const char *ok_ts = lean_type_str(ok_ty, ok_tbuf);
        const char *err_ts = lean_type_str(err_ty, err_tbuf);
        char ret_ts_buf[140];
        if (has_err_outcome)
            snprintf(ret_ts_buf, sizeof(ret_ts_buf), "Except %s%s%s %s%s%s",
                     strchr(err_ts, ' ') ? "(" : "", err_ts, strchr(err_ts, ' ') ? ")" : "",
                     strchr(ok_ts, ' ') ? "(" : "", ok_ts, strchr(ok_ts, ' ') ? ")" : "");
        else
            snprintf(ret_ts_buf, sizeof(ret_ts_buf), "%s", ok_ts);

        /* Emit .wky source provenance comment for Lean failure diagnostics. */
        fprintf(mf, "-- wky-src: %s:%u:%u fn=%s\n",
                spec_mod->source_file ? spec_mod->source_file : "<wky>",
                fn->line, fn->col ? fn->col : 1u, fn->name);
        /* Emit opaque spec predicate signatures (enforces Challenge/Solution split). */
        fprintf(mf, "def %s_pre", fn->name);
        for (uint32_t i = 0; i < pc; ++i)
            fprintf(mf, " (%s%s : %s)",
                    lean_dx_uses_var(req_n, fn->params[i].name) ? "" : "_",
                    fn->params[i].name, lean_type_str(fn->params[i].type, tbuf));
        fputs(" : Prop :=\n  ", mf);
        emit_lean_prop(mf, req_n);
        fputs("\n\n", mf);

        if (has_ok || has_err_outcome) {
            fprintf(mf, "def %s_ok_post", fn->name);
            for (uint32_t i = 0; i < pc; ++i) {
                int used = (fn->ensures_expr && has_ok)
                               ? (lean_dx_uses_var(ens_n, fn->params[i].name) || lean_dx_uses_var(ok_n, fn->params[i].name))
                               : lean_dx_uses_var(has_ok ? ok_n : ens_n, fn->params[i].name);
                fprintf(mf, " (%s%s : %s)", used ? "" : "_",
                        fn->params[i].name, lean_type_str(fn->params[i].type, tbuf));
            }
            int r_used = (fn->ensures_expr && has_ok)
                             ? (lean_dx_uses_var(ens_n, "ret") || lean_dx_uses_var(ok_n, "ret"))
                             : lean_dx_uses_var(has_ok ? ok_n : ens_n, "ret");
            fprintf(mf, " (%sret : %s) : Prop :=\n  ", r_used ? "" : "_", ok_ts);
            if (fn->ensures_expr && has_ok) {
                fputc('(', mf);
                emit_lean_prop(mf, ens_n);
                fputs(" ∧ ", mf);
                emit_lean_prop(mf, ok_n);
                fputc(')', mf);
            } else if (has_ok) {
                emit_lean_prop(mf, ok_n);
            } else {
                emit_lean_prop(mf, ens_n);
            }
            fputs("\n\n", mf);
        }
        if (has_err_outcome) {
            fprintf(mf, "def %s_err_post", fn->name);
            for (uint32_t i = 0; i < pc; ++i)
                fprintf(mf, " (%s%s : %s)",
                        (has_err && lean_dx_uses_var(err_n, fn->params[i].name)) ? "" : "_",
                        fn->params[i].name, lean_type_str(fn->params[i].type, tbuf));
            fprintf(mf, " (%sret : %s) : Prop :=\n  ",
                    (has_err && lean_dx_uses_var(err_n, "ret")) ? "" : "_", err_ts);
            if (has_err) emit_lean_prop(mf, err_n);
            else fputs("True", mf);
            fputs("\n\n", mf);

            fprintf(mf, "def %s_post", fn->name);
            for (uint32_t i = 0; i < pc; ++i)
                fprintf(mf, " (%s : %s)", fn->params[i].name, lean_type_str(fn->params[i].type, tbuf));
            fprintf(mf, " (res : %s) : Prop :=\n  match res with\n", ret_ts_buf);
            fprintf(mf, "  | Except.ok v => %s_ok_post", fn->name);
            for (uint32_t i = 0; i < pc; ++i) fprintf(mf, " %s", fn->params[i].name);
            fputs(" v\n", mf);
            fprintf(mf, "  | Except.error e => %s_err_post", fn->name);
            for (uint32_t i = 0; i < pc; ++i) fprintf(mf, " %s", fn->params[i].name);
            fputs(" e\n\n", mf);
        } else {
            fprintf(mf, "def %s_post", fn->name);
            for (uint32_t i = 0; i < pc; ++i) {
                int used = has_ok || lean_dx_uses_var(ens_n, fn->params[i].name);
                fprintf(mf, " (%s%s : %s)", used ? "" : "_",
                        fn->params[i].name, lean_type_str(fn->params[i].type, tbuf));
            }
            int r_used = has_ok || lean_dx_uses_var(ens_n, "ret");
            fprintf(mf, " (%sret : %s) : Prop :=\n  ", r_used ? "" : "_", ok_ts);
            if (has_ok) {
                fprintf(mf, "%s_ok_post", fn->name);
                for (uint32_t i = 0; i < pc; ++i) fprintf(mf, " %s", fn->params[i].name);
                fputs(" ret", mf);
            } else {
                emit_lean_prop(mf, ens_n);
            }
            fputs("\n\n", mf);
        }

        fprintf(mf, "def %s_spec_ok (impl :", fn->name);
        for (uint32_t i = 0; i < pc; ++i)
            fprintf(mf, " %s →", lean_type_str(fn->params[i].type, tbuf));
        fprintf(mf, " %s) : Prop :=\n  ∀", ret_ts_buf);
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
            fprintf(mf, " (y1 y2 : %s), %s_pre", ret_ts_buf, fn->name);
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
