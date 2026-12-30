#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#include "still/lean_export.h"
#include "still/delta_expr.h"
#include "support/sha256.h"
#include <ctype.h>
#include <errno.h>
#include <spawn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

extern char **environ;

/* ============================================================================
 * Aeneas-style MIR -> Pure Functional Lean 4 Extractor & Cached Proof Checker
 *
 * Key properties:
 *   1. `WResult α := Except WError α` models Whisky's exact runtime trap
 *      semantics (overflow, divByZero, outOfBounds, diverge, panic).
 *   2. Borrows (`mut` / `out` params and `MIR_OP_LOAN_MUT` / `SUBVIEW`,
 *      including field and array/slice/vec index borrows) are erased to pure
 *      state-passing return tuples and functional updates.
 *   3. Recursive `owner<T>` / `heap<T>` enums erase wrapper pointers into
 *      clean Lean 4 `inductive` datatypes emitted in topological dependency
 *      order together with structs.
 *   4. Structured `if`/`else` diamonds factor merge continuations cleanly
 *      (zero code duplication, with `Sum` handling early returns / breaks /
 *      continues); loops and recursive functions take an explicit `fuel : Nat`
 *      measure so every generated definition is total (zero `partial`/`sorry`).
 *   5. Incremental SHA-256 caching skips Lean on unchanged (checker, model,
 *      proof, lean-version) tuples; cache misses invoke `lean` directly via
 *      `posix_spawnp` (no shell), strip comments before keyword scanning, and
 *      audit `#print axioms` output so only standard Lean axioms are allowed.
 * ============================================================================ */

static const char *LM_PRELUDE =
    "namespace Whisky.Model\n\n"
    "inductive WError where\n"
    "  | overflow\n"
    "  | divByZero\n"
    "  | outOfBounds\n"
    "  | diverge\n"
    "  | panic\n"
    "  deriving Inhabited, DecidableEq, Repr\n\n"
    "abbrev WResult (α : Type) := Except WError α\n\n"
    "def wky_cadd_u {w : Nat} (a b : BitVec w) : WResult (BitVec w) :=\n"
    "  if a.toNat + b.toNat < 2 ^ w then .ok (a + b) else .error .overflow\n\n"
    "def wky_csub_u {w : Nat} (a b : BitVec w) : WResult (BitVec w) :=\n"
    "  if b.toNat ≤ a.toNat then .ok (a - b) else .error .overflow\n\n"
    "def wky_cmul_u {w : Nat} (a b : BitVec w) : WResult (BitVec w) :=\n"
    "  if a.toNat * b.toNat < 2 ^ w then .ok (a * b) else .error .overflow\n\n"
    "def wky_cdiv_u {w : Nat} (a b : BitVec w) : WResult (BitVec w) :=\n"
    "  if b.toNat == 0 then .error .divByZero else .ok (a / b)\n\n"
    "def wky_cmod_u {w : Nat} (a b : BitVec w) : WResult (BitVec w) :=\n"
    "  if b.toNat == 0 then .error .divByZero else .ok (a % b)\n\n"
    "def wky_bv_smin (w : Nat) : Int := -((2 : Int) ^ (w - 1))\n"
    "def wky_bv_smax (w : Nat) : Int := (2 : Int) ^ (w - 1) - 1\n\n"
    "def wky_cadd_sbv {w : Nat} (a b : BitVec w) : WResult (BitVec w) :=\n"
    "  let s := a.toInt + b.toInt\n"
    "  if wky_bv_smin w ≤ s ∧ s ≤ wky_bv_smax w then .ok (a + b) else .error .overflow\n\n"
    "def wky_csub_sbv {w : Nat} (a b : BitVec w) : WResult (BitVec w) :=\n"
    "  let s := a.toInt - b.toInt\n"
    "  if wky_bv_smin w ≤ s ∧ s ≤ wky_bv_smax w then .ok (a - b) else .error .overflow\n\n"
    "def wky_cmul_sbv {w : Nat} (a b : BitVec w) : WResult (BitVec w) :=\n"
    "  let s := a.toInt * b.toInt\n"
    "  if wky_bv_smin w ≤ s ∧ s ≤ wky_bv_smax w then .ok (a * b) else .error .overflow\n\n"
    "def wky_cdiv_sbv {w : Nat} (a b : BitVec w) : WResult (BitVec w) :=\n"
    "  if b.toInt == 0 then .error .divByZero\n"
    "  else if a.toInt == wky_bv_smin w ∧ b.toInt == -1 then .error .overflow\n"
    "  else .ok (BitVec.sdiv a b)\n\n"
    "def wky_cmod_sbv {w : Nat} (a b : BitVec w) : WResult (BitVec w) :=\n"
    "  if b.toInt == 0 then .error .divByZero\n"
    "  else if a.toInt == wky_bv_smin w ∧ b.toInt == -1 then .error .overflow\n"
    "  else .ok (BitVec.srem a b)\n\n"
    "def wky_lget {α : Type} [Inhabited α] (xs : List α) (i : Int) : WResult α :=\n"
    "  if 0 ≤ i ∧ i.toNat < xs.length then .ok xs[i.toNat]! else .error .outOfBounds\n\n"
    "def wky_lset {α : Type} (xs : List α) (i : Int) (v : α) : WResult (List α) :=\n"
    "  if 0 ≤ i ∧ i.toNat < xs.length then .ok (xs.set i.toNat v) else .error .outOfBounds\n\n"
    "def wky_vget {α : Type} [Inhabited α] {n : Nat} (xs : Vector α n) (i : Int) : WResult α :=\n"
    "  if 0 ≤ i ∧ i.toNat < n then .ok xs[i.toNat]! else .error .outOfBounds\n\n"
    "def wky_vset {α : Type} {n : Nat} (xs : Vector α n) (i : Int) (v : α) : WResult (Vector α n) :=\n"
    "  if h : 0 ≤ i ∧ i.toNat < n then .ok (xs.set i.toNat v h.2) else .error .outOfBounds\n\n"
    "def wky_lsub {α : Type} (xs : List α) (lo hi : Int) : WResult (List α) :=\n"
    "  if 0 ≤ lo ∧ lo ≤ hi ∧ hi.toNat ≤ xs.length then\n"
    "    .ok ((xs.drop lo.toNat).take (hi.toNat - lo.toNat))\n"
    "  else .error .outOfBounds\n\n"
    "def wky_lpop {α : Type} [Inhabited α] (xs : List α) : WResult (α × List α) :=\n"
    "  if xs.length == 0 then .error .outOfBounds\n"
    "  else .ok (xs[xs.length - 1]!, xs.take (xs.length - 1))\n\n"
    "def wky_lfill {α : Type} (xs : List α) (v : α) : List α :=\n"
    "  List.replicate xs.length v\n\n"
    "def wky_lcopy {α : Type} (dst src : List α) : WResult (List α) :=\n"
    "  if dst.length == src.length then .ok src else .error .outOfBounds\n\n"
    "def wky_vfill {α : Type} {n : Nat} (_xs : Vector α n) (v : α) : Vector α n :=\n"
    "  Vector.replicate n v\n\n"
    "def wky_vcopy {α : Type} {n : Nat} (_dst : Vector α n) (src : List α) : WResult (Vector α n) :=\n"
    "  if h : src.length = n then\n"
    "    .ok ⟨src.toArray, by rw [List.size_toArray, h]⟩\n"
    "  else .error .outOfBounds\n\n"
    "def wky_linsert {α : Type} (le : α → α → Bool) (x : α) : List α → List α\n"
    "  | [] => [x]\n"
    "  | y :: ys => if le x y then x :: y :: ys else y :: wky_linsert le x ys\n\n"
    "theorem wky_linsert_len {α : Type} (le : α → α → Bool) (x : α) :\n"
    "    (xs : List α) → (wky_linsert le x xs).length = xs.length + 1\n"
    "  | [] => rfl\n"
    "  | y :: ys => by\n"
    "    simp only [wky_linsert]\n"
    "    split <;> simp [wky_linsert_len le x ys]\n\n"
    "def wky_lsort {α : Type} (le : α → α → Bool) : List α → List α\n"
    "  | [] => []\n"
    "  | x :: xs => wky_linsert le x (wky_lsort le xs)\n\n"
    "theorem wky_lsort_len {α : Type} (le : α → α → Bool) :\n"
    "    (xs : List α) → (wky_lsort le xs).length = xs.length\n"
    "  | [] => rfl\n"
    "  | x :: xs => by simp [wky_lsort, wky_linsert_len, wky_lsort_len le xs]\n\n"
    "theorem wky_linsert_perm {α : Type} (le : α → α → Bool) (x : α) :\n"
    "    (xs : List α) → List.Perm (wky_linsert le x xs) (x :: xs)\n"
    "  | [] => List.Perm.refl _\n"
    "  | y :: ys => by\n"
    "    simp only [wky_linsert]\n"
    "    split\n"
    "    · exact List.Perm.refl _\n"
    "    · exact (List.Perm.cons y (wky_linsert_perm le x ys)).trans (List.Perm.swap x y ys)\n\n"
    "theorem wky_lsort_perm {α : Type} (le : α → α → Bool) :\n"
    "    (xs : List α) → List.Perm (wky_lsort le xs) xs\n"
    "  | [] => List.Perm.refl _\n"
    "  | x :: xs =>\n"
    "    (wky_linsert_perm le x (wky_lsort le xs)).trans (List.Perm.cons x (wky_lsort_perm le xs))\n\n"
    "def wky_lsplit {α : Type} (xs : List α) (n : Int) : WResult (List α × List α) :=\n"
    "  if 0 ≤ n ∧ n.toNat ≤ xs.length then .ok (xs.take n.toNat, xs.drop n.toNat)\n"
    "  else .error .outOfBounds\n\n"
    "def wky_vec_grow_cap (cap : Int64) (len : Nat) : Int64 :=\n"
    "  let nl := Int.ofNat (len + 1)\n"
    "  if nl ≤ cap.toInt then cap\n"
    "  else if cap.toInt ≤ 0 then Int64.ofInt (max 8 nl)\n"
    "  else Int64.ofInt (max (cap.toInt * 2) nl)\n\n"
    "def wky_ldrain_step_go {α : Type} (lo hi step idx : Nat) : List α → List α\n"
    "  | [] => []\n"
    "  | x :: xs =>\n"
    "    let drop := lo ≤ idx ∧ idx < hi ∧ (idx - lo) % step == 0\n"
    "    if drop then wky_ldrain_step_go lo hi step (idx + 1) xs\n"
    "    else x :: wky_ldrain_step_go lo hi step (idx + 1) xs\n\n"
    "def wky_ldrain_step {α : Type} (xs : List α) (lo hi step : Int) : WResult (List α) :=\n"
    "  if 0 ≤ lo ∧ lo ≤ hi ∧ hi.toNat ≤ xs.length ∧ step > 0 then\n"
    "    .ok (wky_ldrain_step_go lo.toNat hi.toNat step.toNat 0 xs)\n"
    "  else .error .outOfBounds\n\n"
    "def wky_lsplice_step_go {α : Type} (lo hi step idx : Nat) : List α → List α → List α\n"
    "  | [], rest => rest\n"
    "  | x :: xs, src =>\n"
    "    let hit := lo ≤ idx ∧ idx < hi ∧ (idx - lo) % step == 0\n"
    "    if hit then\n"
    "      match src with\n"
    "      | y :: ys => y :: wky_lsplice_step_go lo hi step (idx + 1) xs ys\n"
    "      | [] => wky_lsplice_step_go lo hi step (idx + 1) xs []\n"
    "    else x :: wky_lsplice_step_go lo hi step (idx + 1) xs src\n\n"
    "def wky_lsplice_step {α : Type} (xs : List α) (lo hi step : Int) (src : List α) : WResult (List α) :=\n"
    "  if 0 ≤ lo ∧ lo ≤ hi ∧ hi.toNat ≤ xs.length ∧ step > 0 then\n"
    "    .ok (wky_lsplice_step_go lo.toNat hi.toNat step.toNat 0 xs src)\n"
    "  else .error .outOfBounds\n\n"
    "def wky_vsort {α : Type} {n : Nat} (le : α → α → Bool) (xs : Vector α n) : Vector α n :=\n"
    "  ⟨(wky_lsort le xs.toList).toArray, by\n"
    "    rw [List.size_toArray, wky_lsort_len, Vector.length_toList]⟩\n\n"
    "def wky_lcmp {α : Type} (eq lt : α → α → Bool) : List α → List α → Int32\n"
    "  | [], [] => 0\n"
    "  | [], _ :: _ => -1\n"
    "  | _ :: _, [] => 1\n"
    "  | a :: as, b :: bs =>\n"
    "    if eq a b then wky_lcmp eq lt as bs\n"
    "    else if lt a b then -1 else 1\n\n"
    "def wky_lfind_go {α : Type} [BEq α] (needle : α) (idx : Nat) : List α → Option (BitVec 64)\n"
    "  | [] => none\n"
    "  | x :: xs => if x == needle then some (BitVec.ofNat 64 idx) else wky_lfind_go needle (idx + 1) xs\n\n"
    "def wky_lfind {α : Type} [BEq α] (xs : List α) (needle : α) : Option (BitVec 64) :=\n"
    "  wky_lfind_go needle 0 xs\n\n"
    "def wky_lcount {α : Type} [BEq α] (xs : List α) (needle : α) : BitVec 64 :=\n"
    "  BitVec.ofNat 64 (xs.foldl (fun acc x => if x == needle then acc + 1 else acc) 0)\n\n"
    "def wky_lcontains {α : Type} [BEq α] (xs : List α) (needle : α) : Bool :=\n"
    "  xs.any (fun x => x == needle)\n\n"
    "def wky_ldrain {α : Type} (xs : List α) (lo hi : Int) : WResult (List α) :=\n"
    "  if 0 ≤ lo ∧ lo ≤ hi ∧ hi.toNat ≤ xs.length then\n"
    "    .ok (xs.take lo.toNat ++ xs.drop hi.toNat)\n"
    "  else .error .outOfBounds\n\n"
    "def wky_linsert_at {α : Type} (xs : List α) (idx : Int) (v : α) : WResult (List α) :=\n"
    "  if 0 ≤ idx ∧ idx.toNat ≤ xs.length then\n"
    "    .ok (xs.take idx.toNat ++ [v] ++ xs.drop idx.toNat)\n"
    "  else .error .outOfBounds\n\n"
    "def wky_lsplice {α : Type} (xs : List α) (lo hi : Int) (src : List α) : WResult (List α) :=\n"
    "  if 0 ≤ lo ∧ lo ≤ hi ∧ hi.toNat ≤ xs.length then\n"
    "    .ok (xs.take lo.toNat ++ src ++ xs.drop hi.toNat)\n"
    "  else .error .outOfBounds\n\n";

static int lm_emit_const_str_bytes(Arena *arena, const MirInst *in, const char **out_expr);

static const MirType *lm_unwrap_ty(const MirType *t) {
    while (t && (t->kind == MIR_TY_OWNER || t->kind == MIR_TY_HEAP ||
                 t->kind == MIR_TY_VIEW_REF || t->kind == MIR_TY_ATOMIC)) {
        t = t->inner;
    }
    return t;
}

static int lm_bv_width(const MirType *t, int *is_signed_out) {
    t = lm_unwrap_ty(t);
    if (!t) return 0;
    switch (t->kind) {
    case MIR_TY_I8:   if (is_signed_out) *is_signed_out = 1; return 8;
    case MIR_TY_I16:  if (is_signed_out) *is_signed_out = 1; return 16;
    case MIR_TY_I32:  if (is_signed_out) *is_signed_out = 1; return 32;
    case MIR_TY_I64:  if (is_signed_out) *is_signed_out = 1; return 64;
    case MIR_TY_I128: if (is_signed_out) *is_signed_out = 1; return 128;
    case MIR_TY_U8:   if (is_signed_out) *is_signed_out = 0; return 8;
    case MIR_TY_U16:  if (is_signed_out) *is_signed_out = 0; return 16;
    case MIR_TY_U32:  if (is_signed_out) *is_signed_out = 0; return 32;
    case MIR_TY_U64:  if (is_signed_out) *is_signed_out = 0; return 64;
    case MIR_TY_U128: if (is_signed_out) *is_signed_out = 0; return 128;
    case MIR_TY_CHAR: if (is_signed_out) *is_signed_out = 0; return 32;
    default: return 0;
    }
}

static int lm_is_sint(const MirType *t) {
    t = lm_unwrap_ty(t);
    return t && (t->kind == MIR_TY_I8 || t->kind == MIR_TY_I16 ||
                 t->kind == MIR_TY_I32 || t->kind == MIR_TY_I64);
}

static const char *lm_safe_name(Arena *arena, const char *raw) {
    if (!raw || !raw[0]) return "_anon";
    size_t n = strlen(raw);
    char *out = arena_alloc(arena, n + 4);
    size_t k = 0;
    for (size_t i = 0; i < n; ++i) {
        char c = raw[i];
        if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
            (c >= '0' && c <= '9') || c == '_')
            out[k++] = c;
        else
            out[k++] = '_';
    }
    out[k] = '\0';
    if (!strcmp(out, "end") || !strcmp(out, "def") || !strcmp(out, "let") ||
        !strcmp(out, "match") || !strcmp(out, "where") || !strcmp(out, "do") ||
        !strcmp(out, "if") || !strcmp(out, "then") || !strcmp(out, "else") ||
        !strcmp(out, "return") || !strcmp(out, "in") || !strcmp(out, "by") ||
        !strcmp(out, "fun") || !strcmp(out, "type") || !strcmp(out, "id") ||
        !strcmp(out, "with") || !strcmp(out, "have") || !strcmp(out, "show") ||
        !strcmp(out, "open") || !strcmp(out, "theorem") || !strcmp(out, "lemma") ||
        !strcmp(out, "structure") || !strcmp(out, "inductive")) {
        out[k++] = '_';
        out[k] = '\0';
    }
    return out;
}

static const char *lm_type_str(Arena *arena, const MirModule *mod, const MirType *t) {
    t = lm_unwrap_ty(t);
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
    case MIR_TY_CHAR:     return "BitVec 32";
    case MIR_TY_STRUCT:
    case MIR_TY_ENUM:
        return t->name ? lm_safe_name(arena, t->name) : "Unit";
    case MIR_TY_ARRAY: {
        const char *es = lm_type_str(arena, mod, t->inner);
        char buf[256];
        int p = strchr(es, ' ') != NULL;
        snprintf(buf, sizeof(buf), "Vector %s%s%s %llu",
                 p ? "(" : "", es, p ? ")" : "", (unsigned long long)t->array_len);
        return arena_strdup(arena, buf);
    }
    case MIR_TY_VIEW_SLICE:
    case MIR_TY_VEC: {
        const char *es = lm_type_str(arena, mod, t->inner);
        char buf[256];
        int p = strchr(es, ' ') != NULL;
        snprintf(buf, sizeof(buf), "List %s%s%s", p ? "(" : "", es, p ? ")" : "");
        return arena_strdup(arena, buf);
    }
    case MIR_TY_OPTION: {
        const char *es = lm_type_str(arena, mod, t->inner);
        char buf[256];
        int p = strchr(es, ' ') != NULL;
        snprintf(buf, sizeof(buf), "Option %s%s%s", p ? "(" : "", es, p ? ")" : "");
        return arena_strdup(arena, buf);
    }
    case MIR_TY_RESULT: {
        const char *os = lm_type_str(arena, mod, t->inner);
        const char *es = lm_type_str(arena, mod, t->error);
        char buf[384];
        int op = strchr(os, ' ') != NULL;
        int ep = strchr(es, ' ') != NULL;
        snprintf(buf, sizeof(buf), "Except %s%s%s %s%s%s",
                 ep ? "(" : "", es, ep ? ")" : "",
                 op ? "(" : "", os, op ? ")" : "");
        return arena_strdup(arena, buf);
    }
    default:
        return "Unit";
    }
}

static int lm_type_supported(const MirModule *mod, const MirType *t, int depth) {
    if (!t) return 1;
    if (depth > 16) return 0;
    t = lm_unwrap_ty(t);
    switch (t->kind) {
    case MIR_TY_VOID:
    case MIR_TY_BOOL:
    case MIR_TY_MATH_INT:
    case MIR_TY_I8: case MIR_TY_I16: case MIR_TY_I32: case MIR_TY_I64: case MIR_TY_I128:
    case MIR_TY_U8: case MIR_TY_U16: case MIR_TY_U32: case MIR_TY_U64: case MIR_TY_U128:
    case MIR_TY_CHAR:
        return 1;
    case MIR_TY_ARRAY:
    case MIR_TY_VIEW_SLICE:
    case MIR_TY_VEC:
    case MIR_TY_OPTION:
        return t->inner && lm_type_supported(mod, t->inner, depth + 1);
    case MIR_TY_RESULT:
        return t->inner && t->error &&
               lm_type_supported(mod, t->inner, depth + 1) &&
               lm_type_supported(mod, t->error, depth + 1);
    case MIR_TY_STRUCT:
        return t->name && mir_find_struct(mod, t->name) != NULL;
    case MIR_TY_ENUM:
        return t->name && mir_find_enum(mod, t->name) != NULL;
    default:
        return 0;
    }
}

static const char *lm_wrap_ty(Arena *arena, const char *s) {
    if (!s || strchr(s, ' ') == NULL || s[0] == '(') return s;
    char *b = arena_alloc(arena, strlen(s) + 3);
    sprintf(b, "(%s)", s);
    return b;
}

static const char *lm_ident(Arena *arena, uint32_t lid) {
    char buf[32];
    snprintf(buf, sizeof(buf), "v%u", lid);
    return arena_strdup(arena, buf);
}

static void lm_fmt_u128(unsigned __int128 v, char buf[48]) {
    if (v == 0) { buf[0] = '0'; buf[1] = '\0'; return; }
    char tmp[48];
    int n = 0;
    while (v > 0 && n < 47) { tmp[n++] = (char)('0' + (unsigned)(v % 10u)); v /= 10u; }
    for (int i = 0; i < n; ++i) buf[i] = tmp[n - 1 - i];
    buf[n] = '\0';
}

static const char *lm_const_expr(Arena *arena, const MirType *t, const MirInst *in) {
    t = lm_unwrap_ty(t);
    if (!t || t->kind == MIR_TY_VOID) return "()";
    if (t->kind == MIR_TY_BOOL) return in->int_imm ? "true" : "false";
    char dbuf[64];
    int sgn = 0, w = lm_bv_width(t, &sgn);
    if (t->kind == MIR_TY_MATH_INT) {
        if (in->has_int_imm_hi) {
            unsigned __int128 uv = (((unsigned __int128)in->int_imm_hi) << 64) |
                                   (unsigned __int128)(uint64_t)in->int_imm;
            lm_fmt_u128(uv, dbuf);
            char *r = arena_alloc(arena, 80);
            sprintf(r, "(%s : Int)", dbuf);
            return r;
        }
        char *r = arena_alloc(arena, 64);
        sprintf(r, "(%lld : Int)", (long long)in->int_imm);
        return r;
    }
    if (w > 0) {
        unsigned __int128 uv = in->has_int_imm_hi
            ? ((((unsigned __int128)in->int_imm_hi) << 64) | (unsigned __int128)(uint64_t)in->int_imm)
            : (unsigned __int128)(uint64_t)in->int_imm;
        if (w < 128) uv &= (((unsigned __int128)1) << w) - 1u;
        lm_fmt_u128(uv, dbuf);
        char *r = arena_alloc(arena, 96);
        if (sgn && w != 128) sprintf(r, "(Int%d.ofBitVec (BitVec.ofNat %d %s))", w, w, dbuf);
        else sprintf(r, "(BitVec.ofNat %d %s)", w, dbuf);
        return r;
    }
    return "default";
}

static const char *lm_to_int_expr(Arena *arena, const char *expr, const MirType *t) {
    t = lm_unwrap_ty(t);
    if (!t || t->kind == MIR_TY_MATH_INT) return expr;
    int sgn = 0, w = lm_bv_width(t, &sgn);
    if (w == 0) return expr;
    char *r = arena_alloc(arena, strlen(expr) + 64);
    if (sgn) sprintf(r, "(%s).toInt", expr);
    else sprintf(r, "(Int.ofNat (%s).toNat)", expr);
    return r;
}

static const char *lm_as_bv_expr(Arena *arena, const char *expr, const MirType *t) {
    if (lm_is_sint(t)) {
        char *r = arena_alloc(arena, strlen(expr) + 24);
        sprintf(r, "(%s).toBitVec", expr);
        return r;
    }
    return expr;
}

static const char *lm_wrap_sint_from_bv(Arena *arena, const char *expr, const MirType *t) {
    int sgn = 0, w = lm_bv_width(t, &sgn);
    if (sgn && w > 0 && w != 128) {
        char *r = arena_alloc(arena, strlen(expr) + 32);
        sprintf(r, "(Int%d.ofBitVec (%s))", w, expr);
        return r;
    }
    return expr;
}

static const char *lm_elem_le_lambda(Arena *arena, const MirType *et) {
    et = lm_unwrap_ty(et);
    int sgn = 0, w = lm_bv_width(et, &sgn);
    if (w > 0 && sgn) {
        if (w == 128) return "(fun a b => BitVec.sle a b)";
        return "(fun a b => BitVec.sle a.toBitVec b.toBitVec)";
    }
    if (w > 0) return "(fun a b => BitVec.ule a b)";
    if (et && et->kind == MIR_TY_BOOL) return "(fun a b => (!a) || b)";
    return "(fun a b => decide (a ≤ b))";
}

static const char *lm_elem_lt_lambda(Arena *arena, const MirType *et) {
    et = lm_unwrap_ty(et);
    int sgn = 0, w = lm_bv_width(et, &sgn);
    if (w > 0 && sgn) {
        if (w == 128) return "(fun a b => BitVec.slt a b)";
        return "(fun a b => BitVec.slt a.toBitVec b.toBitVec)";
    }
    if (w > 0) return "(fun a b => BitVec.ult a b)";
    if (et && et->kind == MIR_TY_BOOL) return "(fun a b => (!a) && b)";
    return "(fun a b => decide (a < b))";
}

static const char *lm_tuple_type(Arena *arena, const char *const *parts, uint32_t n) {
    if (n == 0) return "Unit";
    if (n == 1) return parts[0];
    char *buf = NULL; size_t sz = 0;
    FILE *f = open_memstream(&buf, &sz);
    fputc('(', f);
    for (uint32_t i = 0; i < n; ++i) {
        if (i) fputs(" × ", f);
        fputs(lm_wrap_ty(arena, parts[i]), f);
    }
    fputc(')', f);
    fclose(f);
    const char *res = arena_strdup(arena, buf);
    free(buf);
    return res;
}

static void lm_emit_tuple_val(FILE *f, const char *const *vals, uint32_t n) {
    if (n == 0) { fputs("()", f); return; }
    if (n == 1) { fputs(vals[0], f); return; }
    fputc('(', f);
    for (uint32_t i = 0; i < n; ++i) {
        if (i) fputs(", ", f);
        fputs(vals[i], f);
    }
    fputc(')', f);
}

static const char *lm_tuple_proj_str(Arena *arena, const char *base, uint32_t idx, uint32_t n) {
    if (n <= 1) return arena_strdup(arena, base);
    char *buf = NULL; size_t sz = 0;
    FILE *f = open_memstream(&buf, &sz);
    fputs(base, f);
    for (uint32_t k = 0; k < idx; ++k) fputs(".2", f);
    if (idx + 1 < n) fputs(".1", f);
    fclose(f);
    const char *res = arena_strdup(arena, buf);
    free(buf);
    return res;
}

static const char *lm_sym_to_int(Arena *arena, const MirFunc *fn, const MirSymExpr *sx,
                                 const char *const *env) {
    if (!sx) return "(0 : Int)";
    switch (sx->kind) {
    case MIR_SYM_CONST: {
        char *b = arena_alloc(arena, 48);
        sprintf(b, "(%lld : Int)", (long long)sx->value);
        return b;
    }
    case MIR_SYM_LOCAL:
        if (sx->local_id < fn->local_count)
            return lm_to_int_expr(arena, env[sx->local_id], fn->locals[sx->local_id].type);
        return "(0 : Int)";
    case MIR_SYM_ADD_CONST: {
        const char *l = lm_sym_to_int(arena, fn, sx->lhs, env);
        char *b = arena_alloc(arena, strlen(l) + 48);
        sprintf(b, "(%s + (%lld : Int))", l, (long long)sx->value);
        return b;
    }
    case MIR_SYM_MUL_CONST: {
        const char *l = lm_sym_to_int(arena, fn, sx->lhs, env);
        char *b = arena_alloc(arena, strlen(l) + 48);
        sprintf(b, "(%s * (%lld : Int))", l, (long long)sx->scale);
        return b;
    }
    case MIR_SYM_AFFINE: {
        if (sx->local_id >= fn->local_count) return "(0 : Int)";
        const char *l = lm_to_int_expr(arena, env[sx->local_id], fn->locals[sx->local_id].type);
        char *b = arena_alloc(arena, strlen(l) + 80);
        sprintf(b, "((%lld : Int) * %s + (%lld : Int))",
                (long long)sx->scale, l, (long long)sx->value);
        return b;
    }
    default:
        return "(0 : Int)";
    }
}

/* Combined topological sort of structs and enums (handles struct->enum,
 * enum->struct, and self-recursive `owner`/`heap` inductive enums). */
typedef struct {
    const MirStruct *s;
    const MirEnum *e;
    int is_enum;
} LmTypeItem;

typedef struct {
    LmTypeItem *items;
    unsigned char *state; /* 0 = unvisited, 1 = visiting, 2 = emitted */
    uint32_t count, cap;
} LmTypeVec;

static int lm_tv_find(const LmTypeVec *v, int is_enum, const void *ptr) {
    for (uint32_t i = 0; i < v->count; ++i) {
        if (v->items[i].is_enum == is_enum &&
            ((is_enum && v->items[i].e == ptr) || (!is_enum && v->items[i].s == ptr)))
            return (int)i;
    }
    return -1;
}

static void lm_tv_push(LmTypeVec *v, LmTypeItem it) {
    if (lm_tv_find(v, it.is_enum, it.is_enum ? (const void *)it.e : (const void *)it.s) >= 0)
        return;
    if (v->count == v->cap) {
        uint32_t nc = v->cap ? v->cap * 2u : 16u;
        LmTypeItem *ni = realloc(v->items, sizeof(*ni) * nc);
        if (!ni) return;
        v->items = ni;
        v->cap = nc;
    }
    v->items[v->count++] = it;
}

static void lm_emit_type_topo(Arena *arena, FILE *out, const MirModule *mod,
                              LmTypeVec *vec, uint32_t idx);

static void lm_visit_dep_type(Arena *arena, FILE *out, const MirModule *mod,
                              LmTypeVec *vec, const MirType *t, int depth) {
    if (!t || depth > 16) return;
    t = lm_unwrap_ty(t);
    if (t->kind == MIR_TY_ARRAY || t->kind == MIR_TY_VIEW_SLICE ||
        t->kind == MIR_TY_VEC || t->kind == MIR_TY_OPTION) {
        lm_visit_dep_type(arena, out, mod, vec, t->inner, depth + 1);
        return;
    }
    if (t->kind == MIR_TY_RESULT) {
        lm_visit_dep_type(arena, out, mod, vec, t->inner, depth + 1);
        lm_visit_dep_type(arena, out, mod, vec, t->error, depth + 1);
        return;
    }
    if (t->kind == MIR_TY_STRUCT && t->name) {
        const MirStruct *s = mir_find_struct(mod, t->name);
        int di = s ? lm_tv_find(vec, 0, s) : -1;
        if (di >= 0 && vec->state[di] == 0) lm_emit_type_topo(arena, out, mod, vec, (uint32_t)di);
    } else if (t->kind == MIR_TY_ENUM && t->name) {
        const MirEnum *e = mir_find_enum(mod, t->name);
        int di = e ? lm_tv_find(vec, 1, e) : -1;
        if (di >= 0 && vec->state[di] == 0) lm_emit_type_topo(arena, out, mod, vec, (uint32_t)di);
    }
}

static void lm_emit_type_topo(Arena *arena, FILE *out, const MirModule *mod,
                              LmTypeVec *vec, uint32_t idx) {
    if (vec->state[idx] != 0) return;
    vec->state[idx] = 1;
    if (!vec->items[idx].is_enum) {
        const MirStruct *s = vec->items[idx].s;
        for (uint32_t fi = 0; fi < s->field_count; ++fi)
            lm_visit_dep_type(arena, out, mod, vec, s->fields[fi].type, 0);
        fprintf(out, "structure %s where\n", lm_safe_name(arena, s->name));
        for (uint32_t fi = 0; fi < s->field_count; ++fi) {
            fprintf(out, "  %s : %s\n",
                    lm_safe_name(arena, s->fields[fi].name),
                    lm_type_str(arena, mod, s->fields[fi].type));
        }
        fputs("  deriving Inhabited, DecidableEq\n\n", out);
    } else {
        const MirEnum *e = vec->items[idx].e;
        for (uint32_t vi = 0; vi < e->variant_count; ++vi)
            for (uint32_t pi = 0; pi < e->variants[vi].payload_count; ++pi)
                lm_visit_dep_type(arena, out, mod, vec, e->variants[vi].payload_types[pi], 0);
        fprintf(out, "inductive %s where\n", lm_safe_name(arena, e->name));
        int has_base = 0;
        const char *base_ctor = NULL;
        uint32_t base_arity = 0;
        for (uint32_t vi = 0; vi < e->variant_count; ++vi) {
            const MirEnumVariant *ev = &e->variants[vi];
            fprintf(out, "  | %s :", lm_safe_name(arena, ev->name));
            int is_rec = 0;
            for (uint32_t pi = 0; pi < ev->payload_count; ++pi) {
                const MirType *pt = lm_unwrap_ty(ev->payload_types[pi]);
                if (pt && pt->kind == MIR_TY_ENUM && pt->name && !strcmp(pt->name, e->name))
                    is_rec = 1;
                fprintf(out, " %s →", lm_wrap_ty(arena, lm_type_str(arena, mod, ev->payload_types[pi])));
            }
            fprintf(out, " %s\n", lm_safe_name(arena, e->name));
            if (!is_rec && !has_base) {
                has_base = 1;
                base_ctor = lm_safe_name(arena, ev->name);
                base_arity = ev->payload_count;
            }
        }
        fputs("  deriving DecidableEq\n", out);
        if (has_base) {
            fprintf(out, "instance : Inhabited %s := ⟨.%s", lm_safe_name(arena, e->name), base_ctor);
            for (uint32_t pi = 0; pi < base_arity; ++pi) fputs(" default", out);
            fputs("⟩\n\n", out);
        } else {
            fputc('\n', out);
        }
    }
    vec->state[idx] = 2;
}

static void lm_emit_all_types(Arena *arena, FILE *out, const MirModule *mod) {
    LmTypeVec vec = {0};
    for (const MirStruct *s = mod->structs; s; s = s->next) {
        if (s->is_lambda || s->is_opaque) continue;
        int ok = 1;
        for (uint32_t i = 0; i < s->field_count && ok; ++i)
            if (!lm_type_supported(mod, s->fields[i].type, 0)) ok = 0;
        if (ok) lm_tv_push(&vec, (LmTypeItem){ .s = s, .is_enum = 0 });
    }
    for (const MirEnum *e = mod->enums; e; e = e->next) {
        if (e->type_param_count > 0) continue;
        int ok = (e->variant_count > 0);
        for (uint32_t vi = 0; vi < e->variant_count && ok; ++vi)
            for (uint32_t pi = 0; pi < e->variants[vi].payload_count && ok; ++pi)
                if (!lm_type_supported(mod, e->variants[vi].payload_types[pi], 0)) ok = 0;
        if (ok) lm_tv_push(&vec, (LmTypeItem){ .e = e, .is_enum = 1 });
    }
    if (vec.count > 0) {
        vec.state = calloc(vec.count, 1);
        if (vec.state) {
            for (uint32_t i = 0; i < vec.count; ++i)
                if (vec.state[i] == 0) lm_emit_type_topo(arena, out, mod, &vec, i);
            free(vec.state);
        }
    }
    free(vec.items);
}

/* --- CFG Loop Discovery & Pure Functional Translation --- */
typedef struct {
    uint32_t header_bb;
    unsigned char *in_loop;
    uint32_t *live_locals;
    uint32_t live_cnt;
    uint32_t exit_bb;
} LmLoop;

static void lm_dfs_be(const MirFunc *fn, uint32_t u, unsigned char *col,
                      unsigned char *is_hdr) {
    col[u] = 1;
    const MirTerm *t = &fn->blocks[u].term;
    uint32_t succs[2] = { t->target, t->else_target };
    uint32_t sc = (t->kind == MIR_TERM_BR) ? 1u : (t->kind == MIR_TERM_COND_BR ? 2u : 0u);
    for (uint32_t i = 0; i < sc; ++i) {
        uint32_t v = succs[i];
        if (v >= fn->block_count) continue;
        if (col[v] == 1) is_hdr[v] = 1;
        else if (col[v] == 0) lm_dfs_be(fn, v, col, is_hdr);
    }
    col[u] = 2;
}

static void lm_collect_loop(const MirFunc *fn, uint32_t hdr, uint32_t tail, unsigned char *in_lp) {
    uint32_t nb = fn->block_count;
    uint32_t *stk = malloc(sizeof(uint32_t) * nb);
    if (!stk) return;
    uint32_t sp = 0;
    in_lp[hdr] = 1;
    if (!in_lp[tail]) { in_lp[tail] = 1; stk[sp++] = tail; }
    while (sp > 0) {
        uint32_t w = stk[--sp];
        for (uint32_t p = 0; p < nb; ++p) {
            if (in_lp[p]) continue;
            const MirTerm *t = &fn->blocks[p].term;
            if ((t->kind == MIR_TERM_BR && t->target == w) ||
                (t->kind == MIR_TERM_COND_BR && (t->target == w || t->else_target == w))) {
                in_lp[p] = 1;
                stk[sp++] = p;
            }
        }
    }
    free(stk);
}

static int lm_find_loop_hdr(const LmLoop *lps, uint32_t lcnt, uint32_t bi) {
    for (uint32_t i = 0; i < lcnt; ++i)
        if (lps[i].header_bb == bi) return (int)i;
    return -1;
}

static int lm_func_is_recursive(const MirFunc *fn) {
    if (!fn) return 0;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi)
        for (uint32_t ii = 0; ii < fn->blocks[bi].inst_count; ++ii)
            if (fn->blocks[bi].insts[ii].op == MIR_OP_CALL &&
                fn->blocks[bi].insts[ii].callee_name &&
                !strcmp(fn->blocks[bi].insts[ii].callee_name, fn->name))
                return 1;
    return 0;
}

static int lm_func_needs_fuel_rec(const MirModule *mod, const MirFunc *fn,
                                  const MirFunc ***vis, uint32_t *vcnt, uint32_t *vcap) {
    if (!fn || fn->is_extern) return 0;
    for (uint32_t i = 0; i < *vcnt; ++i)
        if ((*vis)[i] == fn) return 1; /* mutual/self cycle requires fuel */
    if (*vcnt == *vcap) {
        uint32_t nc = *vcap ? (*vcap * 2u) : 64u;
        const MirFunc **nv = realloc(*vis, sizeof(*nv) * nc);
        if (!nv) return 1;
        *vis = nv; *vcap = nc;
    }
    (*vis)[(*vcnt)++] = fn;
    unsigned char *col = calloc(fn->block_count ? fn->block_count : 1, 1);
    unsigned char *hdr = calloc(fn->block_count ? fn->block_count : 1, 1);
    if (fn->block_count) lm_dfs_be(fn, 0, col, hdr);
    int has_lp = 0;
    for (uint32_t b = 0; b < fn->block_count; ++b) if (hdr[b]) has_lp = 1;
    free(col); free(hdr);
    if (has_lp) return 1;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi)
        for (uint32_t ii = 0; ii < fn->blocks[bi].inst_count; ++ii)
            if (fn->blocks[bi].insts[ii].op == MIR_OP_CALL && fn->blocks[bi].insts[ii].callee_name) {
                const MirFunc *c = mir_find_func(mod, fn->blocks[bi].insts[ii].callee_name);
                if (c && lm_func_needs_fuel_rec(mod, c, vis, vcnt, vcap)) return 1;
            }
    return 0;
}

static int lm_func_needs_fuel(const MirModule *mod, const MirFunc *fn) {
    const MirFunc **vis = NULL;
    uint32_t vcnt = 0, vcap = 0;
    int r = lm_func_needs_fuel_rec(mod, fn, &vis, &vcnt, &vcap);
    free(vis);
    return r;
}

typedef struct {
    int active;
    uint32_t root_local;
    int kind;              /* 0 = whole local, 1 = struct field, 2 = array/slice/vec index */
    uint32_t field_index;
    const char *index_int; /* captured Int expression string for kind == 2 */
} LmLoan;

typedef struct {
    Arena *arena;
    const MirModule *mod;
    const MirFunc *fn;
    FILE *out;
    LmLoop *loops;
    uint32_t loop_cnt;
    uint32_t *mut_params;
    uint32_t mut_cnt;
    int include_base_ret;
    const char *full_ret_ty;
    int needs_fuel;
    uint32_t tmp_seq;
    LmLoan *loans;
    const char **vec_cap;
    char *err;
    size_t err_cap;
    int failed;
} LmCtx;

static void lm_indent(FILE *f, int ind) {
    for (int i = 0; i < ind; ++i) fputs("  ", f);
}

static const char *lm_fresh(LmCtx *ctx, const char *pfx) {
    char buf[48];
    snprintf(buf, sizeof(buf), "%s%u", pfx, ctx->tmp_seq++);
    return arena_strdup(ctx->arena, buf);
}

static const char *lm_load_path(LmCtx *ctx, const MirPath *p, const char *const *env, int ind) {
    if (!p || p->root_local >= ctx->fn->local_count) {
        snprintf(ctx->err, ctx->err_cap, "lean-model: invalid path in '%s'", ctx->fn->name);
        ctx->failed = 1;
        return NULL;
    }
    const char *cur = env[p->root_local];
    const MirType *cty = lm_unwrap_ty(ctx->fn->locals[p->root_local].type);
    for (uint32_t k = 0; k < p->proj_count; ++k) {
        const MirProj *pr = &p->projs[k];
        if (pr->kind == MIR_PROJ_DEREF) {
            cty = cty ? lm_unwrap_ty(cty->inner) : NULL;
            continue;
        }
        if (pr->kind == MIR_PROJ_FIELD && cty && cty->kind == MIR_TY_STRUCT) {
            const MirStruct *st = mir_find_struct(ctx->mod, cty->name);
            if (!st || pr->field_index >= st->field_count) {
                snprintf(ctx->err, ctx->err_cap, "lean-model: bad field index in '%s'", ctx->fn->name);
                ctx->failed = 1;
                return NULL;
            }
            const char *fnm = lm_safe_name(ctx->arena, st->fields[pr->field_index].name);
            char *next = arena_alloc(ctx->arena, strlen(cur) + strlen(fnm) + 8);
            sprintf(next, "(%s).%s", cur, fnm);
            cur = next;
            cty = lm_unwrap_ty(st->fields[pr->field_index].type);
        } else if (pr->kind == MIR_PROJ_INDEX && cty &&
                   (cty->kind == MIR_TY_ARRAY || cty->kind == MIR_TY_VIEW_SLICE || cty->kind == MIR_TY_VEC)) {
            const char *idx_i = lm_sym_to_int(ctx->arena, ctx->fn, &pr->index_expr, env);
            const char *tv = lm_fresh(ctx, "_el");
            lm_indent(ctx->out, ind);
            fprintf(ctx->out, "let %s ← %s (%s) (%s)\n", tv,
                    cty->kind == MIR_TY_ARRAY ? "wky_vget" : "wky_lget", cur, idx_i);
            cur = tv;
            cty = lm_unwrap_ty(cty->inner);
        } else {
            snprintf(ctx->err, ctx->err_cap, "lean-model: unsupported projection in '%s'", ctx->fn->name);
            ctx->failed = 1;
            return NULL;
        }
    }
    return cur;
}

static int lm_writeback_local(LmCtx *ctx, uint32_t rl, const char *val,
                              const char **env, int ind, int depth) {
    if (depth > 8 || rl >= ctx->fn->local_count) return 0;
    env[rl] = val;
    if (!ctx->loans[rl].active) return 1;
    LmLoan ln = ctx->loans[rl];
    uint32_t parent = ln.root_local;
    if (ln.kind == 0) {
        return lm_writeback_local(ctx, parent, val, env, ind, depth + 1);
    }
    if (ln.kind == 1) {
        const MirType *rty = lm_unwrap_ty(ctx->fn->locals[parent].type);
        const MirStruct *st = (rty && rty->kind == MIR_TY_STRUCT) ? mir_find_struct(ctx->mod, rty->name) : NULL;
        if (!st || ln.field_index >= st->field_count) {
            snprintf(ctx->err, ctx->err_cap, "lean-model: bad field loan writeback in '%s'", ctx->fn->name);
            ctx->failed = 1;
            return 0;
        }
        const char *nv = lm_fresh(ctx, "_st");
        lm_indent(ctx->out, ind);
        fprintf(ctx->out, "let %s := { %s with %s := %s }\n", nv, env[parent],
                lm_safe_name(ctx->arena, st->fields[ln.field_index].name), val);
        return lm_writeback_local(ctx, parent, nv, env, ind, depth + 1);
    }
    if (ln.kind == 2 && ln.index_int) {
        const MirType *rty = lm_unwrap_ty(ctx->fn->locals[parent].type);
        if (!rty || (rty->kind != MIR_TY_ARRAY && rty->kind != MIR_TY_VIEW_SLICE && rty->kind != MIR_TY_VEC)) {
            snprintf(ctx->err, ctx->err_cap, "lean-model: bad index loan writeback in '%s'", ctx->fn->name);
            ctx->failed = 1;
            return 0;
        }
        const char *nv = lm_fresh(ctx, "_ar");
        lm_indent(ctx->out, ind);
        fprintf(ctx->out, "let %s ← %s (%s) (%s) (%s)\n", nv,
                rty->kind == MIR_TY_ARRAY ? "wky_vset" : "wky_lset",
                env[parent], ln.index_int, val);
        return lm_writeback_local(ctx, parent, nv, env, ind, depth + 1);
    }
    return 0;
}

static int lm_store_path(LmCtx *ctx, const MirPath *p, const char *val,
                         const char **env, int ind) {
    uint32_t rl = p->root_local;
    if (rl >= ctx->fn->local_count) return 0;
    if (p->proj_count == 0)
        return lm_writeback_local(ctx, rl, val, env, ind, 0);
    if (p->proj_count == 1 && p->projs[0].kind == MIR_PROJ_FIELD) {
        const MirType *rty = lm_unwrap_ty(ctx->fn->locals[rl].type);
        const MirStruct *st = (rty && rty->kind == MIR_TY_STRUCT) ? mir_find_struct(ctx->mod, rty->name) : NULL;
        if (!st || p->projs[0].field_index >= st->field_count) return 0;
        const char *nv = lm_fresh(ctx, "_st");
        lm_indent(ctx->out, ind);
        fprintf(ctx->out, "let %s := { %s with %s := %s }\n", nv, env[rl],
                lm_safe_name(ctx->arena, st->fields[p->projs[0].field_index].name), val);
        return lm_writeback_local(ctx, rl, nv, env, ind, 0);
    }
    if (p->proj_count == 1 && p->projs[0].kind == MIR_PROJ_INDEX) {
        const MirType *rty = lm_unwrap_ty(ctx->fn->locals[rl].type);
        if (!rty || (rty->kind != MIR_TY_ARRAY && rty->kind != MIR_TY_VIEW_SLICE && rty->kind != MIR_TY_VEC))
            return 0;
        const char *idx_i = lm_sym_to_int(ctx->arena, ctx->fn, &p->projs[0].index_expr, env);
        const char *nv = lm_fresh(ctx, "_ar");
        lm_indent(ctx->out, ind);
        fprintf(ctx->out, "let %s ← %s (%s) (%s) (%s)\n", nv,
                rty->kind == MIR_TY_ARRAY ? "wky_vset" : "wky_lset",
                env[rl], idx_i, val);
        return lm_writeback_local(ctx, rl, nv, env, ind, 0);
    }
    snprintf(ctx->err, ctx->err_cap, "lean-model: nested store projection unsupported in '%s'", ctx->fn->name);
    ctx->failed = 1;
    return 0;
}

static void lm_emit_ret_tuple_wrapped(LmCtx *ctx, const char *ret_val,
                                      const char *const *env, int in_sum_join) {
    uint32_t cnt = (ctx->include_base_ret ? 1u : 0u) + ctx->mut_cnt;
    const char **parts = arena_alloc(ctx->arena, sizeof(*parts) * (cnt ? cnt : 1u));
    uint32_t k = 0;
    if (ctx->include_base_ret) parts[k++] = ret_val ? ret_val : "()";
    for (uint32_t m = 0; m < ctx->mut_cnt; ++m)
        parts[k++] = env[ctx->fn->params[ctx->mut_params[m]].local_id];
    fputs(in_sum_join ? ".ok (Sum.inl " : ".ok ", ctx->out);
    lm_emit_tuple_val(ctx->out, parts, cnt);
    if (in_sum_join) fputc(')', ctx->out);
}

static void lm_emit_func_call(LmCtx *ctx, const MirInst *in, const char **env, int ind) {
    const MirFunc *callee = in->callee_name ? mir_find_func(ctx->mod, in->callee_name) : NULL;
    if (!callee || callee->is_extern || callee->assurance.has_unsafe ||
        callee->assurance.has_inline_asm || callee->block_count == 0) {
        snprintf(ctx->err, ctx->err_cap, "lean-model: extern/unsafe/unknown call '%s' in '%s' (fail-closed)",
                 in->callee_name ? in->callee_name : "?", ctx->fn->name);
        ctx->failed = 1;
        return;
    }
    uint32_t c_mut_cnt = 0;
    uint32_t *c_mut = callee->param_count ? arena_alloc(ctx->arena, sizeof(*c_mut) * callee->param_count) : NULL;
    for (uint32_t i = 0; i < callee->param_count; ++i)
        if (callee->params[i].mode == MIR_MODE_MUT || callee->params[i].mode == MIR_MODE_OUT)
            c_mut[c_mut_cnt++] = i;
    int c_needs_fuel = lm_func_needs_fuel(ctx->mod, callee);
    const char **arg_exprs = in->arg_count ? arena_alloc(ctx->arena, sizeof(*arg_exprs) * in->arg_count) : NULL;
    for (uint32_t i = 0; i < in->arg_count; ++i) {
        arg_exprs[i] = lm_load_path(ctx, &in->args[i].path, env, ind);
        if (ctx->failed) return;
    }
    int c_has_ret = (callee->ret_type && callee->ret_type->kind != MIR_TY_VOID);
    int c_inc_base = (c_has_ret || c_mut_cnt == 0);
    uint32_t rcnt = (c_inc_base ? 1u : 0u) + c_mut_cnt;
    const char *resv = lm_fresh(ctx, "_call");
    lm_indent(ctx->out, ind);
    fprintf(ctx->out, "let %s ← %s", resv, lm_safe_name(ctx->arena, callee->name));
    if (c_needs_fuel) fputs(" fuel", ctx->out);
    for (uint32_t i = 0; i < in->arg_count; ++i) fprintf(ctx->out, " (%s)", arg_exprs[i]);
    fputc('\n', ctx->out);
    if (c_has_ret && in->dst_local != MIR_NO_LOCAL && in->dst_local < ctx->fn->local_count)
        env[in->dst_local] = lm_tuple_proj_str(ctx->arena, resv, 0, rcnt);
    for (uint32_t m = 0; m < c_mut_cnt; ++m) {
        uint32_t ai = c_mut[m];
        if (ai >= in->arg_count) continue;
        const char *mp = lm_tuple_proj_str(ctx->arena, resv, (c_inc_base ? 1u : 0u) + m, rcnt);
        if (!lm_store_path(ctx, &in->args[ai].path, mp, env, ind)) return;
    }
}

static void lm_emit_inst(LmCtx *ctx, const MirInst *in, const char **env, int ind) {
    const MirFunc *fn = ctx->fn;
    uint32_t lc = fn->local_count;
    if (in->is_ghost) return;
    switch (in->op) {
    case MIR_OP_NOP:
    case MIR_OP_END_SCOPE:
    case MIR_OP_DROP:
    case MIR_OP_FREE:
    case MIR_OP_LOOP_INDEX:
    case MIR_OP_ASSUME:
    case MIR_OP_FINISH_STRUCT:
        break;
    case MIR_OP_END_LOAN:
        if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
            ctx->loans[in->dst_local].active = 0;
        break;
    case MIR_OP_CONST_FLOAT:
        snprintf(ctx->err, ctx->err_cap,
                 "lean-model: floating-point constants in '%s' are deferred (fail-closed)", fn->name);
        ctx->failed = 1;
        break;
    case MIR_OP_CONST_INT:
        if (in->dst_local < lc)
            env[in->dst_local] = lm_const_expr(ctx->arena, fn->locals[in->dst_local].type, in);
        break;
    case MIR_OP_CONST_BOOL:
        if (in->dst_local < lc)
            env[in->dst_local] = in->int_imm ? "true" : "false";
        break;
    case MIR_OP_CONST_STR:
        if (in->dst_local < lc) {
            const char *se = "[]";
            if (in->str_imm && lm_emit_const_str_bytes(ctx->arena, in, &se))
                env[in->dst_local] = se;
            else
                env[in->dst_local] = "[]";
        }
        break;
    case MIR_OP_CONST_NULL:
        if (in->dst_local < lc)
            env[in->dst_local] = "default";
        break;
    case MIR_OP_COPY:
    case MIR_OP_MOVE:
    case MIR_OP_LOAD:
        if (in->dst_local < lc && in->has_src_path) {
            const char *v = lm_load_path(ctx, &in->src_path, env, ind);
            if (!ctx->failed) env[in->dst_local] = v;
        }
        break;
    case MIR_OP_LOAN_READ:
    case MIR_OP_LOAN_MUT:
    case MIR_OP_SUBVIEW:
        if (in->dst_local < lc && in->has_src_path) {
            const char *v = lm_load_path(ctx, &in->src_path, env, ind);
            if (!ctx->failed) {
                env[in->dst_local] = v;
                if (in->op == MIR_OP_LOAN_MUT && in->src_path.root_local < lc) {
                    if (in->src_path.proj_count == 0) {
                        ctx->loans[in->dst_local] = (LmLoan){
                            .active = 1, .root_local = in->src_path.root_local, .kind = 0
                        };
                    } else if (in->src_path.proj_count == 1 &&
                               in->src_path.projs[0].kind == MIR_PROJ_FIELD) {
                        ctx->loans[in->dst_local] = (LmLoan){
                            .active = 1, .root_local = in->src_path.root_local,
                            .kind = 1, .field_index = in->src_path.projs[0].field_index
                        };
                    } else if (in->src_path.proj_count == 1 &&
                               in->src_path.projs[0].kind == MIR_PROJ_INDEX) {
                        const char *idx_i = lm_sym_to_int(ctx->arena, fn, &in->src_path.projs[0].index_expr, env);
                        ctx->loans[in->dst_local] = (LmLoan){
                            .active = 1, .root_local = in->src_path.root_local,
                            .kind = 2, .index_int = idx_i
                        };
                    } else {
                        snprintf(ctx->err, ctx->err_cap,
                                 "lean-model: nested mut loan projection unsupported in '%s'", fn->name);
                        ctx->failed = 1;
                    }
                }
            }
        }
        break;
    case MIR_OP_STORE:
    case MIR_OP_REINIT:
        if (in->has_dst_path && in->has_src_path) {
            const char *v = lm_load_path(ctx, &in->src_path, env, ind);
            if (!ctx->failed) lm_store_path(ctx, &in->dst_path, v, env, ind);
        }
        break;
    case MIR_OP_VEC_NEW:
        if (in->dst_local < lc) {
            const char *vty = lm_type_str(ctx->arena, ctx->mod, fn->locals[in->dst_local].type);
            char *nil_e = arena_alloc(ctx->arena, strlen(vty) + 12);
            sprintf(nil_e, "([] : %s)", vty);
            env[in->dst_local] = nil_e;
            if (ctx->vec_cap) ctx->vec_cap[in->dst_local] = "(0 : Int64)";
        }
        break;
    case MIR_OP_VEC_RESERVE:
        if (in->has_dst_path && !in->dst_path.proj_count && in->dst_path.root_local < lc &&
            in->has_src_path && ctx->vec_cap) {
            uint32_t vl = in->dst_path.root_local;
            const char *req = lm_load_path(ctx, &in->src_path, env, ind);
            const char *req_i = lm_to_int_expr(ctx->arena, req,
                                               mir_resolve_path_type(ctx->mod, fn, &in->src_path));
            const char *cur_c = ctx->vec_cap[vl] ? ctx->vec_cap[vl] : "(0 : Int64)";
            const char *nc = lm_fresh(ctx, "_vc");
            lm_indent(ctx->out, ind);
            fprintf(ctx->out, "let %s : Int64 := Int64.ofInt (max (%s).toInt (%s))\n", nc, cur_c, req_i);
            ctx->vec_cap[vl] = nc;
        }
        if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) env[in->dst_local] = "true";
        break;
    case MIR_OP_VEC_CAPACITY:
        if (in->dst_local < lc && in->has_src_path) {
            uint32_t vl = in->src_path.root_local;
            const char *cur_c = (vl < lc && ctx->vec_cap && ctx->vec_cap[vl])
                ? ctx->vec_cap[vl] : NULL;
            const char *cv = lm_fresh(ctx, "_cap");
            lm_indent(ctx->out, ind);
            if (cur_c) {
                fprintf(ctx->out, "let %s : Int64 := %s\n", cv, cur_c);
            } else {
                const char *src = lm_load_path(ctx, &in->src_path, env, ind);
                fprintf(ctx->out, "let %s : Int64 := Int64.ofInt (%s).length\n", cv, src);
            }
            const MirType *dt = lm_unwrap_ty(fn->locals[in->dst_local].type);
            if (dt && !lm_is_sint(dt) && lm_bv_width(dt, NULL) == 64) {
                const char *bv = lm_fresh(ctx, "_capb");
                lm_indent(ctx->out, ind);
                fprintf(ctx->out, "let %s : BitVec 64 := (%s).toBitVec\n", bv, cv);
                env[in->dst_local] = bv;
            } else {
                env[in->dst_local] = cv;
            }
        }
        break;
    case MIR_OP_VEC_PUSH:
        if (in->has_dst_path && in->has_src_path && !in->dst_path.proj_count && in->dst_path.root_local < lc) {
            uint32_t vl = in->dst_path.root_local;
            const char *v = lm_load_path(ctx, &in->src_path, env, ind);
            if (!ctx->failed) {
                if (ctx->vec_cap) {
                    const char *cur_c = ctx->vec_cap[vl] ? ctx->vec_cap[vl] : "(0 : Int64)";
                    const char *nc = lm_fresh(ctx, "_gc");
                    lm_indent(ctx->out, ind);
                    fprintf(ctx->out, "let %s : Int64 := wky_vec_grow_cap (%s) (%s).length\n", nc, cur_c, env[vl]);
                    ctx->vec_cap[vl] = nc;
                }
                const char *nv = lm_fresh(ctx, "_vp");
                lm_indent(ctx->out, ind);
                fprintf(ctx->out, "let %s := (%s) ++ [%s]\n", nv, env[vl], v);
                lm_writeback_local(ctx, vl, nv, env, ind, 0);
            }
        }
        break;
    case MIR_OP_VEC_POP:
        if (in->has_src_path && !in->src_path.proj_count && in->src_path.root_local < lc) {
            uint32_t vl = in->src_path.root_local;
            const char *pr = lm_fresh(ctx, "_pop");
            lm_indent(ctx->out, ind);
            fprintf(ctx->out, "let %s ← wky_lpop (%s)\n", pr, env[vl]);
            if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                char *f1 = arena_alloc(ctx->arena, strlen(pr) + 4);
                sprintf(f1, "%s.1", pr);
                env[in->dst_local] = f1;
            }
            char *f2 = arena_alloc(ctx->arena, strlen(pr) + 4);
            sprintf(f2, "%s.2", pr);
            lm_writeback_local(ctx, vl, f2, env, ind, 0);
        }
        break;
    case MIR_OP_VEC_EDIT: {
        unsigned kind = (unsigned)in->int_imm & MIR_VEC_EDIT_KIND_MASK;
        unsigned flags = (unsigned)in->int_imm >> MIR_VEC_EDIT_RANGE_SHIFT;
        if ((flags & MIR_SLICE_DYN_RANGE) || in->dst_local != MIR_NO_LOCAL ||
            !in->has_dst_path || in->dst_path.proj_count != 0 || in->dst_path.root_local >= lc) {
            snprintf(ctx->err, ctx->err_cap,
                     "lean-model: dynamic/fallible vec edit unsupported in '%s'", fn->name);
            ctx->failed = 1;
            break;
        }
        uint32_t vl = in->dst_path.root_local;
        unsigned next = 0;
        const char *lo_e = "(0 : Int)";
        const char *hi_e = NULL;
        const char *step_e = NULL;
        if (flags & MIR_SLICE_START) {
            const char *lv = lm_load_path(ctx, &in->args[next].path, env, ind);
            lo_e = lm_to_int_expr(ctx->arena, lv, mir_resolve_path_type(ctx->mod, fn, &in->args[next].path));
            next++;
            if (flags & MIR_SLICE_START_FROM_END) {
                char *fe = arena_alloc(ctx->arena, strlen(env[vl]) + strlen(lo_e) + 48);
                sprintf(fe, "(Int.ofNat (%s).length - %s)", env[vl], lo_e);
                lo_e = fe;
            }
        } else if (kind == MIR_VEC_EXTEND) {
            char *el = arena_alloc(ctx->arena, strlen(env[vl]) + 32);
            sprintf(el, "(Int.ofNat (%s).length)", env[vl]);
            lo_e = el;
        }
        if (flags & MIR_SLICE_END) {
            const char *hv = lm_load_path(ctx, &in->args[next].path, env, ind);
            hi_e = lm_to_int_expr(ctx->arena, hv, mir_resolve_path_type(ctx->mod, fn, &in->args[next].path));
            next++;
            if (flags & MIR_SLICE_END_FROM_END) {
                char *fe = arena_alloc(ctx->arena, strlen(env[vl]) + strlen(hi_e) + 48);
                sprintf(fe, "(Int.ofNat (%s).length - %s)", env[vl], hi_e);
                hi_e = fe;
            }
            if (flags & MIR_SLICE_INCLUSIVE) {
                char *inc = arena_alloc(ctx->arena, strlen(hi_e) + 16);
                sprintf(inc, "(%s + 1)", hi_e);
                hi_e = inc;
            }
        } else {
            char *el = arena_alloc(ctx->arena, strlen(env[vl]) + 32);
            sprintf(el, "(Int.ofNat (%s).length)", env[vl]);
            hi_e = el;
        }
        if ((flags & MIR_SLICE_STEP) && next < in->arg_count) {
            const char *stv = lm_load_path(ctx, &in->args[next].path, env, ind);
            step_e = lm_to_int_expr(ctx->arena, stv, mir_resolve_path_type(ctx->mod, fn, &in->args[next].path));
        }
        if (ctx->failed) return;
        const char *nv = lm_fresh(ctx, "_ve");
        lm_indent(ctx->out, ind);
        if (kind == MIR_VEC_DRAIN) {
            if (step_e)
                fprintf(ctx->out, "let %s ← wky_ldrain_step (%s) (%s) (%s) (%s)\n", nv, env[vl], lo_e, hi_e, step_e);
            else
                fprintf(ctx->out, "let %s ← wky_ldrain (%s) (%s) (%s)\n", nv, env[vl], lo_e, hi_e);
        } else if (kind == MIR_VEC_INSERT && in->has_src_path) {
            const char *sv = lm_load_path(ctx, &in->src_path, env, ind);
            fprintf(ctx->out, "let %s ← wky_linsert_at (%s) (%s) (%s)\n", nv, env[vl], lo_e, sv);
        } else if (kind == MIR_VEC_EXTEND && in->has_src_path) {
            const char *sv = lm_load_path(ctx, &in->src_path, env, ind);
            fprintf(ctx->out, "let %s := (%s) ++ (%s)\n", nv, env[vl], sv);
        } else if (kind == MIR_VEC_SPLICE && in->has_src_path) {
            const char *sv = lm_load_path(ctx, &in->src_path, env, ind);
            if (step_e)
                fprintf(ctx->out, "let %s ← wky_lsplice_step (%s) (%s) (%s) (%s) (%s)\n", nv, env[vl], lo_e, hi_e, step_e, sv);
            else
                fprintf(ctx->out, "let %s ← wky_lsplice (%s) (%s) (%s) (%s)\n", nv, env[vl], lo_e, hi_e, sv);
        } else {
            snprintf(ctx->err, ctx->err_cap, "lean-model: unrecognized vec edit in '%s'", fn->name);
            ctx->failed = 1;
            break;
        }
        lm_writeback_local(ctx, vl, nv, env, ind, 0);
        break;
    }
    case MIR_OP_SLICE_LEN:
        if (in->dst_local < lc && in->has_src_path) {
            const MirType *st = lm_unwrap_ty(mir_resolve_path_type(ctx->mod, fn, &in->src_path));
            const char *src = lm_load_path(ctx, &in->src_path, env, ind);
            const char *nv = lm_fresh(ctx, "_ln");
            lm_indent(ctx->out, ind);
            if (st && st->kind == MIR_TY_ARRAY)
                fprintf(ctx->out, "let %s : Int64 := (%llu : Int64)\n", nv, (unsigned long long)st->array_len);
            else
                fprintf(ctx->out, "let %s : Int64 := Int64.ofInt (%s).length\n", nv, src);
            env[in->dst_local] = nv;
        }
        break;
    case MIR_OP_SLICE_FILL:
        if (in->has_dst_path && in->has_src_path) {
            const MirType *dt = lm_unwrap_ty(mir_resolve_path_type(ctx->mod, fn, &in->dst_path));
            const char *dv = lm_load_path(ctx, &in->dst_path, env, ind);
            const char *fv = lm_load_path(ctx, &in->src_path, env, ind);
            const char *nv = lm_fresh(ctx, "_fl");
            lm_indent(ctx->out, ind);
            fprintf(ctx->out, "let %s := %s (%s) (%s)\n", nv,
                    (dt && dt->kind == MIR_TY_ARRAY) ? "wky_vfill" : "wky_lfill", dv, fv);
            lm_store_path(ctx, &in->dst_path, nv, env, ind);
        }
        break;
    case MIR_OP_SLICE_COPY:
        if (in->has_dst_path && in->has_src_path) {
            const MirType *dt = lm_unwrap_ty(mir_resolve_path_type(ctx->mod, fn, &in->dst_path));
            const MirType *st = lm_unwrap_ty(mir_resolve_path_type(ctx->mod, fn, &in->src_path));
            const char *dv = lm_load_path(ctx, &in->dst_path, env, ind);
            const char *sv = lm_load_path(ctx, &in->src_path, env, ind);
            const char *sv_l = (st && st->kind == MIR_TY_ARRAY)
                ? arena_alloc(ctx->arena, strlen(sv) + 12) : sv;
            if (st && st->kind == MIR_TY_ARRAY) sprintf((char *)sv_l, "(%s).toList", sv);
            const char *nv = lm_fresh(ctx, "_cp");
            lm_indent(ctx->out, ind);
            if (dt && dt->kind == MIR_TY_ARRAY)
                fprintf(ctx->out, "let %s ← wky_vcopy (%s) (%s)\n", nv, dv, sv_l);
            else
                fprintf(ctx->out, "let %s ← wky_lcopy (%s) (%s)\n", nv, dv, sv_l);
            lm_store_path(ctx, &in->dst_path, nv, env, ind);
        }
        break;
    case MIR_OP_SLICE_SORT:
        if (in->has_dst_path) {
            const MirType *dt = lm_unwrap_ty(mir_resolve_path_type(ctx->mod, fn, &in->dst_path));
            if (!dt || (dt->kind != MIR_TY_ARRAY && dt->kind != MIR_TY_VIEW_SLICE && dt->kind != MIR_TY_VEC)) {
                snprintf(ctx->err, ctx->err_cap, "lean-model: unsupported sort target in '%s'", fn->name);
                ctx->failed = 1;
                break;
            }
            const char *dv = lm_load_path(ctx, &in->dst_path, env, ind);
            const char *le = lm_elem_le_lambda(ctx->arena, dt->inner);
            const char *nv = lm_fresh(ctx, "_sr");
            lm_indent(ctx->out, ind);
            fprintf(ctx->out, "let %s := %s %s (%s)\n", nv,
                    dt->kind == MIR_TY_ARRAY ? "wky_vsort" : "wky_lsort", le, dv);
            lm_store_path(ctx, &in->dst_path, nv, env, ind);
        }
        break;
    case MIR_OP_SLICE_COMPARE:
        if (in->dst_local < lc && in->has_src_path && in->has_src2_path) {
            const MirType *lt = lm_unwrap_ty(mir_resolve_path_type(ctx->mod, fn, &in->src_path));
            const MirType *rt = lm_unwrap_ty(mir_resolve_path_type(ctx->mod, fn, &in->src2_path));
            const char *lv = lm_load_path(ctx, &in->src_path, env, ind);
            const char *rv = lm_load_path(ctx, &in->src2_path, env, ind);
            const char *ll = (lt && lt->kind == MIR_TY_ARRAY)
                ? arena_alloc(ctx->arena, strlen(lv) + 12) : lv;
            const char *rl = (rt && rt->kind == MIR_TY_ARRAY)
                ? arena_alloc(ctx->arena, strlen(rv) + 12) : rv;
            if (lt && lt->kind == MIR_TY_ARRAY) sprintf((char *)ll, "(%s).toList", lv);
            if (rt && rt->kind == MIR_TY_ARRAY) sprintf((char *)rl, "(%s).toList", rv);
            const char *nv = lm_fresh(ctx, "_sc");
            lm_indent(ctx->out, ind);
            if (in->int_imm != 0) {
                fprintf(ctx->out, "let %s := ((%s) == (%s))\n", nv, ll, rl);
            } else {
                const char *ordv = lm_fresh(ctx, "_ord");
                const char *lt_fn = lm_elem_lt_lambda(ctx->arena, lt ? lt->inner : NULL);
                fprintf(ctx->out, "let %s := wky_lcmp (fun a b => a == b) %s (%s) (%s)\n",
                        ordv, lt_fn, ll, rl);
                lm_indent(ctx->out, ind);
                const char *cmp_e = "==";
                switch (in->sub_op) {
                case MIR_CMP_EQ: cmp_e = "=="; break;
                case MIR_CMP_NE: cmp_e = "!="; break;
                case MIR_CMP_LT: cmp_e = "<"; break;
                case MIR_CMP_LE: cmp_e = "≤"; break;
                case MIR_CMP_GT: cmp_e = ">"; break;
                case MIR_CMP_GE: cmp_e = "≥"; break;
                default: break;
                }
                if (in->sub_op == MIR_CMP_EQ || in->sub_op == MIR_CMP_NE)
                    fprintf(ctx->out, "let %s := ((%s) %s (0 : Int32))\n", nv, ordv, cmp_e);
                else
                    fprintf(ctx->out, "let %s := decide ((%s) %s (0 : Int32))\n", nv, ordv, cmp_e);
            }
            env[in->dst_local] = nv;
        }
        break;
    case MIR_OP_SLICE_QUERY:
        if (in->dst_local < lc && in->has_src_path && in->has_src2_path) {
            const MirType *lt = lm_unwrap_ty(mir_resolve_path_type(ctx->mod, fn, &in->src_path));
            const char *lv = lm_load_path(ctx, &in->src_path, env, ind);
            const char *needle = lm_load_path(ctx, &in->src2_path, env, ind);
            const char *ll = (lt && lt->kind == MIR_TY_ARRAY)
                ? arena_alloc(ctx->arena, strlen(lv) + 12) : lv;
            if (lt && lt->kind == MIR_TY_ARRAY) sprintf((char *)ll, "(%s).toList", lv);
            const char *nv = lm_fresh(ctx, "_sq");
            lm_indent(ctx->out, ind);
            if (in->int_imm == MIR_SLICE_COUNT_MATCHES) {
                const MirType *dt = lm_unwrap_ty(fn->locals[in->dst_local].type);
                fprintf(ctx->out, "let %s := %s(wky_lcount (%s) (%s))%s\n", nv,
                        lm_is_sint(dt) ? "Int64.ofBitVec " : "", ll, needle, "");
            } else if (in->int_imm == MIR_SLICE_CONTAINS) {
                fprintf(ctx->out, "let %s := wky_lcontains (%s) (%s)\n", nv, ll, needle);
            } else {
                const MirType *dt = lm_unwrap_ty(fn->locals[in->dst_local].type);
                int want_sint = (dt && dt->kind == MIR_TY_OPTION && lm_is_sint(dt->inner));
                if (want_sint)
                    fprintf(ctx->out, "let %s := (wky_lfind (%s) (%s)).map Int64.ofBitVec\n", nv, ll, needle);
                else
                    fprintf(ctx->out, "let %s := wky_lfind (%s) (%s)\n", nv, ll, needle);
            }
            env[in->dst_local] = nv;
        }
        break;
    case MIR_OP_SLICE_SUB:
        if (in->dst_local < lc && in->has_src_path) {
            const MirType *st = lm_unwrap_ty(mir_resolve_path_type(ctx->mod, fn, &in->src_path));
            const char *sv = lm_load_path(ctx, &in->src_path, env, ind);
            const char *sl = (st && st->kind == MIR_TY_ARRAY)
                ? arena_alloc(ctx->arena, strlen(sv) + 12) : sv;
            if (st && st->kind == MIR_TY_ARRAY) sprintf((char *)sl, "(%s).toList", sv);
            const char *lo_e = in->has_src2_path
                ? lm_to_int_expr(ctx->arena, lm_load_path(ctx, &in->src2_path, env, ind),
                                 mir_resolve_path_type(ctx->mod, fn, &in->src2_path))
                : "(0 : Int)";
            const char *hi_e = (in->arg_count >= 1)
                ? lm_to_int_expr(ctx->arena, lm_load_path(ctx, &in->args[0].path, env, ind),
                                 mir_resolve_path_type(ctx->mod, fn, &in->args[0].path))
                : NULL;
            const char *nv = lm_fresh(ctx, "_sub");
            lm_indent(ctx->out, ind);
            if (hi_e)
                fprintf(ctx->out, "let %s ← wky_lsub (%s) (%s) (%s)\n", nv, sl, lo_e, hi_e);
            else
                fprintf(ctx->out, "let %s ← wky_lsub (%s) (%s) (Int.ofNat (%s).length)\n", nv, sl, lo_e, sl);
            env[in->dst_local] = nv;
        }
        break;
    case MIR_OP_CHECKED_BINOP:
    case MIR_OP_WRAP_BINOP: {
        if (in->dst_local >= lc || !in->has_src_path || !in->has_src2_path) break;
        const MirType *dt = lm_unwrap_ty(fn->locals[in->dst_local].type);
        const char *l = lm_load_path(ctx, &in->src_path, env, ind);
        const char *r = lm_load_path(ctx, &in->src2_path, env, ind);
        if (ctx->failed) return;
        int sgn = 0, w = lm_bv_width(dt, &sgn);
        const char *nv = lm_fresh(ctx, "_b");
        lm_indent(ctx->out, ind);
        if (dt && dt->kind == MIR_TY_MATH_INT) {
            const char *op = in->sub_op == MIR_BIN_ADD ? "+" : in->sub_op == MIR_BIN_SUB ? "-" :
                             in->sub_op == MIR_BIN_MUL ? "*" : in->sub_op == MIR_BIN_DIV ? "/" : "%";
            if (in->op == MIR_OP_CHECKED_BINOP && (in->sub_op == MIR_BIN_DIV || in->sub_op == MIR_BIN_MOD))
                fprintf(ctx->out, "let %s ← if (%s) == 0 then .error .divByZero else .ok ((%s) %s (%s))\n",
                        nv, r, l, op, r);
            else
                fprintf(ctx->out, "let %s := (%s) %s (%s)\n", nv, l, op, r);
        } else if (in->op == MIR_OP_CHECKED_BINOP && w > 0 && in->sub_op <= MIR_BIN_MOD) {
            const char *fn_nm = NULL;
            switch (in->sub_op) {
            case MIR_BIN_ADD: fn_nm = sgn ? "wky_cadd_sbv" : "wky_cadd_u"; break;
            case MIR_BIN_SUB: fn_nm = sgn ? "wky_csub_sbv" : "wky_csub_u"; break;
            case MIR_BIN_MUL: fn_nm = sgn ? "wky_cmul_sbv" : "wky_cmul_u"; break;
            case MIR_BIN_DIV: fn_nm = sgn ? "wky_cdiv_sbv" : "wky_cdiv_u"; break;
            case MIR_BIN_MOD: fn_nm = sgn ? "wky_cmod_sbv" : "wky_cmod_u"; break;
            default: break;
            }
            const char *bv_res = lm_fresh(ctx, "_bv");
            fprintf(ctx->out, "let %s ← %s (%s) (%s)\n", bv_res, fn_nm,
                    lm_as_bv_expr(ctx->arena, l, dt), lm_as_bv_expr(ctx->arena, r, dt));
            env[in->dst_local] = lm_wrap_sint_from_bv(ctx->arena, bv_res, dt);
            break;
        } else {
            const char *op = "+";
            switch (in->sub_op) {
            case MIR_BIN_ADD: op = "+"; break;
            case MIR_BIN_SUB: op = "-"; break;
            case MIR_BIN_MUL: op = "*"; break;
            case MIR_BIN_DIV: op = "/"; break;
            case MIR_BIN_MOD: op = "%"; break;
            case MIR_BIN_AND: op = (dt && dt->kind == MIR_TY_BOOL) ? "&&" : "&&&"; break;
            case MIR_BIN_OR:  op = (dt && dt->kind == MIR_TY_BOOL) ? "||" : "|||"; break;
            case MIR_BIN_XOR: op = "^^^"; break;
            case MIR_BIN_SHL: op = "<<<"; break;
            case MIR_BIN_SHR: op = ">>>"; break;
            default: op = "+"; break;
            }
            fprintf(ctx->out, "let %s := (%s) %s (%s)\n", nv, l, op, r);
        }
        env[in->dst_local] = nv;
        break;
    }
    case MIR_OP_UNOP: {
        if (in->dst_local >= lc || !in->has_src_path) break;
        const char *l = lm_load_path(ctx, &in->src_path, env, ind);
        const char *nv = lm_fresh(ctx, "_u");
        lm_indent(ctx->out, ind);
        if (in->sub_op == MIR_UN_NOT) fprintf(ctx->out, "let %s := !(%s)\n", nv, l);
        else if (in->sub_op == MIR_UN_BNOT) fprintf(ctx->out, "let %s := ~~~(%s)\n", nv, l);
        else fprintf(ctx->out, "let %s := -(%s)\n", nv, l);
        env[in->dst_local] = nv;
        break;
    }
    case MIR_OP_CMP: {
        if (in->dst_local >= lc || !in->has_src_path || !in->has_src2_path) break;
        const MirType *lt = lm_unwrap_ty(mir_resolve_path_type(ctx->mod, fn, &in->src_path));
        const char *l = lm_load_path(ctx, &in->src_path, env, ind);
        const char *r = lm_load_path(ctx, &in->src2_path, env, ind);
        const char *nv = lm_fresh(ctx, "_c");
        lm_indent(ctx->out, ind);
        int lsgn = 0, lw = lm_bv_width(lt, &lsgn);
        if (lsgn && lw > 0 && in->sub_op >= MIR_CMP_LT && in->sub_op <= MIR_CMP_GE) {
            int swap = (in->sub_op == MIR_CMP_GT || in->sub_op == MIR_CMP_GE);
            const char *cfn = (in->sub_op == MIR_CMP_LT || in->sub_op == MIR_CMP_GT) ? "BitVec.slt" : "BitVec.sle";
            fprintf(ctx->out, "let %s := %s (%s) (%s)\n", nv, cfn,
                    lm_as_bv_expr(ctx->arena, swap ? r : l, lt),
                    lm_as_bv_expr(ctx->arena, swap ? l : r, lt));
        } else if (in->sub_op == MIR_CMP_EQ) {
            fprintf(ctx->out, "let %s := ((%s) == (%s))\n", nv, l, r);
        } else if (in->sub_op == MIR_CMP_NE) {
            fprintf(ctx->out, "let %s := ((%s) != (%s))\n", nv, l, r);
        } else {
            const char *sym = in->sub_op == MIR_CMP_LT ? "<" : in->sub_op == MIR_CMP_LE ? "≤" :
                              in->sub_op == MIR_CMP_GT ? ">" : "≥";
            fprintf(ctx->out, "let %s := decide ((%s) %s (%s))\n", nv, l, sym, r);
        }
        env[in->dst_local] = nv;
        break;
    }
    case MIR_OP_CAST: {
        if (in->dst_local >= lc || !in->has_src_path) break;
        const MirType *st = lm_unwrap_ty(mir_resolve_path_type(ctx->mod, fn, &in->src_path));
        const MirType *dt = lm_unwrap_ty(fn->locals[in->dst_local].type);
        const char *l = lm_load_path(ctx, &in->src_path, env, ind);
        int ss = 0, sw = lm_bv_width(st, &ss), ds = 0, dw = lm_bv_width(dt, &ds);
        const char *nv = lm_fresh(ctx, "_k");
        lm_indent(ctx->out, ind);
        if (sw > 0 && dw > 0) {
            const char *ext = ss ? "signExtend" : "zeroExtend";
            if (in->int_imm == MIR_CAST_CHECKED && !ds) {
                const char *iv = lm_to_int_expr(ctx->arena, l, st);
                fprintf(ctx->out, "let %s ← if 0 ≤ %s ∧ %s < 2 ^ %d then .ok (BitVec.%s %d (%s)) else .error .overflow\n",
                        nv, iv, iv, dw, ext, dw, lm_as_bv_expr(ctx->arena, l, st));
                env[in->dst_local] = lm_wrap_sint_from_bv(ctx->arena, nv, dt);
            } else if (in->int_imm == MIR_CAST_CHECKED && ds) {
                const char *iv = lm_to_int_expr(ctx->arena, l, st);
                const char *bv = lm_fresh(ctx, "_kb");
                fprintf(ctx->out, "let %s ← if wky_bv_smin %d ≤ %s ∧ %s ≤ wky_bv_smax %d then .ok (BitVec.%s %d (%s)) else .error .overflow\n",
                        bv, dw, iv, iv, dw, ext, dw, lm_as_bv_expr(ctx->arena, l, st));
                env[in->dst_local] = lm_wrap_sint_from_bv(ctx->arena, bv, dt);
            } else {
                const char *bv = lm_fresh(ctx, "_kb");
                fprintf(ctx->out, "let %s := BitVec.%s %d (%s)\n", bv, ext, dw, lm_as_bv_expr(ctx->arena, l, st));
                env[in->dst_local] = lm_wrap_sint_from_bv(ctx->arena, bv, dt);
            }
        } else if (sw > 0 && dt && dt->kind == MIR_TY_MATH_INT) {
            fprintf(ctx->out, "let %s : Int := %s\n", nv, lm_to_int_expr(ctx->arena, l, st));
            env[in->dst_local] = nv;
        } else if (st && st->kind == MIR_TY_MATH_INT && dw > 0) {
            fprintf(ctx->out, "let %s := BitVec.ofInt %d (%s)\n", nv, dw, l);
            env[in->dst_local] = lm_wrap_sint_from_bv(ctx->arena, nv, dt);
        } else {
            env[in->dst_local] = l;
        }
        break;
    }
    case MIR_OP_ENUM_CONSTRUCT: {
        if (in->dst_local >= lc) break;
        const MirType *dt = lm_unwrap_ty(fn->locals[in->dst_local].type);
        const char *nv = lm_fresh(ctx, "_ec");
        if (dt && dt->kind == MIR_TY_OPTION) {
            if (in->variant_index == 0) env[in->dst_local] = "none";
            else if (in->arg_count == 1) {
                const char *a = lm_load_path(ctx, &in->args[0].path, env, ind);
                lm_indent(ctx->out, ind);
                fprintf(ctx->out, "let %s := some (%s)\n", nv, a);
                env[in->dst_local] = nv;
            }
        } else if (dt && dt->kind == MIR_TY_RESULT && in->arg_count == 1) {
            const char *a = lm_load_path(ctx, &in->args[0].path, env, ind);
            lm_indent(ctx->out, ind);
            fprintf(ctx->out, "let %s := Except.%s (%s)\n", nv,
                    in->variant_index == 1 ? "ok" : "error", a);
            env[in->dst_local] = nv;
        } else if (dt && dt->kind == MIR_TY_ENUM) {
            const MirEnum *en = mir_find_enum(ctx->mod, dt->name);
            if (!en || in->variant_index >= en->variant_count) {
                snprintf(ctx->err, ctx->err_cap, "lean-model: bad enum variant in '%s'", fn->name);
                ctx->failed = 1;
                return;
            }
            const MirEnumVariant *ev = &en->variants[in->variant_index];
            lm_indent(ctx->out, ind);
            fprintf(ctx->out, "let %s := %s.%s", nv, lm_safe_name(ctx->arena, en->name),
                    lm_safe_name(ctx->arena, ev->name));
            for (uint32_t i = 0; i < in->arg_count; ++i) {
                const char *a = lm_load_path(ctx, &in->args[i].path, env, ind);
                fprintf(ctx->out, " (%s)", a);
            }
            fputc('\n', ctx->out);
            env[in->dst_local] = nv;
        }
        break;
    }
    case MIR_OP_ENUM_TAG: {
        if (in->dst_local >= lc || !in->has_src_path) break;
        const MirType *st = lm_unwrap_ty(mir_resolve_path_type(ctx->mod, fn, &in->src_path));
        const char *sv = lm_load_path(ctx, &in->src_path, env, ind);
        const char *nv = lm_fresh(ctx, "_tg");
        lm_indent(ctx->out, ind);
        if (st && st->kind == MIR_TY_OPTION) {
            fprintf(ctx->out, "let %s : Int64 := match %s with | none => 0 | some _ => 1\n", nv, sv);
        } else if (st && st->kind == MIR_TY_RESULT) {
            fprintf(ctx->out, "let %s : Int64 := match %s with | .error _ => 0 | .ok _ => 1\n", nv, sv);
        } else if (st && st->kind == MIR_TY_ENUM) {
            const MirEnum *en = mir_find_enum(ctx->mod, st->name);
            fprintf(ctx->out, "let %s : Int64 := match %s with", nv, sv);
            for (uint32_t vi = 0; en && vi < en->variant_count; ++vi) {
                fprintf(ctx->out, " | .%s", lm_safe_name(ctx->arena, en->variants[vi].name));
                for (uint32_t p = 0; p < en->variants[vi].payload_count; ++p) fputs(" _", ctx->out);
                fprintf(ctx->out, " => %lld", (long long)en->variants[vi].tag);
            }
            fputc('\n', ctx->out);
        }
        env[in->dst_local] = nv;
        break;
    }
    case MIR_OP_ENUM_PAYLOAD: {
        if (in->dst_local >= lc || !in->has_src_path) break;
        const MirType *st = lm_unwrap_ty(mir_resolve_path_type(ctx->mod, fn, &in->src_path));
        const char *sv = lm_load_path(ctx, &in->src_path, env, ind);
        const char *nv = lm_fresh(ctx, "_pl");
        lm_indent(ctx->out, ind);
        if (st && st->kind == MIR_TY_OPTION) {
            fprintf(ctx->out, "let %s ← match %s with | some x => .ok x | none => .error .panic\n", nv, sv);
        } else if (st && st->kind == MIR_TY_RESULT) {
            fprintf(ctx->out, "let %s ← match %s with | %s x => .ok x | _ => .error .panic\n",
                    nv, sv, in->variant_index == 1 ? ".ok" : ".error");
        } else if (st && st->kind == MIR_TY_ENUM) {
            const MirEnum *en = mir_find_enum(ctx->mod, st->name);
            const MirEnumVariant *ev = (en && in->variant_index < en->variant_count) ? &en->variants[in->variant_index] : NULL;
            if (!ev || in->field_index >= ev->payload_count) {
                snprintf(ctx->err, ctx->err_cap, "lean-model: bad enum payload in '%s'", fn->name);
                ctx->failed = 1;
                return;
            }
            fprintf(ctx->out, "let %s ← match %s with | .%s", nv, sv, lm_safe_name(ctx->arena, ev->name));
            for (uint32_t p = 0; p < ev->payload_count; ++p)
                fprintf(ctx->out, " %s", p == in->field_index ? "x" : "_");
            fputs(" => .ok x | _ => .error .panic\n", ctx->out);
        }
        env[in->dst_local] = nv;
        break;
    }
    case MIR_OP_CALL:
        lm_emit_func_call(ctx, in, env, ind);
        break;
    case MIR_OP_INTRINSIC:
        if (in->callee_name &&
            (!strcmp(in->callee_name, "__wky_str_cmp") || !strcmp(in->callee_name, "__wky_slice_compare")) &&
            in->dst_local < lc && in->arg_count >= 2) {
            const char *lv = lm_load_path(ctx, &in->args[0].path, env, ind);
            const char *rv = lm_load_path(ctx, &in->args[1].path, env, ind);
            const MirType *lt = lm_unwrap_ty(mir_resolve_path_type(ctx->mod, fn, &in->args[0].path));
            const char *nv = lm_fresh(ctx, "_ic");
            lm_indent(ctx->out, ind);
            fprintf(ctx->out, "let %s := wky_lcmp (fun a b => a == b) %s (%s) (%s)\n",
                    nv, lm_elem_lt_lambda(ctx->arena, lt ? lt->inner : NULL), lv, rv);
            env[in->dst_local] = nv;
        } else {
            snprintf(ctx->err, ctx->err_cap, "lean-model: unsupported intrinsic '%s' in '%s' (line %u)",
                     in->callee_name ? in->callee_name : "?", fn->name, in->line);
            ctx->failed = 1;
        }
        break;
    case MIR_OP_SLICE_SPLIT:
        if (in->has_src_path && in->has_src2_path && in->dst_local < lc) {
            unsigned flags = (unsigned)in->int_imm;
            int optional = (flags & MIR_SLICE_OPTION) != 0;
            int tuple_out = optional || (flags & MIR_SLICE_TUPLE) != 0;
            const MirType *st = lm_unwrap_ty(mir_resolve_path_type(ctx->mod, fn, &in->src_path));
            const char *sv = lm_load_path(ctx, &in->src_path, env, ind);
            const char *sl = (st && st->kind == MIR_TY_ARRAY)
                ? arena_alloc(ctx->arena, strlen(sv) + 12) : sv;
            if (st && st->kind == MIR_TY_ARRAY) sprintf((char *)sl, "(%s).toList", sv);
            const char *pt = lm_to_int_expr(ctx->arena, lm_load_path(ctx, &in->src2_path, env, ind),
                                            mir_resolve_path_type(ctx->mod, fn, &in->src2_path));
            if (flags & MIR_SLICE_START_FROM_END) {
                char *fe = arena_alloc(ctx->arena, strlen(sl) + strlen(pt) + 48);
                sprintf(fe, "(Int.ofNat (%s).length - %s)", sl, pt);
                pt = fe;
            }
            const char *spv = lm_fresh(ctx, "_sp");
            lm_indent(ctx->out, ind);
            if (tuple_out) {
                const MirType *dty = lm_unwrap_ty(fn->locals[in->dst_local].type);
                const MirType *pty = (optional && dty && dty->kind == MIR_TY_OPTION) ? lm_unwrap_ty(dty->inner) : dty;
                const MirStruct *pst = (pty && pty->kind == MIR_TY_STRUCT && pty->name)
                    ? mir_find_struct(ctx->mod, pty->name) : NULL;
                const char *f0 = (pst && pst->field_count >= 2) ? lm_safe_name(ctx->arena, pst->fields[0].name) : "_0";
                const char *f1 = (pst && pst->field_count >= 2) ? lm_safe_name(ctx->arena, pst->fields[1].name) : "_1";
                if (optional) {
                    fprintf(ctx->out, "let %s := match wky_lsplit (%s) (%s) with | .ok (l, r) => some { %s := l, %s := r } | .error _ => none\n",
                            spv, sl, pt, f0, f1);
                    env[in->dst_local] = spv;
                } else {
                    fprintf(ctx->out, "let %s ← wky_lsplit (%s) (%s)\n", spv, sl, pt);
                    const char *pv = lm_fresh(ctx, "_pr");
                    lm_indent(ctx->out, ind);
                    fprintf(ctx->out, "let %s : %s := { %s := %s.1, %s := %s.2 }\n",
                            pv, lm_type_str(ctx->arena, ctx->mod, pty), f0, spv, f1, spv);
                    env[in->dst_local] = pv;
                }
            } else {
                fprintf(ctx->out, "let %s ← wky_lsplit (%s) (%s)\n", spv, sl, pt);
                char *l1 = arena_alloc(ctx->arena, strlen(spv) + 4);
                char *l2 = arena_alloc(ctx->arena, strlen(spv) + 4);
                sprintf(l1, "%s.1", spv);
                sprintf(l2, "%s.2", spv);
                env[in->dst_local] = l1;
                if (in->has_dst_path) lm_store_path(ctx, &in->dst_path, l2, env, ind);
            }
        }
        break;
    case MIR_OP_ATOMIC_FENCE:
    case MIR_OP_ATOMIC_WAIT:
    case MIR_OP_ATOMIC_NOTIFY:
    case MIR_OP_LINEARIZE:
        break;
    case MIR_OP_ATOMIC_LOAD:
        if (in->dst_local < lc && in->has_src_path) {
            const char *v = lm_load_path(ctx, &in->src_path, env, ind);
            if (!ctx->failed) env[in->dst_local] = v;
        }
        break;
    case MIR_OP_ATOMIC_STORE:
        if (in->has_dst_path && in->has_src_path) {
            const char *v = lm_load_path(ctx, &in->src_path, env, ind);
            if (!ctx->failed) lm_store_path(ctx, &in->dst_path, v, env, ind);
        }
        break;
    case MIR_OP_ATOMIC_RMW:
        if (in->has_dst_path && in->has_src_path) {
            const char *cur = lm_load_path(ctx, &in->dst_path, env, ind);
            const char *arg = lm_load_path(ctx, &in->src_path, env, ind);
            const MirType *ty = lm_unwrap_ty(mir_resolve_path_type(ctx->mod, fn, &in->dst_path));
            const char *nv = lm_fresh(ctx, "_rmw");
            lm_indent(ctx->out, ind);
            switch (in->rmw_op) {
            case MIR_RMW_XCHG: fprintf(ctx->out, "let %s := %s\n", nv, arg); break;
            case MIR_RMW_ADD:  fprintf(ctx->out, "let %s := (%s) + (%s)\n", nv, cur, arg); break;
            case MIR_RMW_SUB:  fprintf(ctx->out, "let %s := (%s) - (%s)\n", nv, cur, arg); break;
            case MIR_RMW_AND:  fprintf(ctx->out, "let %s := (%s) &&& (%s)\n", nv, cur, arg); break;
            case MIR_RMW_OR:   fprintf(ctx->out, "let %s := (%s) ||| (%s)\n", nv, cur, arg); break;
            case MIR_RMW_XOR:  fprintf(ctx->out, "let %s := (%s) ^^^ (%s)\n", nv, cur, arg); break;
            case MIR_RMW_MIN:
                fprintf(ctx->out, "let %s := if %s (%s) (%s) then (%s) else (%s)\n",
                        nv, lm_is_sint(ty) ? "BitVec.slt" : "BitVec.ult",
                        lm_as_bv_expr(ctx->arena, cur, ty), lm_as_bv_expr(ctx->arena, arg, ty), cur, arg);
                break;
            case MIR_RMW_MAX:
                fprintf(ctx->out, "let %s := if %s (%s) (%s) then (%s) else (%s)\n",
                        nv, lm_is_sint(ty) ? "BitVec.slt" : "BitVec.ult",
                        lm_as_bv_expr(ctx->arena, arg, ty), lm_as_bv_expr(ctx->arena, cur, ty), cur, arg);
                break;
            default: fprintf(ctx->out, "let %s := %s\n", nv, arg); break;
            }
            if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) env[in->dst_local] = cur;
            lm_store_path(ctx, &in->dst_path, nv, env, ind);
        }
        break;
    case MIR_OP_ATOMIC_CAS:
        if (in->has_dst_path && in->has_src_path && in->has_src2_path) {
            const char *cur = lm_load_path(ctx, &in->dst_path, env, ind);
            const char *exp = lm_load_path(ctx, &in->src_path, env, ind);
            const char *des = lm_load_path(ctx, &in->src2_path, env, ind);
            const char *okv = lm_fresh(ctx, "_cas");
            const char *nv = lm_fresh(ctx, "_cn");
            lm_indent(ctx->out, ind);
            fprintf(ctx->out, "let %s := ((%s) == (%s))\n", okv, cur, exp);
            lm_indent(ctx->out, ind);
            fprintf(ctx->out, "let %s := if %s then (%s) else (%s)\n", nv, okv, des, cur);
            lm_store_path(ctx, &in->dst_path, nv, env, ind);
            if (in->cas_has_expected_out) {
                const char *ev = lm_fresh(ctx, "_ce");
                lm_indent(ctx->out, ind);
                fprintf(ctx->out, "let %s := if %s then (%s) else (%s)\n", ev, okv, exp, cur);
                lm_store_path(ctx, &in->src_path, ev, env, ind);
            }
            if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) env[in->dst_local] = okv;
        }
        break;
    case MIR_OP_ASSERT:
        if (in->has_src_path) {
            const char *c = lm_load_path(ctx, &in->src_path, env, ind);
            lm_indent(ctx->out, ind);
            fprintf(ctx->out, "let _ ← if (%s) then .ok () else .error .panic\n", c);
        }
        break;
    default:
        snprintf(ctx->err, ctx->err_cap, "lean-model: unsupported MIR opcode %d in '%s' (line %u)",
                 (int)in->op, fn->name, in->line);
        ctx->failed = 1;
        break;
    }
}

static uint32_t lm_find_merge(const MirFunc *fn, uint32_t t, uint32_t e, uint32_t stop_bb) {
    if (t == e) return t;
    if (t == stop_bb) return t;
    if (e == stop_bb) return e;
    uint32_t nb = fn->block_count;
    unsigned char *rt = calloc(nb, 1), *re = calloc(nb, 1);
    uint32_t *stk = malloc(sizeof(uint32_t) * nb);
    if (!rt || !re || !stk) { free(rt); free(re); free(stk); return stop_bb; }
    uint32_t sp = 0;
    stk[sp++] = t; rt[t] = 1;
    while (sp > 0) {
        uint32_t u = stk[--sp];
        if (u == stop_bb) continue;
        const MirTerm *tm = &fn->blocks[u].term;
        if (tm->kind == MIR_TERM_BR && tm->target < nb && !rt[tm->target]) { rt[tm->target] = 1; stk[sp++] = tm->target; }
        else if (tm->kind == MIR_TERM_COND_BR) {
            if (tm->target < nb && !rt[tm->target]) { rt[tm->target] = 1; stk[sp++] = tm->target; }
            if (tm->else_target < nb && !rt[tm->else_target]) { rt[tm->else_target] = 1; stk[sp++] = tm->else_target; }
        }
    }
    sp = 0;
    stk[sp++] = e; re[e] = 1;
    uint32_t found = stop_bb;
    while (sp > 0) {
        uint32_t u = stk[--sp];
        if (rt[u] && u != t && u != e) { found = u; break; }
        if (u == stop_bb) continue;
        const MirTerm *tm = &fn->blocks[u].term;
        if (tm->kind == MIR_TERM_BR && tm->target < nb && !re[tm->target]) { re[tm->target] = 1; stk[sp++] = tm->target; }
        else if (tm->kind == MIR_TERM_COND_BR) {
            if (tm->target < nb && !re[tm->target]) { re[tm->target] = 1; stk[sp++] = tm->target; }
            if (tm->else_target < nb && !re[tm->else_target]) { re[tm->else_target] = 1; stk[sp++] = tm->else_target; }
        }
    }
    free(rt); free(re); free(stk);
    return found;
}

static void lm_mark_region(const LmCtx *ctx, uint32_t start, uint32_t merge,
                           uint32_t stop_bb, int loop_idx, unsigned char *vis) {
    uint32_t nb = ctx->fn->block_count;
    uint32_t *stk = malloc(sizeof(uint32_t) * nb);
    if (!stk) return;
    uint32_t sp = 0;
    if (start < nb && start != merge && start != stop_bb && !vis[start]) {
        vis[start] = 1; stk[sp++] = start;
    }
    while (sp > 0) {
        uint32_t u = stk[--sp];
        if (loop_idx >= 0 && u == ctx->loops[loop_idx].header_bb) continue;
        if (loop_idx < 0 && lm_find_loop_hdr(ctx->loops, ctx->loop_cnt, u) >= 0) continue;
        const MirTerm *tm = &ctx->fn->blocks[u].term;
        if (tm->kind == MIR_TERM_BR && tm->target < nb &&
            tm->target != merge && tm->target != stop_bb && !vis[tm->target]) {
            vis[tm->target] = 1; stk[sp++] = tm->target;
        } else if (tm->kind == MIR_TERM_COND_BR) {
            if (tm->target < nb && tm->target != merge && tm->target != stop_bb && !vis[tm->target]) {
                vis[tm->target] = 1; stk[sp++] = tm->target;
            }
            if (tm->else_target < nb && tm->else_target != merge && tm->else_target != stop_bb && !vis[tm->else_target]) {
                vis[tm->else_target] = 1; stk[sp++] = tm->else_target;
            }
        }
    }
    free(stk);
}

static void lm_analyze_branch(const LmCtx *ctx, uint32_t start, uint32_t merge,
                              uint32_t stop_bb, int loop_idx, int is_first_step,
                              int *reaches_merge, int *may_exit) {
    uint32_t nb = ctx->fn->block_count;
    unsigned char *vis = calloc(nb, 1);
    uint32_t *stk = malloc(sizeof(uint32_t) * nb);
    if (!vis || !stk) { free(vis); free(stk); *reaches_merge = 1; *may_exit = 1; return; }
    uint32_t sp = 0;
    if (start == merge) { *reaches_merge = 1; free(vis); free(stk); return; }
    if (start == stop_bb || start >= nb) { *may_exit = 1; free(vis); free(stk); return; }
    vis[start] = 1; stk[sp++] = start;
    while (sp > 0) {
        uint32_t u = stk[--sp];
        if (!is_first_step || u != start) {
            if (loop_idx >= 0 && u == ctx->loops[loop_idx].header_bb) { *may_exit = 1; continue; }
            if (loop_idx < 0 && lm_find_loop_hdr(ctx->loops, ctx->loop_cnt, u) >= 0) { *may_exit = 1; continue; }
        }
        const MirTerm *tm = &ctx->fn->blocks[u].term;
        if (tm->kind == MIR_TERM_RET || tm->kind == MIR_TERM_FAULT_RET || tm->kind == MIR_TERM_UNREACHABLE) {
            *may_exit = 1;
        } else if (tm->kind == MIR_TERM_BR) {
            if (tm->target == merge) *reaches_merge = 1;
            else if (tm->target == stop_bb || tm->target >= nb) *may_exit = 1;
            else if (!vis[tm->target]) { vis[tm->target] = 1; stk[sp++] = tm->target; }
        } else if (tm->kind == MIR_TERM_COND_BR) {
            uint32_t succs[2] = { tm->target, tm->else_target };
            for (int k = 0; k < 2; ++k) {
                uint32_t v = succs[k];
                if (v == merge) *reaches_merge = 1;
                else if (v == stop_bb || v >= nb) *may_exit = 1;
                else if (!vis[v]) { vis[v] = 1; stk[sp++] = v; }
            }
        }
    }
    free(vis); free(stk);
}

static uint32_t lm_collect_join_locals(const LmCtx *ctx, uint32_t t, uint32_t e,
                                       uint32_t merge, uint32_t stop_bb, int loop_idx,
                                       uint32_t *out_ids) {
    uint32_t nb = ctx->fn->block_count, lc = ctx->fn->local_count;
    unsigned char *arm = calloc(nb, 1);
    unsigned char *written = calloc(lc ? lc : 1, 1);
    if (!arm || !written) { free(arm); free(written); return 0; }
    lm_mark_region(ctx, t, merge, stop_bb, loop_idx, arm);
    lm_mark_region(ctx, e, merge, stop_bb, loop_idx, arm);
    for (uint32_t b = 0; b < nb; ++b) {
        if (!arm[b]) continue;
        const MirBlock *blk = &ctx->fn->blocks[b];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->is_ghost) continue;
            if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                written[in->dst_local] = 1;
            if (in->has_dst_path && in->dst_path.root_local < lc)
                written[in->dst_path.root_local] = 1;
            if (in->op == MIR_OP_VEC_POP && in->has_src_path && in->src_path.root_local < lc)
                written[in->src_path.root_local] = 1;
            if (in->op == MIR_OP_CALL) {
                const MirFunc *c = in->callee_name ? mir_find_func(ctx->mod, in->callee_name) : NULL;
                for (uint32_t ai = 0; c && ai < c->param_count && ai < in->arg_count; ++ai)
                    if ((c->params[ai].mode == MIR_MODE_MUT || c->params[ai].mode == MIR_MODE_OUT) &&
                        in->args[ai].path.root_local < lc)
                        written[in->args[ai].path.root_local] = 1;
            }
        }
    }
    /* Include all mut params whenever any loan could have written through them. */
    for (uint32_t m = 0; m < ctx->mut_cnt; ++m)
        written[ctx->fn->params[ctx->mut_params[m]].local_id] = 1;
    uint32_t cnt = 0;
    for (uint32_t l = 0; l < lc; ++l) {
        if (written[l] && lm_type_supported(ctx->mod, ctx->fn->locals[l].type, 0))
            out_ids[cnt++] = l;
    }
    free(arm); free(written);
    return cnt;
}

static void lm_emit_cfg(LmCtx *ctx, uint32_t bi, uint32_t stop_bb, int loop_idx,
                        const char **env, int ind, int depth,
                        int in_sum_join, const uint32_t *join_ids, uint32_t join_cnt) {
    if (ctx->failed) return;
    if (depth > 128) {
        snprintf(ctx->err, ctx->err_cap, "lean-model: CFG depth exceeded in '%s'", ctx->fn->name);
        ctx->failed = 1;
        return;
    }
    if (bi == stop_bb) {
        if (join_ids) {
            const char **vals = join_cnt ? arena_alloc(ctx->arena, sizeof(*vals) * join_cnt) : NULL;
            for (uint32_t k = 0; k < join_cnt; ++k) vals[k] = env[join_ids[k]];
            lm_indent(ctx->out, ind);
            fputs(in_sum_join ? ".ok (Sum.inr " : ".ok ", ctx->out);
            lm_emit_tuple_val(ctx->out, vals, join_cnt);
            if (in_sum_join) fputc(')', ctx->out);
            fputc('\n', ctx->out);
        }
        return;
    }
    if (bi >= ctx->fn->block_count) return;
    if (loop_idx >= 0) {
        LmLoop *lp = &ctx->loops[loop_idx];
        if (bi == lp->header_bb && depth > 0) {
            lm_indent(ctx->out, ind);
            if (in_sum_join) {
                const char *lr = lm_fresh(ctx, "_lr");
                fprintf(ctx->out, "let %s ← %s_loop_%u fuel", lr,
                        lm_safe_name(ctx->arena, ctx->fn->name), lp->header_bb);
                for (uint32_t k = 0; k < lp->live_cnt; ++k)
                    fprintf(ctx->out, " (%s)", env[lp->live_locals[k]]);
                fputc('\n', ctx->out);
                lm_indent(ctx->out, ind);
                fprintf(ctx->out, ".ok (Sum.inl %s)\n", lr);
            } else {
                fprintf(ctx->out, "%s_loop_%u fuel", lm_safe_name(ctx->arena, ctx->fn->name), lp->header_bb);
                for (uint32_t k = 0; k < lp->live_cnt; ++k)
                    fprintf(ctx->out, " (%s)", env[lp->live_locals[k]]);
                fputc('\n', ctx->out);
            }
            return;
        }
    } else {
        int hi = lm_find_loop_hdr(ctx->loops, ctx->loop_cnt, bi);
        if (hi >= 0) {
            LmLoop *lp = &ctx->loops[hi];
            lm_indent(ctx->out, ind);
            if (in_sum_join) {
                const char *lr = lm_fresh(ctx, "_lr");
                fprintf(ctx->out, "let %s ← %s_loop_%u fuel", lr,
                        lm_safe_name(ctx->arena, ctx->fn->name), lp->header_bb);
                for (uint32_t k = 0; k < lp->live_cnt; ++k)
                    fprintf(ctx->out, " (%s)", env[lp->live_locals[k]]);
                fputc('\n', ctx->out);
                lm_indent(ctx->out, ind);
                fprintf(ctx->out, ".ok (Sum.inl %s)\n", lr);
            } else {
                fprintf(ctx->out, "%s_loop_%u fuel", lm_safe_name(ctx->arena, ctx->fn->name), lp->header_bb);
                for (uint32_t k = 0; k < lp->live_cnt; ++k)
                    fprintf(ctx->out, " (%s)", env[lp->live_locals[k]]);
                fputc('\n', ctx->out);
            }
            return;
        }
    }
    const MirBlock *blk = &ctx->fn->blocks[bi];
    for (uint32_t ii = 0; ii < blk->inst_count && !ctx->failed; ++ii)
        lm_emit_inst(ctx, &blk->insts[ii], env, ind);
    if (ctx->failed) return;

    const MirTerm *tm = &blk->term;
    if (tm->kind == MIR_TERM_RET || tm->kind == MIR_TERM_FAULT_RET) {
        const char *rv = tm->has_ret_path ? lm_load_path(ctx, &tm->ret_path, env, ind) : NULL;
        lm_indent(ctx->out, ind);
        lm_emit_ret_tuple_wrapped(ctx, rv, env, in_sum_join);
        fputc('\n', ctx->out);
    } else if (tm->kind == MIR_TERM_UNREACHABLE) {
        lm_indent(ctx->out, ind);
        fputs(".error .panic\n", ctx->out);
    } else if (tm->kind == MIR_TERM_BR) {
        lm_emit_cfg(ctx, tm->target, stop_bb, loop_idx, env, ind, depth + 1,
                    in_sum_join, join_ids, join_cnt);
    } else if (tm->kind == MIR_TERM_COND_BR) {
        const char *cond = env[tm->cond_local];
        uint32_t merge = lm_find_merge(ctx->fn, tm->target, tm->else_target, stop_bb);
        uint32_t lc = ctx->fn->local_count;
        const char **te = arena_alloc(ctx->arena, sizeof(*te) * (lc ? lc : 1));
        const char **ee = arena_alloc(ctx->arena, sizeof(*ee) * (lc ? lc : 1));
        if (lc) { memcpy(te, env, sizeof(*te) * lc); memcpy(ee, env, sizeof(*ee) * lc); }
        LmLoan *tl = lc ? arena_alloc(ctx->arena, sizeof(LmLoan) * lc) : NULL;
        LmLoan *el = lc ? arena_alloc(ctx->arena, sizeof(LmLoan) * lc) : NULL;
        const char **tc = lc ? arena_alloc(ctx->arena, sizeof(*tc) * lc) : NULL;
        const char **ec = lc ? arena_alloc(ctx->arena, sizeof(*ec) * lc) : NULL;
        if (lc) {
            memcpy(tl, ctx->loans, sizeof(LmLoan) * lc); memcpy(el, ctx->loans, sizeof(LmLoan) * lc);
            if (ctx->vec_cap) { memcpy(tc, ctx->vec_cap, sizeof(*tc) * lc); memcpy(ec, ctx->vec_cap, sizeof(*ec) * lc); }
            else { memset(tc, 0, sizeof(*tc) * lc); memset(ec, 0, sizeof(*ec) * lc); }
        }

        if (merge == stop_bb || merge == MIR_NO_LOCAL) {
            lm_indent(ctx->out, ind);
            fprintf(ctx->out, "if (%s) then do\n", cond);
            if (lc) { memcpy(ctx->loans, tl, sizeof(LmLoan) * lc); if (ctx->vec_cap) memcpy(ctx->vec_cap, tc, sizeof(*tc) * lc); }
            lm_emit_cfg(ctx, tm->target, stop_bb, loop_idx, te, ind + 1, depth + 1,
                        in_sum_join, join_ids, join_cnt);
            lm_indent(ctx->out, ind);
            fputs("else do\n", ctx->out);
            if (lc) { memcpy(ctx->loans, el, sizeof(LmLoan) * lc); if (ctx->vec_cap) memcpy(ctx->vec_cap, ec, sizeof(*ec) * lc); }
            lm_emit_cfg(ctx, tm->else_target, stop_bb, loop_idx, ee, ind + 1, depth + 1,
                        in_sum_join, join_ids, join_cnt);
            return;
        }

        int t_reach = 0, t_exit = 0, e_reach = 0, e_exit = 0;
        lm_analyze_branch(ctx, tm->target, merge, stop_bb, loop_idx, 1, &t_reach, &t_exit);
        lm_analyze_branch(ctx, tm->else_target, merge, stop_bb, loop_idx, 1, &e_reach, &e_exit);

        uint32_t *jids = lc ? arena_alloc(ctx->arena, sizeof(uint32_t) * lc) : NULL;
        uint32_t jcnt = lc ? lm_collect_join_locals(ctx, tm->target, tm->else_target, merge,
                                                    stop_bb, loop_idx, jids) : 0;
        const char **jparts = jcnt ? arena_alloc(ctx->arena, sizeof(*jparts) * jcnt) : NULL;
        for (uint32_t k = 0; k < jcnt; ++k)
            jparts[k] = lm_type_str(ctx->arena, ctx->mod, ctx->fn->locals[jids[k]].type);
        const char *jty = lm_tuple_type(ctx->arena, jparts, jcnt);
        int need_sum = (t_exit || e_exit);
        const char *jv = lm_fresh(ctx, "_j");
        lm_indent(ctx->out, ind);
        if (need_sum) {
            fprintf(ctx->out, "let %s : Sum %s %s ← if (%s) then do\n",
                    jv, lm_wrap_ty(ctx->arena, ctx->full_ret_ty), lm_wrap_ty(ctx->arena, jty), cond);
        } else {
            fprintf(ctx->out, "let %s : %s ← if (%s) then do\n", jv, jty, cond);
        }
        if (lc) { memcpy(ctx->loans, tl, sizeof(LmLoan) * lc); if (ctx->vec_cap) memcpy(ctx->vec_cap, tc, sizeof(*tc) * lc); }
        lm_emit_cfg(ctx, tm->target, merge, loop_idx, te, ind + 1, depth + 1,
                    need_sum, jids, jcnt);
        lm_indent(ctx->out, ind);
        fputs("else do\n", ctx->out);
        if (lc) { memcpy(ctx->loans, el, sizeof(LmLoan) * lc); if (ctx->vec_cap) memcpy(ctx->vec_cap, ec, sizeof(*ec) * lc); }
        lm_emit_cfg(ctx, tm->else_target, merge, loop_idx, ee, ind + 1, depth + 1,
                    need_sum, jids, jcnt);
        if (ctx->vec_cap && lc) {
            for (uint32_t l = 0; l < lc; ++l)
                if (tc[l] != ec[l]) ctx->vec_cap[l] = NULL;
        }
        if (ctx->failed) return;

        if (!t_reach && !e_reach) {
            /* Unreachable merge (both arms exited); unreachable fallback. */
            if (need_sum) {
                lm_indent(ctx->out, ind);
                fprintf(ctx->out, "match %s with | .inl _r => .ok _r | .inr _ => .error .panic\n", jv);
            }
            return;
        }
        if (need_sum) {
            const char *jpay = lm_fresh(ctx, "_jp");
            lm_indent(ctx->out, ind);
            fprintf(ctx->out, "match %s with\n", jv);
            lm_indent(ctx->out, ind);
            fprintf(ctx->out, "| .inl _r => %s\n", in_sum_join ? ".ok (Sum.inl _r)" : ".ok _r");
            lm_indent(ctx->out, ind);
            fprintf(ctx->out, "| .inr %s => do\n", jpay);
            for (uint32_t k = 0; k < jcnt; ++k)
                env[jids[k]] = lm_tuple_proj_str(ctx->arena, jpay, k, jcnt);
            lm_emit_cfg(ctx, merge, stop_bb, loop_idx, env, ind + 1, depth + 1,
                        in_sum_join, join_ids, join_cnt);
        } else {
            for (uint32_t k = 0; k < jcnt; ++k)
                env[jids[k]] = lm_tuple_proj_str(ctx->arena, jv, k, jcnt);
            lm_emit_cfg(ctx, merge, stop_bb, loop_idx, env, ind, depth + 1,
                        in_sum_join, join_ids, join_cnt);
        }
    }
}

static void lm_emit_func_contracts(Arena *arena, FILE *out, const MirModule *mod,
                                   const MirFunc *fn, int needs_fuel,
                                   const uint32_t *mut_params, uint32_t mut_cnt,
                                   int inc_base, const char *full_ret_ty) {
    if (!fn->requires_expr && !fn->ensures_expr && !fn->ensures_ok_expr && !fn->ensures_err_expr)
        return;
    int is_result = (fn->ret_type && fn->ret_type->kind == MIR_TY_RESULT);
    const MirType *ok_ty = is_result ? fn->ret_type->inner : fn->ret_type;
    const MirType *err_ty = is_result ? fn->ret_type->error : NULL;
    uint32_t pc = fn->param_count;
    DxVar *pvars = pc ? arena_alloc(arena, sizeof(*pvars) * pc) : NULL;
    uint32_t qcap = pc + mut_cnt + 2u;
    DxVar *ok_qv = arena_alloc(arena, sizeof(*ok_qv) * qcap);
    DxVar *err_qv = arena_alloc(arena, sizeof(*err_qv) * qcap);
    for (uint32_t i = 0; i < pc; ++i) {
        DxSort ds = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
        if (!dx_sort_from_mir_type(fn->params[i].type, 0, &ds)) return;
        int is_m = (fn->params[i].mode == MIR_MODE_MUT || fn->params[i].mode == MIR_MODE_OUT);
        pvars[i] = (DxVar){ .name = fn->params[i].name, .sort = ds,
                            .mir_type = fn->params[i].type, .is_mut_param = is_m };
        ok_qv[i] = pvars[i];
        err_qv[i] = pvars[i];
    }
    uint32_t oqc = pc, eqc = pc;
    for (uint32_t m = 0; m < mut_cnt; ++m) {
        const MirParam *mp = &fn->params[mut_params[m]];
        DxSort ds = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
        if (!dx_sort_from_mir_type(mp->type, 0, &ds)) return;
        char *pnm = arena_alloc(arena, strlen(mp->name) + 6u);
        sprintf(pnm, "post_%s", mp->name);
        DxVar pv = { .name = pnm, .sort = ds, .mir_type = mp->type };
        ok_qv[oqc++] = pv;
        err_qv[eqc++] = pv;
    }
    DxSort oks = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
    if (ok_ty && ok_ty->kind != MIR_TY_VOID && !dx_sort_from_mir_type(ok_ty, 0, &oks)) return;
    ok_qv[oqc++] = (DxVar){ .name = "ret", .sort = oks, .mir_type = ok_ty };
    DxSort errs = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
    if (err_ty && !dx_sort_from_mir_type(err_ty, 0, &errs)) return;
    err_qv[eqc++] = (DxVar){ .name = "ret", .sort = errs, .mir_type = err_ty };

    DxNode *req_n = NULL, *ens_n = NULL, *ok_n = NULL, *err_n = NULL;
    int esc = 0, v2 = fn->assurance.is_contract_v2;
    char perr[256] = "";
    const char *req_s = fn->requires_expr ? fn->requires_expr : "true";
    const char *ens_s = fn->ensures_expr ? fn->ensures_expr : "true";
    if (!dx_parse_and_check_v2(arena, mod, req_s, pvars, pc, 0, 0, 1, 0, &req_n, NULL, &esc, perr, sizeof(perr))) return;
    if (!dx_parse_and_check_v2(arena, mod, ens_s, ok_qv, oqc, 0, 0, 1, v2, &ens_n, NULL, &esc, perr, sizeof(perr))) return;
    if (fn->ensures_ok_expr &&
        !dx_parse_and_check_v2(arena, mod, fn->ensures_ok_expr, ok_qv, oqc, 0, 0, 1, v2, &ok_n, NULL, &esc, perr, sizeof(perr))) return;
    if (fn->ensures_err_expr &&
        !dx_parse_and_check_v2(arena, mod, fn->ensures_err_expr, err_qv, eqc, 0, 0, 1, v2, &err_n, NULL, &esc, perr, sizeof(perr))) return;
    const char *ub = NULL;
    if (!wky_lean_dx_all_bound(req_n, pvars, pc, &ub) ||
        !wky_lean_dx_all_bound(ens_n, ok_qv, oqc, &ub) ||
        (ok_n && !wky_lean_dx_all_bound(ok_n, ok_qv, oqc, &ub)) ||
        (err_n && !wky_lean_dx_all_bound(err_n, err_qv, eqc, &ub)))
        return;

    const char *sn = lm_safe_name(arena, fn->name);
    fprintf(out, "def %s_pre", sn);
    for (uint32_t i = 0; i < pc; ++i)
        fprintf(out, " (%s%s : %s)",
                wky_lean_dx_uses_var(req_n, fn->params[i].name) ? "" : "_",
                lm_safe_name(arena, fn->params[i].name),
                lm_type_str(arena, mod, fn->params[i].type));
    fputs(" : Prop :=\n  ", out);
    wky_lean_emit_dx_prop(out, req_n);
    fputs("\n\n", out);

    uint32_t rp_cnt = (inc_base ? 1u : 0u) + mut_cnt;
    fprintf(out, "def %s_post", sn);
    for (uint32_t i = 0; i < pc; ++i) {
        int used = is_result ||
                   wky_lean_dx_uses_var(ens_n, fn->params[i].name) ||
                   (ok_n && wky_lean_dx_uses_var(ok_n, fn->params[i].name)) ||
                   (err_n && wky_lean_dx_uses_var(err_n, fn->params[i].name));
        fprintf(out, " (%s%s : %s)", used ? "" : "_",
                lm_safe_name(arena, fn->params[i].name),
                lm_type_str(arena, mod, fn->params[i].type));
    }
    fprintf(out, " (res : %s) : Prop :=\n", lm_wrap_ty(arena, full_ret_ty));
    if (is_result) {
        const char *r0 = lm_tuple_proj_str(arena, "res", 0, rp_cnt);
        for (uint32_t m = 0; m < mut_cnt; ++m)
            fprintf(out, "  let %s := %s\n", ok_qv[pc + m].name,
                    lm_tuple_proj_str(arena, "res", 1u + m, rp_cnt));
        fprintf(out, "  match %s with\n  | .ok ret => ", r0);
        if (fn->ensures_expr && ok_n) {
            fputc('(', out); wky_lean_emit_dx_prop(out, ens_n); fputs(" ∧ ", out);
            wky_lean_emit_dx_prop(out, ok_n); fputc(')', out);
        } else if (ok_n) wky_lean_emit_dx_prop(out, ok_n);
        else wky_lean_emit_dx_prop(out, ens_n);
        fputs("\n  | .error ret => ", out);
        if (err_n) wky_lean_emit_dx_prop(out, err_n);
        else fputs("True", out);
        fputs("\n\n", out);
    } else {
        if (inc_base)
            fprintf(out, "  let ret := %s\n", lm_tuple_proj_str(arena, "res", 0, rp_cnt));
        for (uint32_t m = 0; m < mut_cnt; ++m)
            fprintf(out, "  let %s := %s\n", ok_qv[pc + m].name,
                    lm_tuple_proj_str(arena, "res", (inc_base ? 1u : 0u) + m, rp_cnt));
        fputs("  ", out);
        if (fn->ensures_expr && ok_n) {
            fputc('(', out); wky_lean_emit_dx_prop(out, ens_n); fputs(" ∧ ", out);
            wky_lean_emit_dx_prop(out, ok_n); fputc(')', out);
        } else if (ok_n) wky_lean_emit_dx_prop(out, ok_n);
        else wky_lean_emit_dx_prop(out, ens_n);
        fputs("\n\n", out);
    }

    fprintf(out, "def %s_model_spec : Prop :=\n  ", sn);
    if (needs_fuel) fputs("∀ (fuel : Nat), ", out);
    if (pc > 0) {
        fputs("∀", out);
        for (uint32_t i = 0; i < pc; ++i)
            fprintf(out, " (%s : %s)", lm_safe_name(arena, fn->params[i].name),
                    lm_type_str(arena, mod, fn->params[i].type));
        fputs(", ", out);
    }
    fprintf(out, "%s_pre", sn);
    for (uint32_t i = 0; i < pc; ++i) fprintf(out, " %s", lm_safe_name(arena, fn->params[i].name));
    fprintf(out, " → match %s", sn);
    if (needs_fuel) fputs(" fuel", out);
    for (uint32_t i = 0; i < pc; ++i) fprintf(out, " %s", lm_safe_name(arena, fn->params[i].name));
    fprintf(out, " with | .ok r => %s_post", sn);
    for (uint32_t i = 0; i < pc; ++i) fprintf(out, " %s", lm_safe_name(arena, fn->params[i].name));
    fputs(" r | .error .diverge => True | .error _ => False\n\n", out);
}

static int lm_emit_func(Arena *arena, FILE *out, const MirModule *mod, const MirFunc *fn,
                        int in_mutual, int emit_contracts,
                        char *err_buf, size_t err_cap) {
    if (fn->is_extern || fn->block_count == 0) return 1;
    if (fn->assurance.is_spec_fn || fn->assurance.is_math_fn || fn->assurance.is_proof_fn) return 1;
    if (fn->assurance.has_unsafe || fn->assurance.has_inline_asm) return 1;
    if (!lm_type_supported(mod, fn->ret_type, 0)) {
        snprintf(err_buf, err_cap, "lean-model: unsupported return type in '%s'", fn->name);
        return 0;
    }
    for (uint32_t i = 0; i < fn->param_count; ++i) {
        if (!lm_type_supported(mod, fn->params[i].type, 0)) {
            snprintf(err_buf, err_cap, "lean-model: unsupported param '%s' type in '%s'",
                     fn->params[i].name ? fn->params[i].name : "?", fn->name);
            return 0;
        }
    }
    uint32_t lc = fn->local_count, nb = fn->block_count;
    uint32_t *mut_params = fn->param_count ? arena_alloc(arena, sizeof(*mut_params) * fn->param_count) : NULL;
    uint32_t mut_cnt = 0;
    for (uint32_t i = 0; i < fn->param_count; ++i)
        if (fn->params[i].mode == MIR_MODE_MUT || fn->params[i].mode == MIR_MODE_OUT)
            mut_params[mut_cnt++] = i;
    int inc_base = ((fn->ret_type && fn->ret_type->kind != MIR_TY_VOID) || mut_cnt == 0);
    uint32_t rp_cnt = (inc_base ? 1u : 0u) + mut_cnt;
    const char **rparts = arena_alloc(arena, sizeof(*rparts) * (rp_cnt ? rp_cnt : 1u));
    uint32_t rpi = 0;
    if (inc_base) rparts[rpi++] = lm_type_str(arena, mod, fn->ret_type);
    for (uint32_t m = 0; m < mut_cnt; ++m)
        rparts[rpi++] = lm_type_str(arena, mod, fn->params[mut_params[m]].type);
    const char *full_ret_ty = lm_tuple_type(arena, rparts, rp_cnt);

    unsigned char *col = calloc(nb, 1), *is_hdr = calloc(nb, 1);
    lm_dfs_be(fn, 0, col, is_hdr);
    uint32_t lcnt = 0;
    for (uint32_t b = 0; b < nb; ++b) if (is_hdr[b]) lcnt++;
    LmLoop *loops = lcnt ? arena_alloc(arena, sizeof(*loops) * lcnt) : NULL;
    uint32_t li = 0;
    for (uint32_t b = 0; b < nb; ++b) {
        if (!is_hdr[b]) continue;
        unsigned char *in_lp = arena_alloc(arena, nb);
        memset(in_lp, 0, nb);
        for (uint32_t p = 0; p < nb; ++p) {
            const MirTerm *tm = &fn->blocks[p].term;
            if ((tm->kind == MIR_TERM_BR && tm->target == b) ||
                (tm->kind == MIR_TERM_COND_BR && (tm->target == b || tm->else_target == b)))
                lm_collect_loop(fn, b, p, in_lp);
        }
        uint32_t *lv = lc ? arena_alloc(arena, sizeof(*lv) * lc) : NULL;
        uint32_t lvc = 0;
        for (uint32_t l = 0; l < lc; ++l) {
            if (fn->locals[l].is_ghost || fn->locals[l].is_temp) continue;
            if (lm_type_supported(mod, fn->locals[l].type, 0)) lv[lvc++] = l;
        }
        loops[li++] = (LmLoop){
            .header_bb = b, .in_loop = in_lp, .live_locals = lv,
            .live_cnt = lvc, .exit_bb = MIR_NO_LOCAL
        };
    }
    free(col); free(is_hdr);

    int needs_fuel = in_mutual || lm_func_needs_fuel(mod, fn);
    LmCtx ctx = {
        .arena = arena, .mod = mod, .fn = fn, .out = out,
        .loops = loops, .loop_cnt = lcnt,
        .mut_params = mut_params, .mut_cnt = mut_cnt,
        .include_base_ret = inc_base, .full_ret_ty = full_ret_ty,
        .needs_fuel = needs_fuel,
        .loans = lc ? arena_alloc(arena, sizeof(LmLoan) * lc) : NULL,
        .vec_cap = lc ? arena_alloc(arena, sizeof(const char *) * lc) : NULL,
        .err = err_buf, .err_cap = err_cap
    };
    if (lc) {
        memset(ctx.loans, 0, sizeof(LmLoan) * lc);
        memset(ctx.vec_cap, 0, sizeof(const char *) * lc);
    }

    for (uint32_t k = 0; k < lcnt && !ctx.failed; ++k) {
        LmLoop *lp = &loops[k];
        const char **lenv = arena_alloc(arena, sizeof(*lenv) * (lc ? lc : 1));
        for (uint32_t l = 0; l < lc; ++l) lenv[l] = "default";
        if (lc) memset(ctx.vec_cap, 0, sizeof(const char *) * lc);
        fprintf(out, "def %s_loop_%u (fuel : Nat)", lm_safe_name(arena, fn->name), lp->header_bb);
        for (uint32_t j = 0; j < lp->live_cnt; ++j) {
            uint32_t id = lp->live_locals[j];
            const char *vn = lm_ident(arena, id);
            lenv[id] = vn;
            fprintf(out, " (%s : %s)", vn, lm_type_str(arena, mod, fn->locals[id].type));
        }
        fprintf(out, " : WResult %s :=\n", lm_wrap_ty(arena, full_ret_ty));
        fputs("  match fuel with\n  | 0 => .error .diverge\n  | fuel + 1 => do\n", out);
        lm_emit_cfg(&ctx, lp->header_bb, MIR_NO_LOCAL, (int)k, lenv, 2, 0, 0, NULL, 0);
        fputc('\n', out);
    }
    if (ctx.failed) return 0;

    const char **env = arena_alloc(arena, sizeof(*env) * (lc ? lc : 1));
    for (uint32_t l = 0; l < lc; ++l) env[l] = "default";
    fprintf(out, "def %s", lm_safe_name(arena, fn->name));
    if (needs_fuel) fputs(" (fuel : Nat)", out);
    for (uint32_t i = 0; i < fn->param_count; ++i) {
        const char *pn = lm_safe_name(arena, fn->params[i].name);
        env[fn->params[i].local_id] = pn;
        fprintf(out, " (%s : %s)", pn, lm_type_str(arena, mod, fn->params[i].type));
    }
    fprintf(out, " : WResult %s :=\n", lm_wrap_ty(arena, full_ret_ty));
    if (lc) {
        memset(ctx.loans, 0, sizeof(LmLoan) * lc);
        memset(ctx.vec_cap, 0, sizeof(const char *) * lc);
    }
    if (needs_fuel && (in_mutual || lm_func_is_recursive(fn))) {
        fputs("  match fuel with\n  | 0 => .error .diverge\n  | fuel + 1 => do\n", out);
        lm_emit_cfg(&ctx, 0, MIR_NO_LOCAL, -1, env, 2, 0, 0, NULL, 0);
    } else {
        fputs("  do\n", out);
        lm_emit_cfg(&ctx, 0, MIR_NO_LOCAL, -1, env, 2, 0, 0, NULL, 0);
    }
    fputc('\n', out);
    if (!ctx.failed && emit_contracts)
        lm_emit_func_contracts(arena, out, mod, fn, needs_fuel, mut_params, mut_cnt, inc_base, full_ret_ty);
    return !ctx.failed;
}

static void lm_emit_func_contracts_only(Arena *arena, FILE *out, const MirModule *mod,
                                        const MirFunc *fn, int in_mutual) {
    uint32_t *mut_params = fn->param_count ? arena_alloc(arena, sizeof(*mut_params) * fn->param_count) : NULL;
    uint32_t mut_cnt = 0;
    for (uint32_t i = 0; i < fn->param_count; ++i)
        if (fn->params[i].mode == MIR_MODE_MUT || fn->params[i].mode == MIR_MODE_OUT)
            mut_params[mut_cnt++] = i;
    int inc_base = ((fn->ret_type && fn->ret_type->kind != MIR_TY_VOID) || mut_cnt == 0);
    uint32_t rp_cnt = (inc_base ? 1u : 0u) + mut_cnt;
    const char **rparts = arena_alloc(arena, sizeof(*rparts) * (rp_cnt ? rp_cnt : 1u));
    uint32_t rpi = 0;
    if (inc_base) rparts[rpi++] = lm_type_str(arena, mod, fn->ret_type);
    for (uint32_t m = 0; m < mut_cnt; ++m)
        rparts[rpi++] = lm_type_str(arena, mod, fn->params[mut_params[m]].type);
    const char *full_ret_ty = lm_tuple_type(arena, rparts, rp_cnt);
    int needs_fuel = in_mutual || lm_func_needs_fuel(mod, fn);
    lm_emit_func_contracts(arena, out, mod, fn, needs_fuel, mut_params, mut_cnt, inc_base, full_ret_ty);
}

typedef struct {
    const MirModule *mod;
    const MirFunc **fns;
    uint32_t n;
    int *index, *lowlink, *on_stack;
    int cur_index;
    uint32_t *stack;
    uint32_t sp;
    uint32_t **sccs;
    uint32_t *scc_lens;
    uint32_t scc_cnt;
} LmTarjan;

static int lm_find_fn_idx(const LmTarjan *tj, const MirFunc *f) {
    for (uint32_t i = 0; i < tj->n; ++i)
        if (tj->fns[i] == f) return (int)i;
    return -1;
}

static void lm_tarjan_dfs(LmTarjan *tj, uint32_t u) {
    tj->index[u] = tj->lowlink[u] = tj->cur_index++;
    tj->stack[tj->sp++] = u;
    tj->on_stack[u] = 1;
    const MirFunc *fn = tj->fns[u];
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->op == MIR_OP_CALL && in->callee_name) {
                const MirFunc *cf = mir_find_func(tj->mod, in->callee_name);
                int vi = cf ? lm_find_fn_idx(tj, cf) : -1;
                if (vi < 0) continue;
                uint32_t v = (uint32_t)vi;
                if (tj->index[v] < 0) {
                    lm_tarjan_dfs(tj, v);
                    if (tj->lowlink[v] < tj->lowlink[u]) tj->lowlink[u] = tj->lowlink[v];
                } else if (tj->on_stack[v] && tj->index[v] < tj->lowlink[u]) {
                    tj->lowlink[u] = tj->index[v];
                }
            }
        }
    }
    if (tj->lowlink[u] == tj->index[u]) {
        uint32_t start = tj->sp;
        while (start > 0 && tj->stack[start - 1] != u) start--;
        if (start > 0) start--;
        uint32_t len = tj->sp - start;
        uint32_t *grp = malloc(sizeof(uint32_t) * len);
        for (uint32_t k = 0; k < len; ++k) {
            uint32_t w = tj->stack[start + k];
            tj->on_stack[w] = 0;
            grp[k] = w;
        }
        tj->sp = start;
        tj->sccs[tj->scc_cnt] = grp;
        tj->scc_lens[tj->scc_cnt] = len;
        tj->scc_cnt++;
    }
}

static int lm_emit_const_str_bytes(Arena *arena, const MirInst *in, const char **out_expr) {
    char *buf = NULL; size_t sz = 0;
    FILE *f = open_memstream(&buf, &sz);
    if (!f) return 0;
    fputc('[', f);
    for (size_t i = 0; i < in->str_len; ++i) {
        if (i) fputs(", ", f);
        fprintf(f, "(BitVec.ofNat 8 %u)", (unsigned)(unsigned char)in->str_imm[i]);
    }
    fputc(']', f);
    fclose(f);
    *out_expr = arena_strdup(arena, buf);
    free(buf);
    return 1;
}

int wky_emit_lean_model(Arena *arena,
                        const MirModule *mod,
                        const char *out_path,
                        char out_digest_hex[65],
                        char *err_buf, size_t err_cap) {
    char *body = NULL; size_t body_sz = 0;
    FILE *out = open_memstream(&body, &body_sz);
    if (!out) {
        snprintf(err_buf, err_cap, "lean-model: open_memstream failed");
        return 0;
    }
    fputs(LM_PRELUDE, out);
    lm_emit_all_types(arena, out, mod);

    uint32_t fcap = 0, fn_cnt = 0;
    const MirFunc **fns = NULL;
    for (const MirFunc *fn = mod->funcs; fn; fn = fn->next) {
        if (fn->is_extern || fn->block_count == 0) continue;
        if (fn->assurance.is_spec_fn || fn->assurance.is_math_fn || fn->assurance.is_proof_fn) continue;
        if (fn->assurance.has_unsafe || fn->assurance.has_inline_asm) continue;
        if (fn_cnt == fcap) {
            fcap = fcap ? fcap * 2u : 32u;
            const MirFunc **nf = realloc(fns, sizeof(*nf) * fcap);
            if (!nf) { free(fns); fclose(out); free(body); return 0; }
            fns = nf;
        }
        fns[fn_cnt++] = fn;
    }

    uint32_t emitted = 0;
    if (fn_cnt > 0) {
        LmTarjan tj = {
            .mod = mod, .fns = fns, .n = fn_cnt,
            .index = malloc(sizeof(int) * fn_cnt),
            .lowlink = malloc(sizeof(int) * fn_cnt),
            .on_stack = calloc(fn_cnt, sizeof(int)),
            .cur_index = 0,
            .stack = malloc(sizeof(uint32_t) * fn_cnt),
            .sp = 0,
            .sccs = calloc(fn_cnt, sizeof(uint32_t *)),
            .scc_lens = calloc(fn_cnt, sizeof(uint32_t)),
            .scc_cnt = 0
        };
        for (uint32_t i = 0; i < fn_cnt; ++i) tj.index[i] = -1;
        for (uint32_t i = 0; i < fn_cnt; ++i)
            if (tj.index[i] < 0) lm_tarjan_dfs(&tj, i);
        int ok = 1;
        /* Tarjan emits SCCs in reverse topological (callee-first) order! */
        for (uint32_t si = 0; si < tj.scc_cnt && ok; ++si) {
            uint32_t len = tj.scc_lens[si];
            if (len >= 2) {
                fputs("mutual\n", out);
                for (uint32_t k = 0; k < len && ok; ++k) {
                    if (!lm_emit_func(arena, out, mod, fns[tj.sccs[si][k]], 1, 0, err_buf, err_cap))
                        ok = 0;
                    else
                        emitted++;
                }
                fputs("end\n\n", out);
                for (uint32_t k = 0; k < len && ok; ++k)
                    lm_emit_func_contracts_only(arena, out, mod, fns[tj.sccs[si][k]], 1);
            } else {
                if (!lm_emit_func(arena, out, mod, fns[tj.sccs[si][0]], 0, 1, err_buf, err_cap))
                    ok = 0;
                else
                    emitted++;
            }
        }
        for (uint32_t si = 0; si < tj.scc_cnt; ++si) free(tj.sccs[si]);
        free(tj.sccs); free(tj.scc_lens); free(tj.stack);
        free(tj.on_stack); free(tj.lowlink); free(tj.index);
        free(fns);
        if (!ok) { fclose(out); free(body); return 0; }
    }
    fputs("end Whisky.Model\n", out);
    fclose(out);

    still_sha256_hex((const unsigned char *)body, body_sz, out_digest_hex);
    if (out_path) {
        FILE *wf = fopen(out_path, "w");
        if (!wf) {
            free(body);
            snprintf(err_buf, err_cap, "lean-model: cannot write '%s'", out_path);
            return 0;
        }
        fprintf(wf, "-- Auto-generated by Whisky Aeneas-style MIR->Lean4 extractor (DO NOT EDIT)\n"
                    "-- ModelSHA256: %s\n"
                    "-- CheckerVersionID: %u\n"
                    "-- Functions: %u\n\n",
                out_digest_hex, WKY_MIR_CHECKER_VERSION, emitted);
        fputs(body, wf);
        if (fclose(wf) != 0) {
            free(body);
            snprintf(err_buf, err_cap, "lean-model: failed closing '%s'", out_path);
            return 0;
        }
    }
    free(body);
    return 1;
}

static char *lm_read_file(const char *path, size_t *sz_out) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    if (sz < 0) { fclose(f); return NULL; }
    fseek(f, 0, SEEK_SET);
    char *buf = malloc((size_t)sz + 1);
    if (!buf) { fclose(f); return NULL; }
    size_t nr = fread(buf, 1, (size_t)sz, f);
    fclose(f);
    buf[nr] = '\0';
    if (sz_out) *sz_out = nr;
    return buf;
}

/* Strip Lean `--` line comments, nested `/- ... -/` block comments, and replace
 * string literals with `""` so keyword scanning ignores docs/comments/strings. */
static char *lm_strip_comments_and_strings(const char *src) {
    size_t n = strlen(src);
    char *out = malloc(n + 1);
    if (!out) return NULL;
    size_t o = 0, i = 0;
    int block_depth = 0;
    while (i < n) {
        if (block_depth > 0) {
            if (src[i] == '/' && i + 1 < n && src[i + 1] == '-') { block_depth++; i += 2; continue; }
            if (src[i] == '-' && i + 1 < n && src[i + 1] == '/') { block_depth--; i += 2; continue; }
            if (src[i] == '\n') out[o++] = '\n';
            i++;
            continue;
        }
        if (src[i] == '-' && i + 1 < n && src[i + 1] == '-') {
            while (i < n && src[i] != '\n') i++;
            continue;
        }
        if (src[i] == '/' && i + 1 < n && src[i + 1] == '-') {
            block_depth = 1; i += 2; continue;
        }
        if (src[i] == '"') {
            out[o++] = ' ';
            i++;
            while (i < n && src[i] != '"') {
                if (src[i] == '\\' && i + 1 < n) { i += 2; continue; }
                if (src[i] == '\n') out[o++] = '\n';
                i++;
            }
            if (i < n) i++;
            out[o++] = ' ';
            continue;
        }
        out[o++] = src[i++];
    }
    out[o] = '\0';
    return out;
}

static int lm_has_word(const char *src, const char *kw) {
    size_t kl = strlen(kw);
    const char *p = src;
    while ((p = strstr(p, kw)) != NULL) {
        int l_ok = (p == src) || !(isalnum((unsigned char)p[-1]) || p[-1] == '_' || p[-1] == '.');
        char r = p[kl];
        int r_ok = !(isalnum((unsigned char)r) || r == '_' || r == '.');
        if (l_ok && r_ok) return 1;
        p += kl;
    }
    return 0;
}

static void lm_append_axiom_prints(FILE *cf, const char *stripped) {
    char ns_stack[16][128];
    int ns_depth = 0;
    const char *p = stripped;
    while (*p) {
        while (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n') p++;
        if (!*p) break;
        const char *line_start = p;
        if (strncmp(p, "namespace", 9) == 0 && (p[9] == ' ' || p[9] == '\t')) {
            p += 9;
            while (*p == ' ' || *p == '\t') p++;
            const char *ns = p;
            while (isalnum((unsigned char)*p) || *p == '_' || *p == '.') p++;
            if (p > ns && ns_depth < 16) {
                size_t l = (size_t)(p - ns);
                if (l > 127) l = 127;
                memcpy(ns_stack[ns_depth], ns, l);
                ns_stack[ns_depth][l] = '\0';
                ns_depth++;
            }
        } else if (strncmp(p, "end", 3) == 0 && (p[3] == '\0' || p[3] == ' ' || p[3] == '\t' || p[3] == '\r' || p[3] == '\n')) {
            if (ns_depth > 0) ns_depth--;
        } else {
            int is_thm = 0;
            if (strncmp(p, "private", 7) == 0 && (p[7] == ' ' || p[7] == '\t')) {
                p += 7;
                while (*p == ' ' || *p == '\t') p++;
                if ((strncmp(p, "theorem", 7) == 0 && (p[7] == ' ' || p[7] == '\t')) ||
                    (strncmp(p, "lemma", 5) == 0 && (p[5] == ' ' || p[5] == '\t')))
                    is_thm = 0; /* private theorem cannot be #print axioms at top level */
            } else if (strncmp(p, "theorem", 7) == 0 && (p[7] == ' ' || p[7] == '\t')) {
                p += 7; is_thm = 1;
            } else if (strncmp(p, "lemma", 5) == 0 && (p[5] == ' ' || p[5] == '\t')) {
                p += 5; is_thm = 1;
            }
            if (is_thm) {
                while (*p == ' ' || *p == '\t') p++;
                const char *ns = p;
                while (isalnum((unsigned char)*p) || *p == '_' || *p == '.') p++;
                if (p > ns) {
                    fputs("\n#print axioms ", cf);
                    for (int d = 0; d < ns_depth; ++d)
                        fprintf(cf, "%s.", ns_stack[d]);
                    fwrite(ns, 1, (size_t)(p - ns), cf);
                    fputc('\n', cf);
                }
            }
        }
        p = line_start;
        while (*p && *p != '\n') p++;
    }
}

static char *lm_run_lean_argv(char *const argv[], int *rc_out) {
    int fds[2];
    if (pipe(fds) != 0) return NULL;
    posix_spawn_file_actions_t fa;
    posix_spawn_file_actions_init(&fa);
    posix_spawn_file_actions_adddup2(&fa, fds[1], STDOUT_FILENO);
    posix_spawn_file_actions_adddup2(&fa, fds[1], STDERR_FILENO);
    posix_spawn_file_actions_addclose(&fa, fds[0]);
    posix_spawn_file_actions_addclose(&fa, fds[1]);
    pid_t pid = -1;
    int sp = posix_spawnp(&pid, argv[0], &fa, NULL, argv, environ);
    posix_spawn_file_actions_destroy(&fa);
    close(fds[1]);
    if (sp != 0) { close(fds[0]); return NULL; }

    size_t cap = 4096, len = 0;
    char *buf = malloc(cap);
    if (!buf) { close(fds[0]); waitpid(pid, rc_out, 0); return NULL; }
    for (;;) {
        if (len + 1024 >= cap) {
            cap *= 2;
            char *nb = realloc(buf, cap);
            if (!nb) { free(buf); close(fds[0]); waitpid(pid, rc_out, 0); return NULL; }
            buf = nb;
        }
        ssize_t r = read(fds[0], buf + len, cap - len - 1);
        if (r < 0) {
            if (errno == EINTR) continue;
            break;
        }
        if (r == 0) break;
        len += (size_t)r;
    }
    buf[len] = '\0';
    close(fds[0]);
    int status = 0;
    while (waitpid(pid, &status, 0) < 0) if (errno != EINTR) break;
    if (rc_out) *rc_out = status;
    return buf;
}

static int lm_audit_axiom_lines(const char *outbuf, char *bad_axiom, size_t bad_cap) {
    const char *p = outbuf;
    while ((p = strstr(p, "depends on axioms:")) != NULL) {
        const char *lb = strchr(p, '[');
        const char *rb = lb ? strchr(lb, ']') : NULL;
        if (!lb || !rb) {
            snprintf(bad_axiom, bad_cap, "<malformed axiom list>");
            return 0;
        }
        const char *q = lb + 1;
        while (q < rb) {
            while (q < rb && (*q == ' ' || *q == '\t' || *q == ',' || *q == '\n' || *q == '\r')) q++;
            const char *ns = q;
            while (q < rb && (isalnum((unsigned char)*q) || *q == '_' || *q == '.')) q++;
            if (q > ns) {
                size_t l = (size_t)(q - ns);
                if (!((l == 7 && !strncmp(ns, "propext", 7)) ||
                      (l == 16 && !strncmp(ns, "Classical.choice", 16)) ||
                      (l == 10 && !strncmp(ns, "Quot.sound", 10)))) {
                    if (l >= bad_cap) l = bad_cap - 1;
                    memcpy(bad_axiom, ns, l);
                    bad_axiom[l] = '\0';
                    return 0;
                }
            }
        }
        p = rb + 1;
    }
    return 1;
}

int wky_verify_lean_model_cached(Arena *arena,
                                 const MirModule *mod,
                                 const char *model_path,
                                 const char *proof_path,
                                 const char *cache_dir,
                                 int use_cache,
                                 int *cache_hit_out,
                                 char *err_buf, size_t err_cap) {
    (void)arena;
    (void)mod;
    if (cache_hit_out) *cache_hit_out = 0;
    size_t msz = 0, psz = 0;
    char *mbuf = lm_read_file(model_path, &msz);
    char *pbuf = lm_read_file(proof_path, &psz);
    if (!mbuf || !pbuf) {
        free(mbuf); free(pbuf);
        snprintf(err_buf, err_cap, "lean-model-verify: cannot read model or proof file");
        return 0;
    }

    char lean_ver[128] = "unknown";
    int vrc = 0;
    char *vargv[] = { "lean", "--version", NULL };
    char *vout = lm_run_lean_argv(vargv, &vrc);
    if (vout) {
        char *nl = strchr(vout, '\n');
        if (nl) *nl = '\0';
        snprintf(lean_ver, sizeof(lean_ver), "%s", vout);
        free(vout);
    }

    char mhash[65], phash[65], key_hex[65];
    still_sha256_hex((const unsigned char *)mbuf, msz, mhash);
    still_sha256_hex((const unsigned char *)pbuf, psz, phash);
    char key_in[512];
    int kn = snprintf(key_in, sizeof(key_in), "lmv2|%u|%s|%s|%s",
                      WKY_MIR_CHECKER_VERSION, mhash, phash, lean_ver);
    still_sha256_hex((const unsigned char *)key_in, (size_t)kn, key_hex);

    const char *cdir = (cache_dir && cache_dir[0]) ? cache_dir : ".wky_cache/lean_models";
    char cfile[1152];
    snprintf(cfile, sizeof(cfile), "%s/%s.ok", cdir, key_hex);
    if (use_cache) {
        size_t csz = 0;
        char *cbuf = lm_read_file(cfile, &csz);
        if (cbuf) {
            int ok_receipt = (csz >= 64 && strncmp(cbuf, key_hex, 64) == 0);
            free(cbuf);
            if (ok_receipt) {
                free(mbuf); free(pbuf);
                if (cache_hit_out) *cache_hit_out = 1;
                return 1;
            }
        }
    }

    char *stripped = lm_strip_comments_and_strings(pbuf);
    if (!stripped) {
        free(mbuf); free(pbuf);
        snprintf(err_buf, err_cap, "lean-model-verify: out of memory");
        return 0;
    }
    static const char *const BANNED[] = {
        "sorry", "admit", "axiom", "unsafe", "partial",
        "implemented_by", "extern", "native_decide", "bv_decide",
        "elab", "macro", "initialize", "set_option", "run_meta", "run_cmd"
    };
    for (size_t bi = 0; bi < sizeof(BANNED) / sizeof(*BANNED); ++bi) {
        if (lm_has_word(stripped, BANNED[bi])) {
            free(stripped); free(mbuf); free(pbuf);
            snprintf(err_buf, err_cap,
                     "lean-model-verify: proof file contains forbidden keyword '%s'", BANNED[bi]);
            return 0;
        }
    }

    static uint32_t lm_tmp_seq = 0;
    char tdir[256];
    int made = 0;
    for (int tries = 0; tries < 64; ++tries) {
        snprintf(tdir, sizeof(tdir), "/tmp/wky-lm-%d-%u", (int)getpid(), lm_tmp_seq++);
        if (mkdir(tdir, 0700) == 0) { made = 1; break; }
    }
    if (!made) {
        free(stripped); free(mbuf); free(pbuf);
        snprintf(err_buf, err_cap, "lean-model-verify: failed creating temp directory");
        return 0;
    }
    char comb_path[280];
    snprintf(comb_path, sizeof(comb_path), "%s/Check.lean", tdir);
    FILE *cf = fopen(comb_path, "wb");
    if (!cf) {
        rmdir(tdir); free(stripped); free(mbuf); free(pbuf);
        snprintf(err_buf, err_cap, "lean-model-verify: cannot write combined Lean file");
        return 0;
    }
    fwrite(mbuf, 1, msz, cf);
    fputs("\n\n", cf);
    fwrite(pbuf, 1, psz, cf);
    fputc('\n', cf);
    lm_append_axiom_prints(cf, stripped);
    fclose(cf);
    free(stripped); free(mbuf); free(pbuf);

    int rc = 0;
    char *largv[] = { "lean", comb_path, NULL };
    char *outbuf = lm_run_lean_argv(largv, &rc);
    unlink(comb_path);
    rmdir(tdir);
    if (!outbuf) {
        snprintf(err_buf, err_cap, "lean-model-verify: failed to invoke lean");
        return 0;
    }
    char bad_ax[128] = "";
    int ax_ok = lm_audit_axiom_lines(outbuf, bad_ax, sizeof(bad_ax));
    if (!WIFEXITED(rc) || WEXITSTATUS(rc) != 0 || !ax_ok ||
        strstr(outbuf, "sorryAx") || strstr(outbuf, "ofReduceBool") ||
        strstr(outbuf, "trustCompiler") || strstr(outbuf, "warning:")) {
        if (!ax_ok)
            snprintf(err_buf, err_cap, "lean-model-verify FAILED: disallowed axiom '%s'", bad_ax);
        else
            snprintf(err_buf, err_cap, "lean-model-verify FAILED (rc=%d): %.768s",
                     WIFEXITED(rc) ? WEXITSTATUS(rc) : rc, outbuf);
        free(outbuf);
        return 0;
    }
    free(outbuf);

    if (use_cache) {
        char tmp_dir[1024];
        snprintf(tmp_dir, sizeof(tmp_dir), "%s", cdir);
        for (char *p = tmp_dir + 1; *p; ++p) {
            if (*p == '/') { *p = '\0'; (void)mkdir(tmp_dir, 0755); *p = '/'; }
        }
        (void)mkdir(tmp_dir, 0755);
        char tmp_ok[1200];
        snprintf(tmp_ok, sizeof(tmp_ok), "%s.%d", cfile, (int)getpid());
        FILE *of = fopen(tmp_ok, "w");
        if (of) {
            fprintf(of, "%s\n", key_hex);
            fclose(of);
            (void)rename(tmp_ok, cfile);
        }
    }
    return 1;
}
