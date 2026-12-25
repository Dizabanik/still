/-
  WhiskyProof.FoldsSums — Reusable folds and sums: sum_snoc (Appendix C sum_step),
  sum_append, permutation invariance of sums, upper bounds, and fold congruence.
  Zero `sorry`, standard 3 axioms only.
-/
namespace WhiskyProof.FoldsSums

def seqSum : List Int → Int
  | [] => 0
  | x :: xs => x + seqSum xs

def seqFold {α β : Type} (f : β → α → β) (init : β) : List α → β
  | [] => init
  | x :: xs => seqFold f (f init x) xs

theorem sum_empty : seqSum [] = 0 := rfl

theorem sum_cons (x : Int) (xs : List Int) :
    seqSum (x :: xs) = x + seqSum xs := rfl

theorem sum_append (a b : List Int) :
    seqSum (a ++ b) = seqSum a + seqSum b := by
  induction a with
  | nil => simp [seqSum]
  | cons x xs ih =>
      simp [seqSum, ih]
      omega

/-- Exact `sum_step` lemma from Appendix C: appending `x` adds `x` to the sum. -/
theorem sum_snoc (xs : List Int) (x : Int) :
    seqSum (xs ++ [x]) = seqSum xs + x := by
  rw [sum_append]
  simp [seqSum]

theorem sum_perm_eq {a b : List Int} (hp : List.Perm a b) :
    seqSum a = seqSum b := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [seqSum, ih]
  | swap x y xs => simp [seqSum]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sum_bound_le (xs : List Int) (M : Int)
    (hbound : ∀ x ∈ xs, x ≤ M) :
    seqSum xs ≤ (xs.length : Int) * M := by
  induction xs with
  | nil => simp [seqSum]
  | cons x xs ih =>
      have hx : x ≤ M := hbound x (List.mem_cons_self ..)
      have htail : seqSum xs ≤ (xs.length : Int) * M :=
        ih (fun y hy => hbound y (List.mem_cons_of_mem x hy))
      simp only [seqSum, List.length_cons, Int.natCast_add, Int.natCast_one]
      have hmul : ((xs.length : Int) + 1) * M = (xs.length : Int) * M + M := by
        rw [Int.add_mul, Int.one_mul]
      omega

theorem fold_snoc {α β : Type} (f : β → α → β) (init : β) (xs : List α) (x : α) :
    seqFold f init (xs ++ [x]) = f (seqFold f init xs) x := by
  induction xs generalizing init with
  | nil => rfl
  | cons y ys ih =>
      simp [seqFold, ih]

theorem fold_cong {α β : Type} (f g : β → α → β) (init : β) (xs : List α)
    (hfg : ∀ acc x, x ∈ xs → f acc x = g acc x) :
    seqFold f init xs = seqFold g init xs := by
  induction xs generalizing init with
  | nil => rfl
  | cons y ys ih =>
      simp only [seqFold]
      rw [hfg init y (List.mem_cons_self ..)]
      exact ih (g init y) (fun acc x hx => hfg acc x (List.mem_cons_of_mem y hx))

end WhiskyProof.FoldsSums
