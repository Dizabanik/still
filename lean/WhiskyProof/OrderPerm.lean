/-
  WhiskyProof.OrderPerm — Ordering, multiset permutations (`List.Perm` & `count`),
  array swaps with frame, complete verified insertion sort, and binary search step.
  Zero `sorry`, standard 3 axioms only.
-/
namespace WhiskyProof.OrderPerm

inductive Sorted : List Int → Prop where
  | nil : Sorted []
  | single (x : Int) : Sorted [x]
  | cons {x y : Int} {rest : List Int} (hxy : x ≤ y) (hrest : Sorted (y :: rest)) :
      Sorted (x :: y :: rest)

def arrSwap {α : Type} (a : Nat → α) (i j : Nat) : Nat → α :=
  fun k => if k = i then a j else if k = j then a i else a k

theorem arrSwap_frame {α : Type} (a : Nat → α) (i j k : Nat)
    (hki : k ≠ i) (hkj : k ≠ j) :
    arrSwap a i j k = a k := by
  simp [arrSwap, hki, hkj]

theorem arrSwap_invol {α : Type} (a : Nat → α) (i j : Nat) :
    arrSwap (arrSwap a i j) i j = a := by
  funext k
  by_cases hki : k = i
  · subst hki
    by_cases hij : k = j
    · simp [arrSwap, hij]
    · simp [arrSwap, Ne.symm hij]
  · by_cases hkj : k = j
    · subst hkj; simp [arrSwap, hki]
    · simp [arrSwap, hki, hkj]

def insertSorted (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

theorem insertSorted_perm (x : Int) (xs : List Int) :
    List.Perm (insertSorted x xs) (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
      unfold insertSorted
      by_cases hle : x ≤ y
      · simp [hle]
      · simp [hle]
        exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private theorem insertSorted_head_ge (x y : Int) (ys : List Int)
    (h1 : y ≤ x) (h2 : ∀ z, ys.head? = some z → y ≤ z) :
    ∀ z, (insertSorted x ys).head? = some z → y ≤ z := by
  cases ys with
  | nil =>
      intro z hz
      simp [insertSorted] at hz
      subst hz; exact h1
  | cons w ws =>
      intro z hz
      unfold insertSorted at hz
      by_cases hle : x ≤ w
      · simp [hle] at hz; subst hz; exact h1
      · simp [hle] at hz; rw [← hz]; exact h2 w rfl

theorem insertSorted_sorted (x : Int) (xs : List Int) (hs : Sorted xs) :
    Sorted (insertSorted x xs) := by
  induction xs with
  | nil => exact Sorted.single x
  | cons y ys ih =>
      unfold insertSorted
      by_cases hle : x ≤ y
      · simp [hle]
        exact Sorted.cons hle hs
      · simp [hle]
        have hyx : y ≤ x := by omega
        cases hs with
        | single _ => exact Sorted.cons hyx (Sorted.single x)
        | cons hrest_le htail =>
            rename_i w ws
            have hins := ih htail
            cases hres : insertSorted x (w :: ws) with
            | nil =>
                have hp := insertSorted_perm x (w :: ws)
                rw [hres] at hp
                cases hp.length_eq
            | cons z zs =>
                have hz_ge : y ≤ z := by
                  apply insertSorted_head_ge x y (w :: ws) hyx
                  · intro q hq; simp at hq; subst hq; exact hrest_le
                  · simp [hres]
                rw [hres] at hins
                exact Sorted.cons hz_ge hins

def insertionSort : List Int → List Int
  | [] => []
  | x :: xs => insertSorted x (insertionSort xs)

theorem insertionSort_perm (xs : List Int) :
    List.Perm (insertionSort xs) xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
      exact (insertSorted_perm x (insertionSort xs)).trans (List.Perm.cons x ih)

theorem insertionSort_count_eq (xs : List Int) (v : Int) :
    (insertionSort xs).count v = xs.count v :=
  (insertionSort_perm xs).count_eq v

theorem insertionSort_sorted (xs : List Int) :
    Sorted (insertionSort xs) := by
  induction xs with
  | nil => exact Sorted.nil
  | cons x xs ih => exact insertSorted_sorted x (insertionSort xs) ih

theorem insertionSort_sorted_and_perm (xs : List Int) :
    Sorted (insertionSort xs) ∧ List.Perm (insertionSort xs) xs :=
  ⟨insertionSort_sorted xs, insertionSort_perm xs⟩

theorem bsearch_step_bounds (lo hi : Nat) (hlt : lo < hi) :
    let mid := lo + (hi - lo) / 2
    lo ≤ mid ∧ mid < hi ∧ (hi - (mid + 1) < hi - lo) ∧ (mid - lo < hi - lo) := by
  dsimp
  omega

end WhiskyProof.OrderPerm
