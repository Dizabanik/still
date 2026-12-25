/-
  Phase 2 §3.1 Milestone 2: Mechanized Proofs for Arrays, Prefix Preservation,
  In-Place Swap (Ordering + Permutation + Frame), and Binary Search Midpoint.

  Standalone Lean 4 module — independent of retired lean/WkyVcc/.
  Zero `sorry`, zero custom axioms (standard 3 axioms only).
-/
namespace WhiskyVir.M2

abbrev Arr (α : Type) := Nat → α

def arrWrite {α : Type} (a : Arr α) (idx : Nat) (v : α) : Arr α :=
  fun k => if k = idx then v else a k

/-- Bounded stack push writes `x` at `len` and preserves the entire prefix `k < len`. -/
theorem stack_push_preserves_prefix {α : Type}
    (a : Arr α) (len : Nat) (x : α) :
    let a' := arrWrite a len x
    a' len = x ∧ ∀ k, k < len → a' k = a k := by
  refine ⟨?_, ?_⟩
  · simp [arrWrite]
  · intro k hk
    have hne : k ≠ len := Nat.ne_of_lt hk
    simp [arrWrite, hne]

/-- Concrete witness: corrupting index 0 violates prefix preservation even if `a'[len] = x`. -/
theorem corrupted_prefix_rejected :
    let a : Arr Nat := fun k => if k = 0 then 9 else 0
    let a' := arrWrite (arrWrite a 0 0) 2 7
    a' 2 = 7 ∧ a' 0 ≠ a 0 := by
  decide

/-- In-place ordered swap of distinct indices `i ≠ j` produces ordered elements,
    an exact permutation of the pair, and preserves every untouched index `k`. -/
def sortSwapPair (a : Arr Int) (i j : Nat) : Arr Int :=
  let x := a i
  let y := a j
  if x > y then arrWrite (arrWrite a i y) j x else a

theorem swap_sort_sound (a : Arr Int) (i j : Nat) (hne : i ≠ j) :
    let a' := sortSwapPair a i j
    a' i ≤ a' j ∧
    ((a' i = a i ∧ a' j = a j) ∨ (a' i = a j ∧ a' j = a i)) ∧
    (∀ k, k ≠ i → k ≠ j → a' k = a k) := by
  dsimp [sortSwapPair]
  by_cases hgt : a i > a j
  · simp [hgt, arrWrite, hne]
    refine ⟨by omega, ?_⟩
    intro k hki hkj
    simp [hki, hkj]
  · simp [hgt]
    omega

/-- Concrete witness: overwriting `a[j] = a[i]` fails the pair-permutation property. -/
theorem overwrite_swap_rejected :
    let a : Arr Int := fun k => if k = 0 then 10 else if k = 1 then 3 else 0
    let a' := arrWrite a 1 (a 0)
    ¬((a' 0 = a 0 ∧ a' 1 = a 1) ∨ (a' 0 = a 1 ∧ a' 1 = a 0)) := by
  decide

/-- Binary-search midpoint stays strictly within `[lo, hi)` whenever `lo < hi`. -/
theorem bsearch_midpoint_in_bounds (lo hi : Nat) (hlt : lo < hi) :
    let mid := lo + (hi - lo) / 2
    lo ≤ mid ∧ mid < hi := by
  dsimp
  omega

end WhiskyVir.M2
