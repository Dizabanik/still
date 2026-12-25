/-
  WhiskyProof.Induction — Strong induction, lexicographic well-founded
  induction, and bounded loop induction with early break.
  Zero `sorry`, standard 3 axioms only.
-/
namespace WhiskyProof.Induction

theorem strong_ind_nat (P : Nat → Prop)
    (step : ∀ n, (∀ m, m < n → P m) → P n) :
    ∀ n, P n :=
  fun n => Nat.strongRecOn (motive := P) n (fun k ih => step k ih)

def LexLt (a b : Nat × Nat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

theorem lex_pair_wf : WellFounded LexLt := by
  constructor
  intro ⟨x, y⟩
  induction x using Nat.strongRecOn generalizing y with
  | ind x ihx =>
      induction y using Nat.strongRecOn with
      | ind y ihy =>
          constructor
          intro ⟨x', y'⟩ hlt
          rcases hlt with hx | ⟨rfl, hy⟩
          · exact ihx x' hx y'
          · exact ihy y' hy

theorem countdown_terminates {α : Type} (P : α → Prop)
    (measure : α → Nat) (done : α → Bool) (step : α → α)
    (hstep : ∀ s, P s → done s = false → P (step s) ∧ measure (step s) < measure s) :
    ∀ s, P s → ∃ n, done (Nat.rec s (fun _ acc => if done acc then acc else step acc) n) = true := by
  intro s hp
  generalize hk : measure s = k
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
      by_cases hd : done s = true
      · exact ⟨0, hd⟩
      · have hdf : done s = false := Bool.eq_false_iff.mpr hd
        rcases hstep s hp hdf with ⟨hp', hlt⟩
        have hlt' : measure (step s) < k := by omega
        rcases ih (measure (step s)) hlt' (step s) hp' rfl with ⟨n, hn⟩
        refine ⟨n + 1, ?_⟩
        have hshift :
            ∀ m (x : α),
              (@Nat.rec (fun _ => α) (if done x then x else step x) (fun _ acc => if done acc then acc else step acc) m) =
              (@Nat.rec (fun _ => α) x (fun _ acc => if done acc then acc else step acc) (m + 1)) := by
          intro m
          induction m with
          | zero => intro x; rfl
          | succ m ihm =>
              intro x
              show (if done (@Nat.rec (fun _ => α) (if done x then x else step x) (fun _ acc => if done acc then acc else step acc) m)
                    then @Nat.rec (fun _ => α) (if done x then x else step x) (fun _ acc => if done acc then acc else step acc) m
                    else step (@Nat.rec (fun _ => α) (if done x then x else step x) (fun _ acc => if done acc then acc else step acc) m)) =
                   (if done (@Nat.rec (fun _ => α) x (fun _ acc => if done acc then acc else step acc) (m + 1))
                    then @Nat.rec (fun _ => α) x (fun _ acc => if done acc then acc else step acc) (m + 1)
                    else step (@Nat.rec (fun _ => α) x (fun _ acc => if done acc then acc else step acc) (m + 1)))
              rw [ihm x]
        have hrew := hshift n s
        simp only [hdf] at hrew
        simpa [← hrew] using hn

end WhiskyProof.Induction
