/-
  Phase 2 §3.1 Milestone 1: Mechanized Soundness Proofs for
    1. Total loops with inductive invariants & well-founded natural variants
    2. Early `break` exits (cannot infer negated loop guard `¬guard`)
    3. Entry-snapshotted recursive measures (strong induction on Nat)
    4. Ghost-state erasure / non-interference (ghost cannot affect exec state/outcome)

  Standalone Lean 4 module — independent of retired lean/WkyVcc/.
  Zero `sorry`, zero custom axioms (standard 3 axioms only).
-/
namespace WhiskyVir.M1

-- 1. Total loop with inductive invariant and decreasing natural variant.
inductive LoopOutcome (α : Type) where
  | exited (s : α)
  | broke (s : α)
  | trapped
deriving DecidableEq, Repr

/-- Bounded-fuel operational execution of a while loop with optional early break. -/
def runLoopFuel {α : Type} (guard : α → Bool) (breakCond : α → Bool)
    (step : α → Option α) : Nat → α → Option (LoopOutcome α)
  | 0, _ => none
  | fuel + 1, s =>
      if !guard s then
        some (.exited s)
      else if breakCond s then
        some (.broke s)
      else
        match step s with
        | none => some .trapped
        | some s' => runLoopFuel guard breakCond step fuel s'

/-- Theorem: A loop with inductive invariant `Inv`, non-trapping step under `Inv ∧ guard ∧ ¬break`,
    and strictly decreasing variant `var : α → Nat` terminates within `var s + 1` steps,
    never traps, establishes `Inv ∧ ¬guard` on normal exit, and establishes `Inv ∧ guard ∧ breakCond`
    on `break` exit (preserving `Inv` while NOT claiming `¬guard`). -/
theorem while_loop_sound {α : Type}
    (guard breakCond : α → Bool)
    (step : α → Option α)
    (Inv : α → Prop)
    (var : α → Nat)
    (h_step : ∀ s, Inv s → guard s = true → breakCond s = false →
        ∃ s', step s = some s' ∧ Inv s' ∧ var s' < var s) :
    ∀ k s, Inv s → var s ≤ k →
      ∃ out, runLoopFuel guard breakCond step (k + 1) s = some out ∧
        match out with
        | .exited s' => Inv s' ∧ guard s' = false
        | .broke s' => Inv s' ∧ guard s' = true ∧ breakCond s' = true
        | .trapped => False := by
  intro k
  induction k with
  | zero =>
      intro s hInv hle
      by_cases hg : guard s = true
      · by_cases hb : breakCond s = true
        · refine ⟨.broke s, ?_, hInv, hg, hb⟩
          simp [runLoopFuel, hg, hb]
        · have hb' : breakCond s = false := Bool.eq_false_iff.mpr hb
          rcases h_step s hInv hg hb' with ⟨s', _, _, hlt⟩
          omega
      · have hg' : guard s = false := Bool.eq_false_iff.mpr hg
        refine ⟨.exited s, ?_, hInv, hg'⟩
        simp [runLoopFuel, hg']
  | succ k ih =>
      intro s hInv hle
      by_cases hg : guard s = true
      · by_cases hb : breakCond s = true
        · refine ⟨.broke s, ?_, hInv, hg, hb⟩
          simp [runLoopFuel, hg, hb]
        · have hb' : breakCond s = false := Bool.eq_false_iff.mpr hb
          rcases h_step s hInv hg hb' with ⟨s', hst, hInv', hlt⟩
          have hle' : var s' ≤ k := by omega
          rcases ih s' hInv' hle' with ⟨out, hrun, hpost⟩
          refine ⟨out, ?_, hpost⟩
          rw [runLoopFuel]
          simp [hg, hb', hst, hrun]
      · have hg' : guard s = false := Bool.eq_false_iff.mpr hg
        refine ⟨.exited s, ?_, hInv, hg'⟩
        simp [runLoopFuel, hg']

/-- Concrete counterexample proving early `break` cannot justify `i = n` (the negated guard). -/
theorem break_does_not_imply_not_guard :
    let guard (i : Nat) := decide (i < 5)
    let brk (i : Nat) := decide (i = 0)
    runLoopFuel guard brk (fun i => some (i + 1)) 6 0 = some (.broke 0) ∧
    (0 : Nat) ≠ 5 := by
  decide

-- 2. Entry-snapshotted recursive measure termination (strong induction on Nat).
def recFuel {α β : Type} (baseCond : α → Bool) (baseVal : α → β)
    (recArg : α → α) (combine : α → β → β) : Nat → α → Option β
  | 0, _ => none
  | fuel + 1, x =>
      if baseCond x then some (baseVal x)
      else
        match recFuel baseCond baseVal recArg combine fuel (recArg x) with
        | none => none
        | some r => some (combine x r)

theorem rec_measure_terminates {α β : Type}
    (Pre : α → Prop)
    (baseCond : α → Bool) (baseVal : α → β)
    (recArg : α → α) (combine : α → β → β)
    (measure : α → Nat)
    (h_pre_step : ∀ x, Pre x → baseCond x = false → Pre (recArg x))
    (h_dec : ∀ x, Pre x → baseCond x = false → measure (recArg x) < measure x) :
    ∀ k x, Pre x → measure x ≤ k →
      ∃ r, recFuel baseCond baseVal recArg combine (k + 1) x = some r := by
  intro k
  induction k with
  | zero =>
      intro x hp hle
      by_cases hb : baseCond x = true
      · exact ⟨baseVal x, by simp [recFuel, hb]⟩
      · have hbf : baseCond x = false := Bool.eq_false_iff.mpr hb
        have hlt := h_dec x hp hbf
        omega
  | succ k ih =>
      intro x hp hle
      by_cases hb : baseCond x = true
      · exact ⟨baseVal x, by simp [recFuel, hb]⟩
      · have hbf : baseCond x = false := Bool.eq_false_iff.mpr hb
        have hp' := h_pre_step x hp hbf
        have hlt := h_dec x hp hbf
        rcases ih (recArg x) hp' (by omega) with ⟨r, hr⟩
        exact ⟨combine x r, by rw [recFuel]; simp [hbf, hr]⟩

-- 3. Ghost-erasure / non-interference: executable step ignores ghost component `γ`.
structure GState (ε γ : Type) where
  exec : ε
  ghost : γ

def stepWithGhost {ε γ : Type} (execStep : ε → ε) (ghostStep : ε → γ → γ)
    (s : GState ε γ) : GState ε γ :=
  { exec := execStep s.exec, ghost := ghostStep s.exec s.ghost }

def runGhostSeq {ε γ : Type} (execStep : ε → ε) (ghostStep : ε → γ → γ) :
    Nat → GState ε γ → GState ε γ
  | 0, s => s
  | n + 1, s => runGhostSeq execStep ghostStep n (stepWithGhost execStep ghostStep s)

theorem ghost_erasure_sound {ε γ : Type}
    (execStep : ε → ε) (ghostStep : ε → γ → γ) :
    ∀ n e g1 g2,
      (runGhostSeq execStep ghostStep n ⟨e, g1⟩).exec =
      (runGhostSeq execStep ghostStep n ⟨e, g2⟩).exec := by
  intro n
  induction n with
  | zero => intro e g1 g2; rfl
  | succ n ih =>
      intro e g1 g2
      exact ih (execStep e) (ghostStep e g1) (ghostStep e g2)

end WhiskyVir.M1
