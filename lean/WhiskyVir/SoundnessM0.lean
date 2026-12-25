/-
  Phase 2 §3.1 Milestone 0: Formal Semantics & Obligation Completeness Proof
  for the M0 straight-line scalar + single-branch MIR subset.

  Standalone Lean 4 module — completely independent of retired lean/WkyVcc/.
  Zero `sorry`, zero custom axioms (standard axioms only).
-/
namespace WhiskyVir.M0

abbrev LocalId := Nat

inductive TrapKind where
  | overflow
  | underflow
  | divZero
  | signedMinDivNegOne
  | shiftOob
  | castOob
deriving DecidableEq, Repr

inductive Outcome where
  | ok (val : Int)
  | err (code : Int)
  | trap (k : TrapKind)
  | stuck
deriving DecidableEq, Repr

/-- Machine integer bounds helper (e.g. signed/unsigned width bounds). -/
structure Bounds where
  lo : Int
  hi : Int

def inBounds (b : Bounds) (v : Int) : Bool :=
  decide (b.lo ≤ v ∧ v ≤ b.hi)

/-- Core M0 instruction set: straight-line scalar arithmetic + division + cast. -/
inductive Op where
  | add (b : Bounds) (dst src1 src2 : LocalId)
  | sub (b : Bounds) (dst src1 src2 : LocalId)
  | sdiv (b : Bounds) (dst src1 src2 : LocalId)
  | ret (src : LocalId)
  | faultRet (code : Int)

abbrev State := LocalId → Option Int

def State.set (s : State) (x : LocalId) (v : Int) : State :=
  fun y => if y = x then some v else s y

/-- Single-step M0 execution semantics distinguishing err, trap, and stuck. -/
def execOp (op : Op) (s : State) : Outcome × State :=
  match op with
  | .add b dst x y =>
      match s x, s y with
      | some vx, some vy =>
          let r := vx + vy
          if inBounds b r then (.ok r, s.set dst r) else (.trap .overflow, s)
      | _, _ => (.stuck, s)
  | .sub b dst x y =>
      match s x, s y with
      | some vx, some vy =>
          let r := vx - vy
          if inBounds b r then (.ok r, s.set dst r) else (.trap .underflow, s)
      | _, _ => (.stuck, s)
  | .sdiv b dst x y =>
      match s x, s y with
      | some vx, some vy =>
          if vy = 0 then (.trap .divZero, s)
          else if vx = b.lo ∧ vy = -1 then (.trap .signedMinDivNegOne, s)
          else let r := vx / vy; (.ok r, s.set dst r)
      | _, _ => (.stuck, s)
  | .ret x =>
      match s x with
      | some vx => (.ok vx, s)
      | none => (.stuck, s)
  | .faultRet code =>
      (.err code, s)

/-- Branching M0 program: straight-line prefix, one branch condition, two leaves. -/
structure M0Func where
  pre : List Op
  condLocal : LocalId
  thenLeaf : Op
  elseLeaf : Op

/-- Execute a list of non-returning ops; stop immediately on trap/stuck/err. -/
def execSeq : List Op → State → Outcome × State
  | [], s => (.ok 0, s)
  | op :: rest, s =>
      match op with
      | .ret _ | .faultRet _ => execOp op s
      | _ =>
          match execOp op s with
          | (.ok _, s') => execSeq rest s'
          | (out, s') => (out, s')

/-- Big-step evaluation of a single-branch M0 function. -/
def evalM0 (f : M0Func) (s0 : State) : Outcome × State :=
  match execSeq f.pre s0 with
  | (.ok _, s1) =>
      match s1 f.condLocal with
      | some c =>
          if c ≠ 0 then execOp f.thenLeaf s1 else execOp f.elseLeaf s1
      | none => (.stuck, s1)
  | (out, s1) => (out, s1)

/-- Semantic obligation binding identity, op tag, path condition, predicate, and approval flag. -/
structure Obligation where
  oid : String
  opTag : String
  pathCond : String
  predText : String
  assumptionsApproved : Bool
  discharged : Bool
deriving DecidableEq, Repr

/-- Safety predicate for one operation in a concrete state `s`. -/
def opSafe (op : Op) (s : State) : Prop :=
  match op with
  | .add b _ x y =>
      ∃ vx vy, s x = some vx ∧ s y = some vy ∧ inBounds b (vx + vy) = true
  | .sub b _ x y =>
      ∃ vx vy, s x = some vx ∧ s y = some vy ∧ inBounds b (vx - vy) = true
  | .sdiv b _ x y =>
      ∃ vx vy, s x = some vx ∧ s y = some vy ∧ vy ≠ 0 ∧ ¬(vx = b.lo ∧ vy = -1)
  | .ret x =>
      ∃ vx, s x = some vx
  | .faultRet _ => True

/-- Every single-step op that satisfies `opSafe` yields neither `stuck` nor `trap`. -/
theorem execOp_safe_no_trap_no_stuck (op : Op) (s : State) (hs : opSafe op s) :
    (∀ k, (execOp op s).1 ≠ .trap k) ∧ (execOp op s).1 ≠ .stuck := by
  cases op with
  | add b dst x y =>
      rcases hs with ⟨vx, vy, hx, hy, hb⟩
      simp [execOp, hx, hy, hb]
  | sub b dst x y =>
      rcases hs with ⟨vx, vy, hx, hy, hb⟩
      simp [execOp, hx, hy, hb]
  | sdiv b dst x y =>
      rcases hs with ⟨vx, vy, hx, hy, hnz, hmin⟩
      have hmin' : ¬(vx = b.lo ∧ vy = -1) := hmin
      simp [execOp, hx, hy, hnz, hmin']
  | ret x =>
      rcases hs with ⟨vx, hx⟩
      simp [execOp, hx]
  | faultRet code =>
      simp [execOp]

/-- Inductive obligation soundness for a prefix sequence under precondition `P`. -/
def seqSafe : List Op → State → Prop
  | [], _ => True
  | op :: rest, s =>
      match op with
      | .ret _ | .faultRet _ => opSafe op s
      | _ => opSafe op s ∧ seqSafe rest (execOp op s).2

theorem execSeq_safe_no_trap_no_stuck :
    ∀ (ops : List Op) (s : State),
      seqSafe ops s →
      (∀ k, (execSeq ops s).1 ≠ .trap k) ∧ (execSeq ops s).1 ≠ .stuck
  | [], s, _ => by simp [execSeq]
  | op :: rest, s, hs => by
      cases op with
      | ret x => exact execOp_safe_no_trap_no_stuck (.ret x) s hs
      | faultRet c => exact execOp_safe_no_trap_no_stuck (.faultRet c) s hs
      | add b dst x y =>
          rcases hs with ⟨h1, hrest⟩
          rcases h1 with ⟨vx, vy, hx, hy, hb⟩
          have hstep : execOp (.add b dst x y) s = (.ok (vx + vy), s.set dst (vx + vy)) := by
            simp [execOp, hx, hy, hb]
          simpa [execSeq, hstep] using execSeq_safe_no_trap_no_stuck rest _ (by simpa [hstep] using hrest)
      | sub b dst x y =>
          rcases hs with ⟨h1, hrest⟩
          rcases h1 with ⟨vx, vy, hx, hy, hb⟩
          have hstep : execOp (.sub b dst x y) s = (.ok (vx - vy), s.set dst (vx - vy)) := by
            simp [execOp, hx, hy, hb]
          simpa [execSeq, hstep] using execSeq_safe_no_trap_no_stuck rest _ (by simpa [hstep] using hrest)
      | sdiv b dst x y =>
          rcases hs with ⟨h1, hrest⟩
          rcases h1 with ⟨vx, vy, hx, hy, hnz, hmin⟩
          have hstep : execOp (.sdiv b dst x y) s = (.ok (vx / vy), s.set dst (vx / vy)) := by
            simp [execOp, hx, hy, hnz, hmin]
          simpa [execSeq, hstep] using execSeq_safe_no_trap_no_stuck rest _ (by simpa [hstep] using hrest)

/-- Complete M0 obligation completeness theorem (§3.1 Milestone 0):
    When all prefix, branch-condition, and leaf obligations hold under entry precondition `P`,
    and the final result satisfies `Q`, no permitted execution can trap or get stuck. -/
theorem m0_obligations_sound (f : M0Func) (P : State → Prop) (Q : State → Int → Prop)
    (h_pre : ∀ s0, P s0 → seqSafe f.pre s0)
    (h_cond : ∀ s0, P s0 → ∃ c, (execSeq f.pre s0).2 f.condLocal = some c)
    (h_then : ∀ s0 c, P s0 → (execSeq f.pre s0).2 f.condLocal = some c → c ≠ 0 →
                opSafe f.thenLeaf (execSeq f.pre s0).2 ∧
                (∀ v, (execOp f.thenLeaf (execSeq f.pre s0).2).1 = .ok v → Q s0 v))
    (h_else : ∀ s0 c, P s0 → (execSeq f.pre s0).2 f.condLocal = some c → c = 0 →
                opSafe f.elseLeaf (execSeq f.pre s0).2 ∧
                (∀ v, (execOp f.elseLeaf (execSeq f.pre s0).2).1 = .ok v → Q s0 v)) :
    ∀ s0, P s0 →
      (∀ k, (evalM0 f s0).1 ≠ .trap k) ∧
      (evalM0 f s0).1 ≠ .stuck ∧
      (∀ v, (evalM0 f s0).1 = .ok v → Q s0 v) := by
  intro s0 hp
  have hseq := execSeq_safe_no_trap_no_stuck f.pre s0 (h_pre s0 hp)
  cases hres : execSeq f.pre s0 with
  | mk out s1 =>
      cases out with
      | trap k =>
          have := hseq.1 k
          simp [hres] at this
      | stuck =>
          have := hseq.2
          simp [hres] at this
      | err code =>
          simp [evalM0, hres]
      | ok _ =>
          rcases h_cond s0 hp with ⟨c, hc⟩
          have hc' : s1 f.condLocal = some c := by simpa [hres] using hc
          by_cases hcn : c ≠ 0
          · rcases h_then s0 c hp hc hcn with ⟨hsafe, hq⟩
            have hstep := execOp_safe_no_trap_no_stuck f.thenLeaf s1 (by simpa [hres] using hsafe)
            refine ⟨?_, ?_, ?_⟩
            · intro k; simpa [evalM0, hres, hc', hcn] using hstep.1 k
            · simpa [evalM0, hres, hc', hcn] using hstep.2
            · intro v hv; exact hq v (by simpa [evalM0, hres, hc', hcn] using hv)
          · have hc0 : c = 0 := Classical.not_not.mp hcn
            rcases h_else s0 c hp hc hc0 with ⟨hsafe, hq⟩
            have hstep := execOp_safe_no_trap_no_stuck f.elseLeaf s1 (by simpa [hres] using hsafe)
            refine ⟨?_, ?_, ?_⟩
            · intro k; simpa [evalM0, hres, hc', hc0] using hstep.1 k
            · simpa [evalM0, hres, hc', hc0] using hstep.2
            · intro v hv; exact hq v (by simpa [evalM0, hres, hc', hc0] using hv)

/-- Semantic manifest validator matching C `vir_validate_manifest` in `src/verify/vir.c`. -/
def obMatches (ex em : Obligation) : Bool :=
  ex.oid == em.oid &&
  ex.opTag == em.opTag &&
  ex.pathCond == em.pathCond &&
  ex.predText == em.predText &&
  em.assumptionsApproved &&
  em.discharged

def validateManifest (expected emitted : List Obligation) : Bool :=
  (expected.length == emitted.length) &&
  expected.all (fun ex => emitted.any (fun em => obMatches ex em))

-- Negative soundness witnesses: omitted, wrong-predicate, wrong-pc, and unapproved-assumption manifests MUST be rejected.
private def exDiv0 : Obligation :=
  { oid := "f:bb0:i0:div0", opTag := "sdiv", pathCond := "true",
    predText := "b != 0", assumptionsApproved := true, discharged := true }

theorem m0_missing_ob_rejected :
    validateManifest [exDiv0] [] = false := by decide

theorem m0_wrong_pred_rejected :
    validateManifest [exDiv0] [{ exDiv0 with predText := "true" }] = false := by decide

theorem m0_wrong_pc_rejected :
    validateManifest [exDiv0] [{ exDiv0 with pathCond := "false" }] = false := by decide

theorem m0_unapproved_assumption_rejected :
    validateManifest [exDiv0] [{ exDiv0 with assumptionsApproved := false }] = false := by decide

private def exEns : Obligation :=
  { oid := "f:bb0:i1:ensures", opTag := "ret", pathCond := "true",
    predText := "ret == 0", assumptionsApproved := true, discharged := true }

theorem m0_duplicate_ob_rejected :
    validateManifest [exDiv0, exEns] [exDiv0, exDiv0] = false := by decide

theorem m0_valid_manifest_accepted :
    validateManifest [exDiv0] [exDiv0] = true := by decide

end WhiskyVir.M0
