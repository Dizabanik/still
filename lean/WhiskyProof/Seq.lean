/-
  WhiskyProof.Seq — Reusable mathematical sequence lemmas: push/snoc prefix
  preservation, pop roundtrip, slice/take/drop, update frame, and concat.
  Zero `sorry`, standard 3 axioms only.
-/
namespace WhiskyProof.Seq

def seqPush {α : Type} (s : List α) (x : α) : List α := s ++ [x]

def seqPop {α : Type} (s : List α) : Option (List α × α) :=
  match s.reverse with
  | [] => none
  | x :: rev => some (rev.reverse, x)

def seqUpdate {α : Type} (s : List α) (i : Nat) (v : α) : List α :=
  s.set i v

theorem push_len {α : Type} (s : List α) (x : α) :
    (seqPush s x).length = s.length + 1 := by
  simp [seqPush]

theorem push_preserves_prefix {α : Type} (s : List α) (x : α) (i : Nat) (hi : i < s.length) :
    (seqPush s x)[i]'(by simp [seqPush]; omega) = s[i] := by
  simp [seqPush, List.getElem_append_left hi]

theorem push_last {α : Type} (s : List α) (x : α) :
    (seqPush s x)[s.length]'(by simp [seqPush]) = x := by
  simp [seqPush]

theorem push_take_eq {α : Type} (s : List α) (x : α) :
    (seqPush s x).take s.length = s := by
  simp [seqPush]

theorem push_pop_roundtrip {α : Type} (s : List α) (x : α) :
    seqPop (seqPush s x) = some (s, x) := by
  simp [seqPop, seqPush]

theorem update_same {α : Type} (s : List α) (i : Nat) (v : α) (hi : i < s.length) :
    (seqUpdate s i v)[i]'(by simpa [seqUpdate] using hi) = v := by
  simp [seqUpdate]

theorem update_other {α : Type} (s : List α) (i j : Nat) (v : α)
    (hj : j < s.length) (hne : i ≠ j) :
    (seqUpdate s i v)[j]'(by simpa [seqUpdate] using hj) = s[j] := by
  simp [seqUpdate, List.getElem_set_ne hne]

theorem append_assoc {α : Type} (a b c : List α) :
    (a ++ b) ++ c = a ++ (b ++ c) :=
  List.append_assoc a b c

theorem take_append_drop {α : Type} (s : List α) (k : Nat) :
    s.take k ++ s.drop k = s :=
  List.take_append_drop k s

end WhiskyProof.Seq
