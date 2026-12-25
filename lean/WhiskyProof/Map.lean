/-
  WhiskyProof.Map — Finite maps and finite sets with unrelated-key frame
  preservation and extensionality.
  Zero `sorry`, standard 3 axioms only.
-/
namespace WhiskyProof.Map

abbrev FinMap (κ β : Type) := κ → Option β

def mapEmpty {κ β : Type} : FinMap κ β := fun _ => none

def mapGet {κ β : Type} (m : FinMap κ β) (k : κ) : Option β := m k

def mapSet {κ β : Type} [DecidableEq κ] (m : FinMap κ β) (k : κ) (v : β) : FinMap κ β :=
  fun q => if q = k then some v else m q

def mapRemove {κ β : Type} [DecidableEq κ] (m : FinMap κ β) (k : κ) : FinMap κ β :=
  fun q => if q = k then none else m q

theorem set_get_same {κ β : Type} [DecidableEq κ] (m : FinMap κ β) (k : κ) (v : β) :
    mapGet (mapSet m k v) k = some v := by
  simp [mapGet, mapSet]

theorem set_get_other {κ β : Type} [DecidableEq κ] (m : FinMap κ β) (k q : κ) (v : β)
    (hne : q ≠ k) :
    mapGet (mapSet m k v) q = mapGet m q := by
  simp [mapGet, mapSet, hne]

theorem set_overwrite {κ β : Type} [DecidableEq κ] (m : FinMap κ β) (k : κ) (v1 v2 : β) :
    mapSet (mapSet m k v1) k v2 = mapSet m k v2 := by
  funext q
  by_cases h : q = k <;> simp [mapSet, h]

theorem remove_get_same {κ β : Type} [DecidableEq κ] (m : FinMap κ β) (k : κ) :
    mapGet (mapRemove m k) k = none := by
  simp [mapGet, mapRemove]

theorem remove_get_other {κ β : Type} [DecidableEq κ] (m : FinMap κ β) (k q : κ)
    (hne : q ≠ k) :
    mapGet (mapRemove m k) q = mapGet m q := by
  simp [mapGet, mapRemove, hne]

theorem map_ext {κ β : Type} {m1 m2 : FinMap κ β}
    (h : ∀ k, mapGet m1 k = mapGet m2 k) : m1 = m2 := by
  funext k
  exact h k

/-! ## Finite sets built directly on `FinMap κ Unit` -/

abbrev FinSet (κ : Type) := κ → Bool

def setEmpty {κ : Type} : FinSet κ := fun _ => false

def setInsert {κ : Type} [DecidableEq κ] (s : FinSet κ) (k : κ) : FinSet κ :=
  fun q => if q = k then true else s q

def setRemove {κ : Type} [DecidableEq κ] (s : FinSet κ) (k : κ) : FinSet κ :=
  fun q => if q = k then false else s q

theorem insert_contains_same {κ : Type} [DecidableEq κ] (s : FinSet κ) (k : κ) :
    setInsert s k k = true := by
  simp [setInsert]

theorem insert_contains_other {κ : Type} [DecidableEq κ] (s : FinSet κ) (k q : κ)
    (hne : q ≠ k) :
    setInsert s k q = s q := by
  simp [setInsert, hne]

theorem remove_contains_same {κ : Type} [DecidableEq κ] (s : FinSet κ) (k : κ) :
    setRemove s k k = false := by
  simp [setRemove]

theorem remove_contains_other {κ : Type} [DecidableEq κ] (s : FinSet κ) (k q : κ)
    (hne : q ≠ k) :
    setRemove s k q = s q := by
  simp [setRemove, hne]

end WhiskyProof.Map
