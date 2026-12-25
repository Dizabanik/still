/-
  WhiskyProof.Version — API-versioned lemma metadata and SemVer compatibility.
  Exported lemmas are versioned like public APIs; incompatible major bumps or
  contract weakening are rejected.
  Zero `sorry`, standard 3 axioms only.
-/
namespace WhiskyProof.Version

structure LemmaVersion where
  major : Nat
  minor : Nat
  patch : Nat
deriving DecidableEq, Repr

/-- Compatibility law: identical major version, provided >= required. -/
def isCompatible (required provided : LemmaVersion) : Bool :=
  required.major == provided.major &&
  (provided.minor > required.minor ||
   (provided.minor == required.minor && provided.patch >= required.patch))

structure LemmaEntry where
  name : String
  module : String
  version : LemmaVersion
  sigTag : String
deriving DecidableEq, Repr

def registryNamesUnique (entries : List LemmaEntry) : Bool :=
  (entries.map (·.name)).Nodup

theorem compat_refl (v : LemmaVersion) : isCompatible v v = true := by
  simp [isCompatible]

theorem compat_trans (a b c : LemmaVersion)
    (hab : isCompatible a b = true) (hbc : isCompatible b c = true) :
    isCompatible a c = true := by
  simp only [isCompatible, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
             decide_eq_true_eq] at hab hbc ⊢
  rcases hab with ⟨hm1, h1⟩
  rcases hbc with ⟨hm2, h2⟩
  refine ⟨hm1.trans hm2, ?_⟩
  omega

theorem major_bump_incompatible :
    isCompatible { major := 1, minor := 0, patch := 0 }
                 { major := 2, minor := 0, patch := 0 } = false := by
  decide

theorem minor_bump_compatible :
    isCompatible { major := 1, minor := 2, patch := 0 }
                 { major := 1, minor := 3, patch := 0 } = true := by
  decide

theorem minor_downgrade_incompatible :
    isCompatible { major := 1, minor := 3, patch := 0 }
                 { major := 1, minor := 2, patch := 9 } = false := by
  decide

def v100 : LemmaVersion := { major := 1, minor := 0, patch := 0 }

def coreRegistry : List LemmaEntry :=
  [ { name := "add_bounds_ok", module := "WhiskyProof.Arith", version := v100, sigTag := "i-add-bounds" }
  , { name := "sub_bounds_ok", module := "WhiskyProof.Arith", version := v100, sigTag := "i-sub-bounds" }
  , { name := "mul_le_mul_nonneg", module := "WhiskyProof.Arith", version := v100, sigTag := "n-mul-mono" }
  , { name := "div_le_self_nonneg", module := "WhiskyProof.Arith", version := v100, sigTag := "n-div-le" }
  , { name := "sdiv_bounds_pos", module := "WhiskyProof.Arith", version := v100, sigTag := "i-sdiv-pos" }
  , { name := "sdiv_srem_ident", module := "WhiskyProof.Arith", version := v100, sigTag := "i-sdiv-srem" }
  , { name := "midpoint_bounds", module := "WhiskyProof.Arith", version := v100, sigTag := "n-mid-bounds" }
  , { name := "bv64_mul_le_bound", module := "WhiskyProof.Arith", version := v100, sigTag := "bv64-mul-le" }
  , { name := "bv32_sdiv_bounds", module := "WhiskyProof.Arith", version := v100, sigTag := "bv32-sdiv-bounds" }
  , { name := "strong_ind_nat", module := "WhiskyProof.Induction", version := v100, sigTag := "nat-strong-ind" }
  , { name := "lex_pair_wf", module := "WhiskyProof.Induction", version := v100, sigTag := "lex-pair-wf" }
  , { name := "unique_owner_conserved", module := "WhiskyProof.Ownership", version := v100, sigTag := "own-conserved" }
  , { name := "push_preserves_prefix", module := "WhiskyProof.Seq", version := v100, sigTag := "seq-push-prefix" }
  , { name := "update_other", module := "WhiskyProof.Seq", version := v100, sigTag := "seq-upd-frame" }
  , { name := "set_get_other", module := "WhiskyProof.Map", version := v100, sigTag := "map-set-frame" }
  , { name := "map_ext", module := "WhiskyProof.Map", version := v100, sigTag := "map-ext" }
  , { name := "insertionSort_sorted_and_perm", module := "WhiskyProof.OrderPerm", version := v100, sigTag := "sort-perm" }
  , { name := "sum_snoc", module := "WhiskyProof.FoldsSums", version := v100, sigTag := "sum-step" }
  , { name := "sum_perm_eq", module := "WhiskyProof.FoldsSums", version := v100, sigTag := "sum-perm" }
  , { name := "sum_bound_le", module := "WhiskyProof.FoldsSums", version := v100, sigTag := "sum-bound" }
  ]

theorem coreRegistry_unique : registryNamesUnique coreRegistry = true := by
  decide

end WhiskyProof.Version
