/-
  WhiskyProof.Arith — Reusable integer arithmetic, range, and kernel-checked
  BitVec <-> Nat/Int bridge lemmas (zero `ofReduceBool`, zero `sorry`).
-/
namespace WhiskyProof.Arith

theorem add_bounds_ok (lo hi x y : Int)
    (h1 : lo ≤ x + y) (h2 : x + y ≤ hi) : lo ≤ x + y ∧ x + y ≤ hi :=
  ⟨h1, h2⟩

theorem sub_bounds_ok (lo hi x y : Int)
    (h1 : lo ≤ x - y) (h2 : x - y ≤ hi) : lo ≤ x - y ∧ x - y ≤ hi :=
  ⟨h1, h2⟩

theorem mul_le_mul_nonneg (a b c d : Nat) (h1 : a ≤ c) (h2 : b ≤ d) :
    a * b ≤ c * d :=
  Nat.mul_le_mul h1 h2

theorem mul_bounds_ok (a b maxA maxB limit : Nat)
    (ha : a ≤ maxA) (hb : b ≤ maxB) (hlim : maxA * maxB ≤ limit) :
    a * b ≤ limit :=
  Nat.le_trans (Nat.mul_le_mul ha hb) hlim

theorem div_le_self_nonneg (a d : Nat) : a / d ≤ a :=
  Nat.div_le_self a d

theorem sdiv_bounds_pos (a d : Int) (ha : 0 ≤ a) (hd : 0 < d) :
    0 ≤ a.tdiv d ∧ a.tdiv d ≤ a := by
  have hnat : a.tdiv d = Int.ofNat (a.toNat / d.toNat) := by
    have ea : a = Int.ofNat a.toNat := (Int.toNat_of_nonneg ha).symm
    have ed : d = Int.ofNat d.toNat := (Int.toNat_of_nonneg (Int.le_of_lt hd)).symm
    rw [ea, ed]
    rfl
  rw [hnat]
  refine ⟨Int.natCast_nonneg _, ?_⟩
  have hle : a.toNat / d.toNat ≤ a.toNat := Nat.div_le_self a.toNat d.toNat
  have hle_i : Int.ofNat (a.toNat / d.toNat) ≤ (a.toNat : Int) := Int.ofNat_le.mpr hle
  rwa [Int.toNat_of_nonneg ha] at hle_i

theorem sdiv_srem_ident (a d : Int) :
    d * a.tdiv d + a.tmod d = a :=
  Int.mul_tdiv_add_tmod a d

theorem midpoint_bounds (lo hi : Nat) (hlt : lo < hi) :
    lo ≤ lo + (hi - lo) / 2 ∧ lo + (hi - lo) / 2 < hi := by
  omega

theorem mod_range (x m : Nat) (hm : 0 < m) : x % m < m :=
  Nat.mod_lt x hm

theorem pow2_mask_lt (x : Nat) (k : Nat) : x &&& (2 ^ k - 1) < 2 ^ k := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt x hpos

/-! ## Kernel-checked BitVec <-> Nat/Int bridge lemmas (zero `bv_decide` / `ofReduceBool`) -/

theorem bv64_mul_le_bound (a b : BitVec 64)
    (ha : a.toNat ≤ 1000) (hb : b.toNat ≤ 1000) :
    (a * b).toNat ≤ 1000000 := by
  rw [BitVec.toNat_mul]
  have hm : a.toNat * b.toNat ≤ 1000000 := Nat.mul_le_mul ha hb
  have hmod : a.toNat * b.toNat % 2 ^ 64 = a.toNat * b.toNat :=
    Nat.mod_eq_of_lt (by omega)
  omega

theorem bv64_mul_no_ovf (a b : BitVec 64) (maxA maxB : Nat)
    (ha : a.toNat ≤ maxA) (hb : b.toNat ≤ maxB)
    (hlim : maxA * maxB < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul ha hb) hlim)

theorem bv32_add_no_ovf (a b : BitVec 32)
    (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt h

theorem bv32_sdiv_bounds (a d : BitVec 32)
    (ha : 0 ≤ a.toInt) (hd : 0 < d.toInt) :
    0 ≤ (a.sdiv d).toInt ∧ (a.sdiv d).toInt ≤ a.toInt := by
  have ha_lt : a.toInt < 2 ^ 31 := a.toInt_lt
  have hd_lt : d.toInt < 2 ^ 31 := d.toInt_lt
  have hdiv : 0 ≤ a.toInt.tdiv d.toInt ∧ a.toInt.tdiv d.toInt ≤ a.toInt :=
    sdiv_bounds_pos a.toInt d.toInt ha hd
  have hne : ¬(a.toInt = -(2 ^ 31) ∧ d.toInt = -1) := by omega
  have heq : (a.sdiv d).toInt = a.toInt.tdiv d.toInt := by
    have hmsb_a : a.msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt]
      have hti := BitVec.toInt_eq_toNat_cond a
      omega
    have hmsb_d : d.msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt]
      have hti := BitVec.toInt_eq_toNat_cond d
      omega
    rw [BitVec.toInt_sdiv]
    have hwrap : (a.toInt.tdiv d.toInt).bmod (2 ^ 32) = a.toInt.tdiv d.toInt := by
      unfold Int.bmod
      dsimp only
      have hmod : (a.toInt.tdiv d.toInt) % ↑(2 ^ 32 : Nat) = a.toInt.tdiv d.toInt :=
        Int.emod_eq_of_lt hdiv.1 (by omega)
      rw [hmod]
      split <;> omega
    exact hwrap
  rw [heq]
  exact hdiv

theorem bv64_mask_pow2_lt (x : BitVec 64) (cap : BitVec 64)
    (hcap : 0 < cap.toNat) :
    (x &&& (cap - 1)).toNat < cap.toNat := by
  have hsub : (cap - 1).toNat = cap.toNat - 1 := by
    rw [BitVec.toNat_sub]
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    have hlt : cap.toNat < 2 ^ 64 := cap.isLt
    omega
  rw [BitVec.toNat_and, hsub]
  have hle : x.toNat &&& (cap.toNat - 1) ≤ cap.toNat - 1 := Nat.and_le_right
  omega

end WhiskyProof.Arith
