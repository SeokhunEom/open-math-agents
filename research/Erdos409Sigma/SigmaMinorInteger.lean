import SigmaCoarseSelection

/-! A nonzero integer has p-adic norm at least the reciprocal of its size. -/

namespace SigmaMinor
noncomputable section
open Filter Finset Module Matrix SigmaProbes SigmaCoarse
open scoped Classical Matrix
variable {p m n k B : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
variable {x y a : I → ℚ} {M : Matrix I I ℚ} {H : Matrix I I ℤ}

theorem lower {z : ℤ} (h : z≠0) :
    ((z.natAbs:ℚ))⁻¹ ≤ padicNorm p z := by
  have e : (z:ℚ)≠0 := Int.cast_ne_zero.mpr h
  have w : padicNorm p z=((p:ℚ)^padicValInt p z)⁻¹ := by
    rw [padicNorm.eq_zpow_of_nonzero e,padicValRat.of_int,_root_.zpow_neg,_root_.zpow_natCast]
  rw [w]
  have v : (p^(padicValInt p z):ℕ) ∣ z.natAbs := pow_padicValNat_dvd
  have k : 0< z.natAbs := Int.natAbs_pos.mpr h
  apply (inv_le_inv₀ (by positivity) (positive p _)).mpr
  exact_mod_cast Nat.le_of_dvd k v

#print axioms lower
end
end SigmaMinor
