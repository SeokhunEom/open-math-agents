import SigmaKeelDrift

/-! The step displacement is bounded by three times any uniform bound on reciprocal slopes of divisors. -/

namespace SigmaKeel
noncomputable section
open Polynomial Finset SigmaTide
open scoped Classical
variable {P Q R A B F G I S T : ℤ[X]} {L k j n m d h : ℕ} {t u z w : ℤ}
variable {U V W : Prop} {r s : ℚ}
open SigmaHeavy (Rough)
open SigmaFoam (Trace Segment path path_zero path_succ up)
variable {Y : ℕ → ℕ} {B₀ M a y : ℕ}

lemma cost_le (a : (L:ℤ)< eval t A) (q : (L:ℤ)< eval t Q)
    (p : R=1 ∨ (L:ℤ)< eval t R) (v : 1<(input A Q R).natDegree)
    (g : 0≤ r) (b : ∀ P : ℤ[X],P∣input A Q R → |change P|≤ r) :
    |center (output A Q R)-center (input A Q R)|≤3*r := by
  have i := b _ SigmaTide.left
  have j := b _ SigmaTide.mid
  have m : |extra Q R|≤ r := by
    unfold extra
    split
    · rwa [abs_zero]
    exact b _ SigmaTide.last
  rw [center_step a q p v]
  rw [abs_le] at i j m ⊢
  constructor <;> linarith

lemma change_le (P : ℤ[X]) : |change P|≤1 := by
  unfold change
  split
  next d =>
    have j := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0< P.natDegree by omega))
    have v : 1≤|(P.leadingCoeff:ℚ)| := by
      rw [←Int.cast_abs]
      exact_mod_cast (show 1≤|P.leadingCoeff| by have := abs_pos.mpr j;omega)
    rw [abs_div,abs_one]
    exact (div_le_iff₀ (zero_lt_one.trans_le v)).mpr (by rwa [one_mul])
  simp

#print axioms cost_le
#print axioms change_le
end
end SigmaKeel
