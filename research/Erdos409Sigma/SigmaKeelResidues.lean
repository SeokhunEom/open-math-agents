import SigmaKeelShift

/-! An integer progression of nonzero step s hits a multiple of the modulus one plus its absolute step. -/

namespace SigmaKeel
noncomputable section
open Polynomial Finset SigmaTide
open scoped Classical
variable {P Q R A B F G I S T : ℤ[X]} {L k j n m d h : ℕ} {t u z w : ℤ}
variable {U V W : Prop} {r s : ℚ}
open SigmaHeavy (Rough)
open SigmaFoam (Trace Segment path path_zero path_succ up)
variable {Y : ℕ → ℕ} {B₀ M a y : ℕ}

lemma positive_step (t : ℤ) (v : 0< z) :
    ∃ k : ℕ,(k:ℤ)≤ z ∧ z+1∣t+(k:ℤ)*z := by
  have q := Int.emod_nonneg t (show z+1≠0 by omega)
  have h := Int.emod_lt_of_pos t (show 0< z+1 by omega)
  refine ⟨(t%(z+1)).toNat,by omega,?_⟩
  rw [Int.toNat_of_nonneg q]
  refine ⟨t/(z+1)+t%(z+1),?_⟩
  linarith only [Int.emod_add_mul_ediv t (z+1)]

theorem residue (t : ℤ) (v : z≠0) : ∃ k : ℕ,(k:ℤ)≤|z| ∧ |z|+1∣t+(k:ℤ)*z := by
  rcases lt_or_gt_of_ne v with e|e
  · obtain ⟨k,h,b⟩ := positive_step (-t) (neg_pos.mpr e)
    rw [abs_of_neg e]
    refine ⟨k,h,?_⟩
    rw [mul_neg,←neg_add] at b
    exact (dvd_neg.mp b)
  rw [abs_of_pos e]
  exact positive_step t e

#print axioms positive_step
#print axioms residue
end
end SigmaKeel
