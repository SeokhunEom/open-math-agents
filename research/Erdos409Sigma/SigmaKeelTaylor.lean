import SigmaKeelCenter

/-! An integral translation by z changes the normalized second coefficient of a quintic by exactly five times z. -/

namespace SigmaKeel
noncomputable section
open Polynomial Finset SigmaTide
open scoped Classical
variable {P Q R A B F G I S T : ℤ[X]} {L k j n m d h : ℕ} {t u z w : ℤ}
variable {U V W : Prop} {r s : ℚ}
open SigmaHeavy (Rough)
open SigmaFoam (Trace Segment path path_zero path_succ up)
variable {Y : ℕ → ℕ} {B₀ M a y : ℕ}

lemma center_taylor (d : P.natDegree=5) (z : ℤ) :
    center (taylor z P)=center P+5*z := by
  have b := natDegree_hasseDeriv_le P 4
  have e := eq_X_add_C_of_natDegree_le_one (show (hasseDeriv 4 P).natDegree≤1 by omega)
  have y : (taylor z P).nextCoeff=5*P.leadingCoeff*z+P.nextCoeff := by
    rw [nextCoeff_of_natDegree_pos (by rw [natDegree_taylor,d];decide),natDegree_taylor,
      nextCoeff_of_natDegree_pos (by omega),d,show 5-1=(4:ℕ) by rfl,taylor_coeff,e,
      eval_add,eval_mul,eval_C,eval_X,eval_C,hasseDeriv_coeff,hasseDeriv_coeff,
      leadingCoeff,d]
    norm_num [Nat.choose]
  have g : (P.leadingCoeff:ℚ)≠0 := Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr
    (ne_zero_of_natDegree_gt (show 0< P.natDegree by omega)))
  rw [center,center,leadingCoeff_taylor,y]
  push_cast
  field_simp
  ring

#print axioms center_taylor
end
end SigmaKeel
