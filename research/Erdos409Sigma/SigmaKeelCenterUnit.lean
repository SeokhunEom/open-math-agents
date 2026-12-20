import SigmaKeelTaylor

/-! Only linear factors contribute a change under the addition of one. -/

namespace SigmaKeel
noncomputable section
open Polynomial Finset SigmaTide
open scoped Classical
variable {P Q R A B F G I S T : ℤ[X]} {L k j n m d h : ℕ} {t u z w : ℤ}
variable {U V W : Prop} {r s : ℚ}
open SigmaHeavy (Rough)
open SigmaFoam (Trace Segment path path_zero path_succ up)
variable {Y : ℕ → ℕ} {B₀ M a y : ℕ}

lemma center_add (P : ℤ[X]) : center (P+1)=center P+change P := by
  by_cases d : P.natDegree=0
  · have e : (P+1).natDegree=0 := Nat.eq_zero_of_le_zero
      ((natDegree_add_le ..).trans (by rw [d,natDegree_one];decide))
    rw [center_zero d,center_zero e,change,ite_eq_right (by omega),add_zero]
  have h : (1:ℤ[X]).natDegree< P.natDegree := by rw [natDegree_one];omega
  have b := natDegree_add_eq_left_of_natDegree_lt h
  rw [center,center,change,leadingCoeff_add_of_degree_lt' (degree_lt_degree h),
    nextCoeff_of_natDegree_pos (by omega),nextCoeff_of_natDegree_pos (by omega),
    b,coeff_add,coeff_one]
  split_ifs <;> first | omega | (push_cast;ring)

lemma center_sub (h : 1< P.natDegree) : center (P-1)=center P := by
  have q : (1:ℤ[X]).natDegree< P.natDegree := by rw [natDegree_one];omega
  have b := natDegree_sub_eq_left_of_natDegree_lt q
  rw [center,center,leadingCoeff_sub_of_degree_lt (degree_lt_degree q),
    nextCoeff_of_natDegree_pos (by omega),nextCoeff_of_natDegree_pos (by omega),
    b,coeff_sub,coeff_one,ite_eq_right (by omega),sub_zero]

#print axioms center_add
#print axioms center_sub
end
end SigmaKeel
