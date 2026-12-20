import SigmaKeelCombine

/-! Adding one increases the leading coefficient by a controlled ratio, strictly for a constant. -/

namespace SigmaKeel
noncomputable section
open Polynomial Finset SigmaTide
open scoped Classical
variable {P Q R A B F G I S T : ℤ[X]} {L k j n m d h : ℕ} {t u z w : ℤ}
variable {U V W : Prop} {r s : ℚ}

lemma add_unit (v : (L:ℤ)< eval t P) : Gain L 1 P (P+1) (0< P.natDegree) := by
  by_cases d : P.natDegree=0
  · obtain ⟨a,rfl⟩ := natDegree_eq_zero.mp d
    rw [eval_C] at v
    have h : 0< a := by omega
    have r : (L:ℚ)< a := by exact_mod_cast v
    have w : (0:ℚ)< a := by exact_mod_cast h
    have j : 1<((a:ℚ)+1)/a := (lt_div_iff₀ w).mpr (by linarith)
    rw [←C_1,←map_add]
    refine ⟨C_ne_zero.mpr h.ne',C_ne_zero.mpr (by omega),by simp,((a:ℚ)+1)/a,
      ⟨j.le,?_⟩,?_,fun e => (j.ne' e).elim⟩
    · rw [div_mul_eq_mul_div,div_le_iff₀ w,Nat.cast_one]
      nlinarith only [r]
    rw [leadingCoeff_C,leadingCoeff_C,Int.cast_add,Int.cast_one,mul_div_cancel₀ _ w.ne']
  have e : (1:ℤ[X]).natDegree< P.natDegree := by rw [natDegree_one];omega
  have b := natDegree_add_eq_left_of_natDegree_lt e
  refine ⟨ne_zero_of_natDegree_gt e,ne_zero_of_natDegree_gt (b.symm ▸ e :
    (1:ℤ[X]).natDegree<(P+1).natDegree),b,1,⟨le_rfl,?_⟩,?_,fun _ => Nat.pos_of_ne_zero d⟩
  · simp
  rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree e),mul_one]

lemma Gain.minus (a : Gain L k P Q U) (d : 0< P.natDegree) : Gain L k P (Q-1) U := by
  have e : (1:ℤ[X]).natDegree< Q.natDegree := by rw [natDegree_one,a.degree];exact d
  have b := natDegree_sub_eq_left_of_natDegree_lt e
  refine ⟨a.start,ne_zero_of_natDegree_gt (show 0<(Q-1).natDegree by rw [b,a.degree];exact d),
    b.trans a.degree,?_⟩
  rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree e)]
  exact a.ratio

#print axioms add_unit
#print axioms Gain.minus
end
end SigmaKeel
