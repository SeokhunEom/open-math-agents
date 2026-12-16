import SigmaTranslatedPrimeStep

/-! Translation by one adds the degree times the leading coefficient in the next slot. -/

namespace SigmaTranslatedPrime
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p m k d i j : ℕ} {a q b r f g : ℚ[X]} {A Q : ℕ → ℚ[X]}

lemma translated (s : f.natDegree=d+1) :
    (taylor 1 f).coeff d - f.coeff d = (d+1:ℕ)*f.leadingCoeff := by
  have h : (hasseDeriv d f).natDegree ≤ 1 := by
    rw [natDegree_hasseDeriv,s]
    omega
  rw [taylor_coeff]
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one h]
  simp only [eval_add,eval_mul,eval_C,eval_X,mul_one,hasseDeriv_coeff,
    zero_add,Nat.choose_self,Nat.cast_one,one_mul,add_sub_cancel_right,leadingCoeff,s]
  rw [Nat.add_comm 1 d,Nat.choose_succ_self_right]

lemma more (h : 0 < f.natDegree) (t : g+1=f) :
    g.natDegree=f.natDegree ∧ g.leadingCoeff=f.leadingCoeff := by
  have v : 0 < g.natDegree := by
    by_contra! k
    obtain ⟨x,b⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero k)
    rw [←t,←b,←map_one C,←map_add,natDegree_C] at h
    omega
  have w : (1:ℚ[X]).natDegree < g.natDegree := by simpa using v
  rw [←t]
  exact ⟨(natDegree_add_eq_left_of_natDegree_lt w).symm,by
    rw [add_comm,leadingCoeff_add_of_degree_lt (degree_lt_degree w)]⟩

#print axioms translated
#print axioms more
end
end SigmaTranslatedPrime
