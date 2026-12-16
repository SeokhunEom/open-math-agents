import SigmaTranslatedPrimeContribution

/-! Adding one to the cofactor and replacing the base square by its cyclotomic sum preserve degrees and increase absolute leading coefficients exactly in degree zero. -/

namespace SigmaTranslatedPrime
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p m k d i j : ℕ} {a q b r f g : ℚ[X]} {A Q : ℕ → ℚ[X]}

def phi (q : ℚ[X]) := q^2+q+1

structure Gains (f g : ℚ[X]) : Prop where
  live : g ≠ 0
  degree : g.natDegree=f.natDegree
  weak : |f.leadingCoeff| ≤ |g.leadingCoeff|
  strict : f.natDegree=0 → |f.leadingCoeff| < |g.leadingCoeff|

lemma Gains.of_degree (h : g.natDegree < f.natDegree) : Gains f (f+g) := by
  have e : (f+g).leadingCoeff=f.leadingCoeff :=
    by rw [add_comm,leadingCoeff_add_of_degree_lt (degree_lt_degree h)]
  exact ⟨leadingCoeff_ne_zero.mp (e ▸ leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega))),
    natDegree_add_eq_left_of_natDegree_lt h,by rw [e],fun a => by omega⟩

lemma Large.first (v : Large p a) : Gains a (a+1) := by
  by_cases h : a.natDegree=0
  · obtain ⟨x,rfl⟩ := natDegree_eq_zero.mp h
    have g := v.positive
    rw [eval_C] at g
    rw [←map_one C,←map_add]
    refine ⟨C_ne_zero.mpr (by linarith),by simp,?_,fun _ => ?_⟩ <;>
      rw [leadingCoeff_C,leadingCoeff_C,abs_of_pos (by linarith),abs_of_pos (by linarith)] <;> linarith
  exact Gains.of_degree (by rw [natDegree_one];omega)

lemma Large.second (v : Large p q) : Gains (q^2) (phi q) := by
  unfold phi
  by_cases h : q.natDegree=0
  · obtain ⟨x,rfl⟩ := natDegree_eq_zero.mp h
    have g := v.positive
    rw [eval_C] at g
    rw [←map_pow,←map_add,←map_one C,←map_add]
    have w : 0 < x^2 := by positivity
    refine ⟨C_ne_zero.mpr (by linarith),by simp,?_,fun _ => ?_⟩ <;>
      rw [leadingCoeff_C,leadingCoeff_C,abs_of_pos w,abs_of_pos (by linarith)] <;> linarith
  rw [add_assoc]
  apply Gains.of_degree
  rw [natDegree_pow,v.first.degree]
  omega

#print axioms Gains.of_degree
#print axioms Large.first
#print axioms Large.second
end
end SigmaTranslatedPrime
