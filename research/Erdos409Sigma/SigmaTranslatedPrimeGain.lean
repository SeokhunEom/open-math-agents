import SigmaTranslatedPrimeTaylor
import SigmaTranslatedPrimeLeading

/-! For any transition the state degree stays fixed and the absolute leading coefficient is nondecreasing. Equality excludes both constant coordinates. -/

namespace SigmaTranslatedPrime
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p m k d i j : ℕ} {a q b r f g : ℚ[X]} {A Q : ℕ → ℚ[X]}

def state (a q : ℚ[X]) := a*q^2

lemma degree (h : Large p a) (v : Large p q) :
    (state a q).natDegree=a.natDegree+2*q.natDegree := by
  rw [state,natDegree_mul h.nonzero (pow_ne_zero _ v.nonzero),natDegree_pow]

lemma gain (h : Large p a) (v : Large p q)
    (t : 0 < (state a q).natDegree) (s : f+1=(a+1)*phi q) :
    f.natDegree=(state a q).natDegree ∧
    |(state a q).leadingCoeff| ≤ |f.leadingCoeff| ∧
    (|f.leadingCoeff|=|(state a q).leadingCoeff| →
      0<a.natDegree ∧ 0<q.natDegree) := by
  have e := more (f:=(a+1)*phi q) (g:=f) (by
    rw [natDegree_mul h.first.live v.second.live,h.first.degree,v.second.degree,natDegree_pow]
    rwa [← degree h v]) s
  refine ⟨e.1.trans ?_,?_⟩
  · rw [natDegree_mul h.first.live v.second.live,h.first.degree,v.second.degree,natDegree_pow,degree h v]
  rw [e.2,state,leadingCoeff_mul,leadingCoeff_mul,abs_mul,abs_mul]
  refine ⟨mul_le_mul h.first.weak v.second.weak (abs_nonneg _) (abs_nonneg _),fun z => ?_⟩
  have y := abs_pos.mpr (leadingCoeff_ne_zero.mpr h.nonzero)
  have u := abs_pos.mpr (leadingCoeff_ne_zero.mpr (pow_ne_zero 2 v.nonzero))
  constructor
  · by_contra! t
    exact z.not_gt ((mul_lt_mul_of_pos_right (h.first.strict (by omega)) u).trans_le
      (mul_le_mul_of_nonneg_left v.second.weak (abs_nonneg _)))
  by_contra! t
  have g := v.second.strict (by rw [natDegree_pow];omega)
  exact z.not_gt ((mul_lt_mul_of_pos_left g y).trans_le
    (mul_le_mul_of_nonneg_right h.first.weak (abs_nonneg _)))

#print axioms degree
#print axioms gain
end
end SigmaTranslatedPrime
