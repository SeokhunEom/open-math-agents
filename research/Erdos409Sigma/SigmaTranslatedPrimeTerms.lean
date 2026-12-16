import SigmaTranslatedPrimeGain

/-! Only linear coordinates enter the term of degree one below the state. -/

namespace SigmaTranslatedPrime
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p m k d i j : ℕ} {a q b r f g : ℚ[X]} {A Q : ℕ → ℚ[X]}

lemma sum_terms (h : Large p a) (v : Large p q)
    (u : 0<a.natDegree) (w : 0<q.natDegree)
    (e : (state a q).natDegree=d+1) :
    (a*q+a+q^2+q).coeff d=(state a q).leadingCoeff*(contribution a+contribution q) := by
  rw [degree h v] at e
  rw [coeff_add,coeff_add,coeff_add,coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < d),
    coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < d),state,leadingCoeff_mul,
    leadingCoeff_pow,add_zero,add_zero,mul_add]
  have r : (a*q).coeff d=a.leadingCoeff*q.leadingCoeff^2*contribution q := by
    unfold contribution
    have b := natDegree_mul h.nonzero v.nonzero
    split
    next z =>
      rw [show d=(a*q).natDegree by omega,←leadingCoeff,leadingCoeff_mul]
      have t := leadingCoeff_ne_zero.mpr v.nonzero
      field_simp
    rw [coeff_eq_zero_of_natDegree_lt (by omega : (a*q).natDegree < d),mul_zero]
  have s : (q^2).coeff d=a.leadingCoeff*q.leadingCoeff^2*contribution a := by
    unfold contribution
    have b := natDegree_pow q 2
    split
    next z =>
      rw [show d=(q^2).natDegree by omega,←leadingCoeff,leadingCoeff_pow]
      have t := leadingCoeff_ne_zero.mpr h.nonzero
      field_simp
    rw [coeff_eq_zero_of_natDegree_lt (by omega : (q^2).natDegree < d),mul_zero]
  rw [r,s,add_comm]

#print axioms sum_terms
end
end SigmaTranslatedPrime
