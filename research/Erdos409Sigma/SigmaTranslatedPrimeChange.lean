import SigmaTranslatedPrimeTerms
import SigmaTranslatedPrimeCycle

/-! Each phase has the same leading coefficient and the normalized next coefficients differ by the two affine contributions. -/

namespace SigmaTranslatedPrime
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p m k d i j : ℕ} {a q b r f g : ℚ[X]} {A Q : ℕ → ℚ[X]}

lemma change_state (h : Large p a) (v : Large p q)
    (u : 0<a.natDegree) (w : 0<q.natDegree)
    (e : (state a q).natDegree=d+1)
    (s : f+1=(a+1)*phi q) :
    f.leadingCoeff=(state a q).leadingCoeff ∧
      f.coeff d-(state a q).coeff d=(state a q).leadingCoeff*(contribution a+contribution q) := by
  have l := more (g:=f) (by
    rw [natDegree_mul h.first.live v.second.live,h.first.degree,v.second.degree,natDegree_pow]
    omega) s
  have p : f-state a q=a*q+a+q^2+q := by
    rw [eq_sub_of_add_eq s]
    unfold state phi
    ring
  refine ⟨l.2.trans ?_,?_⟩
  · have t : q.natDegree < (q^2).natDegree := by rw [natDegree_pow];omega
    have r : (q+1).natDegree < (q^2).natDegree := by rw [v.first.degree];exact t
    rw [phi,add_assoc (q^2),state,leadingCoeff_mul,leadingCoeff_mul,add_comm (q^2),
      leadingCoeff_add_of_degree_lt (degree_lt_degree r),add_comm a,
      leadingCoeff_add_of_degree_lt (degree_lt_degree (by simpa using u : (1:ℚ[X]).natDegree < a.natDegree))]
  rw [←coeff_sub,p,sum_terms h v u w e]

#print axioms change_state
end
end SigmaTranslatedPrime
