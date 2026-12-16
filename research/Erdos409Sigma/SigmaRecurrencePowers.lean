import SigmaRecurrenceDivisibility

/-! A short relation on each tested stride forces the minimal recurrence polynomial to divide a fixed power of a difference polynomial. -/

namespace SigmaRecurrence
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}

open IntermediateField in
lemma power_degree (h : f ≠ 0) (v : f.natDegree ≤ d) (t : aeval z f=0) (k : ℕ) :
    ∃ g : ℚ[X],g ≠ 0 ∧ g.natDegree ≤ d ∧ aeval (z^k) g=0 := by
  have a : IsIntegral ℚ z := IsAlgebraic.isIntegral ⟨f,h,t⟩
  let B := IntermediateField.adjoin ℚ ({z} : Set ℂ)
  let _ : FiniteDimensional ℚ B := IntermediateField.adjoin.finiteDimensional a
  let w : B := ⟨z^k,pow_mem (mem_adjoin_simple_self ℚ z) _⟩
  refine ⟨minpoly ℚ w,minpoly.ne_zero (Algebra.IsIntegral.isIntegral _),?_,?_⟩
  · exact (minpoly.natDegree_le w).trans ((IntermediateField.adjoin.finrank a).le.trans
      ((natDegree_le_of_dvd (minpoly.dvd ℚ z t) h).trans v))
  change aeval (B.val w) _ = _
  rw [aeval_algHom_apply,minpoly.aeval,map_zero]

def stride (P : ℤ[X]) (s : ℕ) : ℚ[X] := (P.map (algebraMap ℤ ℚ)).comp (X^s)

theorem multiple (h : f≠0) (v : f.natDegree ≤ d)
    (g : ∀ i : ℕ,0 < i → i ≤ tests d → ∃ P : ℤ[X],Short P ∧ f ∣ stride P i) :
    f ∣ factor d ^ d := by
  apply divides h v
  intro z t i p q
  obtain ⟨P,u,w⟩ := g i p q
  refine ⟨power_degree h v t i,P,u,?_⟩
  have c : aeval z (stride P i)=0 := by
    obtain ⟨x,e⟩ := w
    rw [e,map_mul,t,zero_mul]
  rwa [stride,aeval_comp,aeval_X_pow,aeval_map_algebraMap] at c

#print axioms power_degree
#print axioms multiple
end
end SigmaRecurrence
