import SigmaTwinCoefficients

/-! Read two consecutive contacts as a polynomial step and recover a quadratic from its leading coefficient and contact. -/

namespace SigmaTwin
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaTurning (Before nextVal state)
open SigmaDyadic (Edge Transfer)
variable {P Q T : ℚ[X]} {m n v w x : ℚ} {q r a b s t : ℤ}

lemma Contacts.step (p : Contacts P Q m w) (g : Contacts Q T n x) :
    Step (P.coeff 2) (Q.coeff 2) m w x := by
  refine ⟨p.lead,?_,?_⟩
  · rw [←p.nextLin,←g.lin];ring
  rw [←p.nextCst,←g.cst];ring

lemma posD (w : ℚ) : D w ≠ 0 := by
  apply pow_ne_zero
  unfold phi
  nlinarith [sq_nonneg (2*w+1)]

lemma Contacts.eq {P' Q' : ℚ[X]} (p : Contacts P Q m w) (g : Contacts P' Q' n x)
    (l : P.natDegree=2) (k : P'.natDegree=2)
    (e : (P.coeff 2,w)=(P'.coeff 2,x)) : P=P' := by
  obtain ⟨z,rfl⟩ := Prod.mk.inj e
  have d : P.coeff 1=P'.coeff 1 := by
    apply mul_right_cancel₀ (posD w)
    rw [p.lin,g.lin,z]
  have t : P.coeff 0=P'.coeff 0 := by
    apply mul_right_cancel₀ (posD w)
    rw [p.cst,g.cst,z]
  apply Polynomial.funext
  intro y
  rw [SigmaTurning.expansion l,SigmaTurning.expansion k,d,t,z]

lemma precedes (h : Edge P Q q r a m) (k : 3 ≤ a) : Before P Q := by
  apply SigmaTurning.shifted h.map.1 h.map.2.1 (z:=(q:ℚ)) _ h.map.2.2.2.1 (shift h.map)
  rw [h.map.2.2.1]
  exact_mod_cast k

#print axioms Contacts.step
#print axioms posD
#print axioms Contacts.eq
#print axioms precedes
end
end SigmaTwin
