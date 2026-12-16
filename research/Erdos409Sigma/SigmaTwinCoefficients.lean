import SigmaTwinTwo

/-! A quadratic transition determines both lower coefficients of its input and output in terms of its leading coefficient and the next zero. -/

namespace SigmaTwin
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaTurning (Before nextVal state)
open SigmaDyadic (Edge Transfer)
variable {P Q T : ℚ[X]} {m n v w x : ℚ} {q r a b s t : ℤ}

def origin (q r : ℤ) (m : ℚ) : ℚ := q-r/m

lemma shift (h : Transfer P Q q r a m) (x : ℚ) :
    nextVal P (origin q r m+x) = state Q (m*x) := by
  have u := h.2.2.2.1
  rw [h.2.2.2.2]
  congr 1
  unfold origin
  field_simp
  ring

structure Contacts (P Q : ℚ[X]) (m w : ℚ) : Prop where
  lead : P.coeff 2=Q.coeff 2*m^4
  lin : P.coeff 1*D w=slopeIn (P.coeff 2) w
  cst : P.coeff 0*D w=constIn (P.coeff 2) w
  nextLin : Q.coeff 1*m^3*D w=slopeOut (P.coeff 2) w
  nextCst : Q.coeff 0*m^2*D w=constOut (P.coeff 2) w

lemma match_coeffs (h : Transfer P Q q r a m) :
    Contacts P Q m (origin q r m) := by
  let w := origin q r m
  have y (x : ℚ) : nextVal P (w+x)=state Q (m*x) := shift h x
  obtain ⟨p,j,_,_,_⟩ := h
  have k (x : ℚ) : (w+x)^2+(w+x)+1=x^2+2*(w+1/2)*x+phi w := by unfold phi;ring
  unfold nextVal state at y
  simp only [SigmaTurning.translate p,SigmaTurning.expansion j,k] at y
  obtain ⟨c,g,l,d⟩ := SigmaTurning.compare (by unfold phi;ring) y
  have u := c.derive
  have z := c.value
  rw [SigmaTurning.expansion p] at z
  unfold SigmaTurning.quadEval at z
  change Contacts P Q m w
  refine ⟨g,?_,?_,?_,?_⟩
  · unfold D slopeIn
    unfold D
    linear_combination u
  · unfold constIn D
    unfold phi at *
    linear_combination (w^2+w+1)*z-w*u
  · unfold slopeOut D
    linear_combination u-(phi w)^2*l
  unfold constOut D
  have v := c.value
  unfold phi at *
  linear_combination (2*w+1)*u+(w^2+w+1)*v-(w^2+w+1)^2*d

#print axioms shift
#print axioms match_coeffs
end
end SigmaTwin
