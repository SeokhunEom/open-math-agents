import SigmaTideMotion

/-! On a disk of radius two without roots, evaluation at its integral center reflects units and primality. -/

namespace SigmaTide
noncomputable section
open Polynomial Finset
open scoped Classical
variable {P Q R A B F G : ℤ[X]} {z w : ℂ} {r s : ℝ} {t u : ℤ} {k j n m : ℕ}

lemma Safe.unit (h : Safe P t r) (b : 2≤ r) (e : IsUnit (eval t P)) : IsUnit P := by
  by_cases n : P.natDegree=0
  · have k := eq_C_of_natDegree_eq_zero n
    rw [k,eval_C] at e
    rw [k]
    exact e.map C
  have q := h.lower n (by linarith)
  rw [value_cast,Complex.norm_intCast,←Int.cast_abs,Int.isUnit_iff_abs_eq.mp e,Int.cast_one] at q
  linarith

lemma Safe.prime (h : Safe P t r) (b : 2≤ r) (v : Prime (eval t P)) : Prime P := by
  apply Irreducible.prime
  refine ⟨fun u => v.not_isUnit (u.map (evalRingHom t)),?_⟩
  intro A B e
  have w := v.irreducible.isUnit_or_isUnit (show eval t P=eval t A*eval t B by rw [e,eval_mul])
  subst P
  exact w.imp ((h.dvd (dvd_mul_right ..)).unit b) ((h.dvd (dvd_mul_left ..)).unit b)

#print axioms Safe.unit
#print axioms Safe.prime
end
end SigmaTide
