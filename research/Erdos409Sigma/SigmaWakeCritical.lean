import Mathlib

/-! A critical reduction for a single moving power forces both coordinates to be algebraic. -/

namespace SigmaWake
noncomputable section
open Polynomial
variable {k : ℕ} {P : ℚ[X]} {R : Type} [Field R] [CharZero R]
variable {t a : R}

def test (k : ℕ) (P : ℚ[X]) := (k:ℚ[X])*P*(P-1)+X*derivative P

lemma critical (h : test k P≠0) (w : (a+1)*aeval t P=1)
    (v : -(k:R)*a*aeval t P+(a+1)*(aeval t (derivative P)*t)=0) :
    IsAlgebraic ℚ t ∧ IsAlgebraic ℚ (a*t^k) := by
  have d : aeval t (test k P)=0 := by
    simp only [test,map_add,map_mul,map_natCast,map_one,map_sub,aeval_X]
    linear_combination aeval t P*v+((k:R)*aeval t P-aeval t (derivative P)*t)*w
  have e : IsAlgebraic ℚ t := ⟨test k P,h,d⟩
  have f : IsAlgebraic ℚ (aeval t P) :=
    by
      clear h w v d
      induction P using Polynomial.induction_on' with
      | add f g p q => rw [map_add];exact p.add q
      | monomial n c =>
        rw [aeval_monomial]
        exact isIntegral_algebraMap.isAlgebraic.mul (e.pow n)
  have r : (aeval t P)⁻¹=a+1 := inv_eq_of_mul_eq_one_left w
  have b := f.inv.sub (isAlgebraic_one (R:=ℚ))
  rw [r,add_sub_cancel_right] at b
  exact ⟨e,b.mul (e.pow k)⟩

#print axioms test
#print axioms critical
end
end SigmaWake
