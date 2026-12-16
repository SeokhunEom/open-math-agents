import SigmaAffineDegrees
import SigmaTwinLength

/-! An affine cofactor chart would give two consecutive linear motions in the four prime variables. -/

namespace SigmaAffineLift
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R a b c q r s u v d x y z : ℤ} {j k l : ℕ}
variable {P Q T V W : ℤ[X]}
variable {f g : Fin 4 → ℤ}
variable {e h : Change}
open Change
set_option exponentiation.threshold 5000
variable {t w : ℚ}
variable {A B : ℚ[X]} {l' : ℚ}
variable {D : ℚ[X]} {m n : ℚ}

lemma linear_eval (d : A.natDegree ≤ 1) (i : A.eval (q:ℚ)=a) (t m : ℚ) :
    A.eval (q+t*m)=(a:ℚ)+t*(m*A.coeff 1) := by
  rw [←i]
  have p := eq_X_add_C_of_natDegree_le_one d
  conv_lhs => rw [p]
  conv_rhs => lhs;rw [p]
  simp only [eval_add,eval_mul,eval_C,eval_X]
  ring

lemma Matches.linear (h : Matches A B q r m)
    (d : A.natDegree ≤ 1) (e : B.natDegree ≤ 1)
    (i : A.eval (q:ℚ)=a) (j : B.eval (r:ℚ)=b) (u t : ℚ) :
    SigmaFlat.RowAt q r a b u (u*m) (u*A.coeff 1) (u*m*B.coeff 1) t := by
  have g := h (q+t*u)
  rw [show m*((q:ℚ)+t*u-q)+r=r+t*(u*m) by ring,linear_eval d i,linear_eval e j] at g
  unfold SigmaFlat.RowAt SigmaFlat.norm
  linear_combination -g

#print axioms linear_eval
#print axioms Matches.linear
end
end SigmaAffineLift
