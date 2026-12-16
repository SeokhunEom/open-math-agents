import SigmaAffineRational

/-! The identity persists at every rational argument with precisely the sample-centred affine transformation. -/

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

lemma perm_rat (p : Link e R q r) (g : Fin 4 → ℤ) (t : ℚ) :
    atRat t (perm e g) = (e.d:ℚ)^3*atRat (e.slope*(t-q)+r) (cubic g) := by
  simp only [perm,cubic,map_add,map_mul,map_pow,atRat_C,atRat_X,p.arg]
  ring

def Matches (A B : ℚ[X]) (q r : ℤ) (l : ℚ) :=
  ∀ t : ℚ,(A.eval t+1)*(t^2+t+1)-1 = B.eval (l*(t-q)+r)*(l*(t-q)+r)^2

lemma matching (p : Link e R q r) (m : Model R q a x f) (n : Model R r b y g)
    (i : Row q a r b) (z : R^2048 ≤ q) : Matches (graph x f) (graph y g) q r e.slope := by
  intro t
  have w := congrArg (atRat t) (defect_zero p m n i z)
  simp only [defect,H,map_sub,map_mul,map_add,map_pow,atRat_C,atRat_X,map_one,map_zero,
    perm_rat p,graph_clear m.ne f,graph_clear n.ne g,p.arg] at w
  have d : (e.d:ℚ) ≠ 0 := by exact_mod_cast p.d0
  have h : (x:ℚ) ≠ 0 := by exact_mod_cast m.ne
  have k' : (y:ℚ) ≠ 0 := by exact_mod_cast n.ne
  apply mul_left_cancel₀ (show (x:ℚ)*y*e.d^5 ≠ 0 by positivity)
  linear_combination w

#print axioms perm_rat
#print axioms matching
end
end SigmaAffineLift
