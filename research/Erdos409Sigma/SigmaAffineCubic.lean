import SigmaAffineSize

/-! Explicit cubics for the coefficient box. The bound for eight small arguments is kept separate from the bound at a large prime. -/

namespace SigmaAffineLift
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R a b c q r s u v d x y z : ℤ} {j k l : ℕ}
variable {P Q T V W : ℤ[X]}
variable {f g : Fin 4 → ℤ}

def cubic (f : Fin 4 → ℤ) : ℤ[X] := C (f 0)+C (f 1)*X+C (f 2)*X^2+C (f 3)*X^3

lemma eval_cubic (f : Fin 4 → ℤ) (q : ℤ) :
    (cubic f).eval q = f 0+f 1*q+f 2*q^2+f 3*q^3 := by simp [cubic]

lemma cubic_deg (f : Fin 4 → ℤ) : (cubic f).natDegree ≤ 3 := by
  unfold cubic
  compute_degree!

lemma cubic_coeff (f : Fin 4 → ℤ) (i : Fin 4) : (cubic f).coeff i.val = f i := by
  fin_cases i <;> simp only [cubic,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] <;> norm_num

lemma cubic_sub (f g : Fin 4 → ℤ) : cubic (f-g) = cubic f-cubic g := by
  simp only [cubic,Pi.sub_apply,map_sub]
  ring

lemma cubic_eval_small (e : ∀ i,Size R k (f i)) (t : Size R 1 x) :
    Size R (k+4) ((cubic f).eval x) := by
  rw [eval_cubic]
  apply ((((e 0).add ((e 1).mul t)).add ((e 2).mul (t.pow 2))).add
    ((e 3).mul (t.pow 3))).raise
  omega

lemma cubic_injective : Function.Injective cubic := by
  intro a b e
  funext i
  rw [←cubic_coeff a i,←cubic_coeff b i,e]

#print axioms eval_cubic
#print axioms cubic_deg
#print axioms cubic_coeff
#print axioms cubic_sub
#print axioms cubic_eval_small
#print axioms cubic_injective
end
end SigmaAffineLift
