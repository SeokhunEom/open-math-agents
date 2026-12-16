import SigmaAffineMargin

/-! Substitution with cleared denominators, controlled both at small test arguments and at the sample. -/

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

def perm (e : Change) (g : Fin 4 → ℤ) : ℤ[X] :=
  C (g 0)*C e.d^3 + C (g 1)*e.base*C e.d^2 + C (g 2)*e.base^2*C e.d + C (g 3)*e.base^3

lemma perm_degree (e : Change) (g : Fin 4 → ℤ) : (perm e g).natDegree ≤ 3 := by
  unfold perm base
  compute_degree!

lemma perm_sample (p : Link e R q r) (g : Fin 4 → ℤ) :
    (perm e g).eval q = e.d^3*(cubic g).eval r := by
  simp only [perm,base,eval_add,eval_mul,eval_pow,eval_C,eval_X,←p.eq,eval_cubic]
  ring

lemma perm_size (p : Link e R q r) (m : Model R r b y g) (i : Size R 1 z) :
    Size R 522 ((perm e g).eval z) := by
  have t := size_base p i
  have d := p.den
  have a := m.coef
  simp only [perm,eval_add,eval_mul,eval_pow,eval_C]
  exact ((((a 0).mul (d.pow 3)).add (((a 1).mul t).mul (d.pow 2))).add
    (((a 2).mul (t.pow 2)).mul d)).add ((a 3).mul (t.pow 3))

#print axioms perm_degree
#print axioms perm_sample
#print axioms perm_size
end
end SigmaAffineLift
