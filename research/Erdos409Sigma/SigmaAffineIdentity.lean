import SigmaAffineTransport

/-! One compatible pair of charts already gives a polynomial identity. -/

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

def defect (e : Change) (x : ℤ) (f : Fin 4 → ℤ) (y : ℤ) (g : Fin 4 → ℤ) : ℤ[X] :=
  C (y*e.d^5)*((cubic f+C x)*H-C x)-C x*perm e g*e.base^2

lemma defect_small (p : Link e R q r) (m : Model R q a x f) (n : Model R r b y g)
    (t : Size R 1 z) : Size R 1100 ((defect e x f y g).eval z) := by
  simp only [defect,eval_sub,eval_mul,eval_add,eval_pow,eval_C]
  have i := (((cubic_eval_small m.coef t).add m.den).mul (size_H t)).sub m.den
  exact ((((n.den.mul (p.den.pow 5)).mul i).sub
    ((m.den.mul (perm_size p n t)).mul ((size_base p t).pow 2)))).raise (by decide)

lemma defect_zero (p : Link e R q r) (m : Model R q a x f) (n : Model R r b y g)
    (i : Row q a r b) (t : R^2048 ≤ q) : defect e x f y g=0 := by
  apply size_root (R:=R) (k:=1100) (q:=q) _ _
    ((pow_le_pow_right₀ p.den.lo (by decide : 1100+1 ≤ 2048)).trans t) (by decide)
    (fun z => defect_small p m n (Size.eight p.den.big z))
  · unfold defect perm base H cubic
    apply lt_of_le_of_lt _ (by decide : 5 < 8)
    compute_degree!
  simp only [defect,eval_sub,eval_mul,eval_add,eval_pow,eval_C,m.value,perm_sample p,
    n.value,base,eval_X,←p.eq,H,eval_one]
  unfold Row tri at i
  linear_combination -x*y*e.d^5*i

#print axioms defect_small
#print axioms defect_zero
end
end SigmaAffineLift
