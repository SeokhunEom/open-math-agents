import SigmaAffineChange

/-! Uniform bounds for the interpolation table, also when slopes are negative or have common factors. -/

namespace SigmaAffineLift
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R a b c q r s u v d x y z : ℤ} {j k l : ℕ}
variable {P Q T V W : ℤ[X]}
variable {f g : Fin 4 → ℤ}
variable {e h : Change}
open Change

lemma size_base (u : Link e R q r) (b : Size R 1 x) :
    Size R 3 (e.base.eval x) := by
  simp only [base,eval_add,eval_mul,eval_C,eval_X]
  exact (u.mul.mul b).add u.add

lemma size_Y (u : Link e R q r) (v : Link h R r s) (b : Size R 1 x) :
    Size R 4 ((Y e h).eval x) := by
  rw [Y,eval_mul,eval_C]
  exact v.den.mul (size_base u b)

lemma size_Z (u : Link e R q r) (v : Link h R r s) (b : Size R 1 x) :
    Size R 5 ((Z e h).eval x) := by
  rw [Z,eval_add,eval_mul,eval_C,eval_C]
  exact (v.mul.mul (size_base u b)).add (u.den.mul v.add)

lemma size_H (b : Size R 1 x) : Size R 4 (H.eval x) := by
  simp only [H,eval_add,eval_pow,eval_X,eval_one]
  exact ((b.pow 2).add b).add (.one b.big)

lemma size_G (u : Link e R q r) (v : Link h R r s) (b : Size R 1 x) :
    Size R 10 ((G e h).eval x) := by
  simp only [G,den,eval_add,eval_mul,eval_pow,eval_C]
  have y := size_Y u v b
  have d := u.den.mul v.den
  exact ((y.pow 2).add (d.mul y)).add (d.pow 2)

lemma table (u : Link e R q r) (v : Link h R r s) :
    Table R (front e h) (back e h) (tail e h) := by
  have b := u.den.big
  have d := (u.den.mul v.den).pow 2
  refine ⟨b,degree_front ..,degree_back ..,degree_tail ..,?_,?_,?_⟩
  · intro i
    have p := Size.eight b i
    simp only [front,den,eval_pow,eval_C,eval_mul]
    exact ((d.mul (size_H p)).mul (size_G u v p)).raise (by decide)
  · intro i
    have p := Size.eight b i
    simp only [back,eval_pow,eval_mul]
    exact (((size_Y u v p).pow 2).mul ((size_Z u v p).pow 2)).raise (by decide)
  intro i
  have p := Size.eight b i
  simp only [tail,den,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_one]
  have j := size_G u v p
  exact (((d.mul ((size_H p).sub (.one b))).mul j).add
    (((size_Y u v p).pow 2).mul (j.sub d))).raise (by decide)

#print axioms size_base
#print axioms size_Y
#print axioms size_Z
#print axioms size_H
#print axioms size_G
#print axioms table
end
end SigmaAffineLift
