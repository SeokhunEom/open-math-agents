import Mathlib

/-! Height estimates for integer evaluations, independent of the coefficients of the affine changes. -/

namespace SigmaAffineLift
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R a b c q r s u v d x y z : ℤ} {j k l : ℕ}

structure Size (R : ℤ) (d : ℕ) (a : ℤ) : Prop where
  big : 8 ≤ R
  bound : |a| ≤ R^d

lemma Size.lo (p : Size R k x) : 1 ≤ R := by have := p.big;omega
lemma Size.pos (p : Size R k x) : 0 < R := p.lo

lemma Size.raise (p : Size R k x) (g : k ≤ j) : Size R j x :=
  ⟨p.big,p.bound.trans (pow_le_pow_right₀ p.lo g)⟩

lemma Size.mul (p : Size R j x) (g : Size R k y) : Size R (j+k) (x*y) := by
  refine ⟨p.big,?_⟩
  rw [abs_mul,pow_add]
  exact mul_le_mul p.bound g.bound (abs_nonneg _) ((abs_nonneg _).trans p.bound)

lemma Size.pow (p : Size R j x) (k : ℕ) : Size R (j*k) (x^k) := by
  refine ⟨p.big,?_⟩
  rw [abs_pow,pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) p.bound k

lemma Size.add (p : Size R j x) (g : Size R k y) : Size R (max j k+1) (x+y) := by
  refine ⟨p.big,(abs_add_le ..).trans ?_⟩
  have h := (p.raise (le_max_left j k)).bound
  have i := (g.raise (le_max_right j k)).bound
  apply (add_le_add h i).trans
  rw [←mul_two,pow_succ]
  exact mul_le_mul_of_nonneg_left (by have := p.big;omega) ((abs_nonneg _).trans h)

lemma Size.neg (p : Size R k x) : Size R k (-x) := ⟨p.big,by rw [abs_neg];exact p.bound⟩

lemma Size.sub (p : Size R j x) (g : Size R k y) : Size R (max j k+1) (x-y) := by
  rw [sub_eq_add_neg];exact p.add g.neg

lemma Size.one (p : 8 ≤ R) : Size R 0 1 := ⟨p,by simp⟩

lemma Size.eight (p : 8 ≤ R) (i : Fin 8) : Size R 1 (i.val:ℤ) := by
  refine ⟨p,?_⟩
  rw [pow_one,abs_of_nonneg (by omega)]
  omega

#print axioms Size.raise
#print axioms Size.mul
#print axioms Size.pow
#print axioms Size.add
#print axioms Size.sub
#print axioms Size.eight
end
end SigmaAffineLift
