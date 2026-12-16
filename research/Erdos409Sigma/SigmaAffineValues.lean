import SigmaAffineChart

/-! The two-step relation and the interpolating relation give the same residue class modulo both square factors. -/

namespace SigmaAffineLift
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R a b c q r s u v d x y z : ℤ} {j k l : ℕ}
variable {P Q T V W : ℤ[X]}
variable {f g : Fin 4 → ℤ}
variable {e h : Change}
open Change

def tri (x : ℤ) := x^2+x+1

def Row (q a r b : ℤ) := b*r^2+1=(a+1)*tri q

lemma vals (p : Link e R q r) (l : Link h R r s) :
    (Y e h).eval q = den e h*r ∧ (Z e h).eval q = den e h*s := by
  simp only [Y,Z,den,base,eval_add,eval_mul,eval_X,eval_C,←p.eq]
  constructor
  · ring
  linear_combination -e.d*l.eq

lemma front_back (p : Link e R q r) (l : Link h R r s) :
    (front e h).eval q = (den e h)^4*(tri q*tri r) ∧
    (back e h).eval q = (den e h)^4*(r*s)^2 := by
  obtain ⟨i,j⟩ := vals p l
  simp only [front,back,H,G,eval_pow,eval_mul,eval_add,eval_one,eval_X,eval_C,i,j,tri]
  constructor <;> ring

lemma two_rows (p : Link e R q r) (l : Link h R r s)
    (i : Row q a r b) (j : Row r b s c) :
    (front e h).eval q*a+(tail e h).eval q=(back e h).eval q*c := by
  obtain ⟨u,v⟩ := vals p l
  have t : (G e h).eval q=(den e h)^2*tri r := by
    simp only [G,eval_pow,eval_mul,eval_add,eval_C,u,tri]
    ring
  have m : H.eval q=tri q := by simp [H,tri]
  rw [(front_back p l).1,(front_back p l).2]
  simp only [tail,eval_add,eval_mul,eval_sub,eval_pow,eval_C,eval_one,m,t,u]
  unfold Row at i j
  linear_combination -(den e h)^4*tri r*i-(den e h)^4*r^2*j

lemma residue (p : Link e R q r) (l : Link h R r s)
    (i : Row q a r b) (j : Row r b s c)
    (t : Pencil R (front e h) (back e h) (tail e h) x f g) :
    tri q*tri r*((cubic f).eval q-x*a)=(r*s)^2*((cubic g).eval q-x*c) := by
  have z := congrArg (Polynomial.eval q) t.rel
  simp only [eval_add,eval_mul,eval_C] at z
  have h' := two_rows p l i j
  obtain ⟨u,v⟩ := front_back p l
  rw [u,v] at z h'
  apply mul_left_cancel₀ (pow_ne_zero 4 (show den e h ≠ 0 from mul_ne_zero p.d0 l.d0))
  linear_combination z-x*h'

#print axioms vals
#print axioms front_back
#print axioms two_rows
#print axioms residue
end
end SigmaAffineLift
