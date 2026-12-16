import SigmaAffinePencil

/-! Two rational affine changes give three degree-four polynomials encoding the pair of transitions. -/

namespace SigmaAffineLift
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R a b c q r s u v d x y z : ℤ} {j k l : ℕ}

structure Change where
  u : ℤ
  v : ℤ
  d : ℤ

namespace Change

def slope (e : Change) : ℚ := (e.u:ℚ)/e.d

structure Link (e : Change) (R q r : ℤ) : Prop where
  mul : Size R 1 e.u
  add : Size R 1 e.v
  den : Size R 1 e.d
  u0 : e.u ≠ 0
  d0 : e.d ≠ 0
  eq : e.d*r = e.u*q+e.v

def base (e : Change) : ℤ[X] := C e.u*X+C e.v
def Y (e h : Change) := C h.d * e.base
def Z (e h : Change) := C h.u * e.base + C (e.d*h.v)
def den (e h : Change) := e.d*h.d
def H : ℤ[X] := X^2+X+1
def G (e h : Change) := (Y e h)^2 + C (den e h)*Y e h + C (den e h)^2
def front (e h : Change) := C (den e h)^2 * H * G e h
def back (e h : Change) := (Y e h)^2*(Z e h)^2
def tail (e h : Change) :=
  C (den e h)^2 * (H-1) * G e h + (Y e h)^2 * (G e h-C (den e h)^2)

variable (e h : Change)

lemma degree_front : (front e h).natDegree ≤ 4 := by
  unfold front H G Y base
  compute_degree!

lemma degree_back : (back e h).natDegree ≤ 4 := by
  unfold back Y Z base
  compute_degree!

lemma degree_tail : (tail e h).natDegree ≤ 4 := by
  unfold tail H G Y base
  compute_degree!

end Change

#print axioms Change.degree_front
#print axioms Change.degree_back
#print axioms Change.degree_tail
end
end SigmaAffineLift
