import Mathlib

/-! The singular cubic forced by a transition and its derivative. -/

namespace SigmaBranch
noncomputable section
open Polynomial
open scoped Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero K]

def disc {R : Type} [CommRing R] (A B C D : R) :=
  B^2*C^2-4*A*C^3-4*B^3*D-27*A^2*D^2+18*A*B*C*D

lemma disc_zero {R : Type} [CommRing R] {A B C D x : R}
    (h : A*x^3+B*x^2+C*x+D=0) (t : 3*A*x^2+2*B*x+C=0) :
    disc A B C D=0 := by
  have c : C= -(3*A*x^2+2*B*x) := eq_neg_of_add_eq_zero_right t
  have d : D = 2*A*x^3+B*x^2 := by linear_combination h-x*t
  rw [disc,c,d]
  ring

def Φ {R : Type} [CommRing R] (x : R) := x^2+x+1

def test {R : Type} [CommRing R] (r v u w : R) :=
  let B := 1-(1+w)*Φ r
  let U := u*Φ r
  let H := v*(Φ r-r^3*(r+1))
  disc (-U) (B-U) (B-U) (B-H)

lemma forced {R : Type} [CommRing R] {a q b r v u w : R}
    (s : b*r^2+1=(a+1)*Φ q) (t : (b+1)*Φ r=1)
    (x : b=v*(a+1)+u*q+w) (y : u*Φ q=v*(a+1)*(2*q+1)) :
    test r v u w=0 := by
  apply disc_zero (x:=q)
  · unfold Φ at *
    linear_combination (v*r^2-(q^2+q+1))*t-v*(r^2+r+1)*s+
      (q^2+q+1)*(r^2+r+1)*x
  unfold Φ at *
  linear_combination -(2*q+1)*t+(2*q+1)*(r^2+r+1)*x-(r^2+r+1)*y

#print axioms disc_zero
#print axioms forced
end
end SigmaBranch
