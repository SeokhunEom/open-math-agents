import Mathlib

/-! A shift of a repeated square factor cannot disappear from both coefficients of the transition equation. A polynomial evaluated at zero detects the pole. -/

namespace SigmaShift
noncomputable section
open Polynomial
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {q a r b : L}
local notation "ι" => algebraMap K L

def phi {R : Type*} [CommRing R] (x : R) := x^2+x+1

structure Move (K : Type*) where
  g : K
  s : K
  h : K
  k : K
  c : K
  d : K
  f : K

def Move.quad (m : Move K) (x : L) := ι m.c*phi x + ι m.d*x + ι m.f

def Move.Matches (m : Move K) (q a r b : L) :=
  (b+ι m.k)*(r+ι m.s)^2+ι m.g = (a+1+ι m.h)*m.quad q

def base (q a r b : L) := b*r^2+1=(a+1)*phi q

set_option maxHeartbeats 800000 in
lemma pole (m : Move K) (hs : m.s≠0) (tr : Transcendental K r)
    (z : phi q≠0) (d : (r+ι m.s)^2*phi q-r^2*m.quad q=0)
    (e : (1+ι m.h*phi q)*m.quad q-phi q*(ι m.g+ι m.k*(r+ι m.s)^2)=0) : False := by
  let y := (r+ι m.s)^2
  let v := ι m.h*y
  let u := r^2*(ι m.g+ι m.k*y)-y
  have ueq : u=v*phi q := by
    apply mul_left_cancel₀ z
    unfold u v y
    linear_combination -(1+ι m.h*phi q)*d - r^2*e
  let t := u*y-ι m.c*u*r^2-ι m.f*v*r^2
  have teq : t=ι m.d*r^2*v*q := by
    unfold t
    rw [ueq]
    unfold y
    unfold Move.quad at d
    linear_combination v*d
  have h : t^2+v*(ι m.d*r^2)*t+(v-u)*v*(ι m.d*r^2)^2=0 := by
    rw [teq,ueq]
    unfold phi
    ring
  let Y : K[X] := (X+C m.s)^2
  let V := C m.h*Y
  let U := X^2*(C m.g+C m.k*Y)-Y
  let T := U*Y-C m.c*U*X^2-C m.f*V*X^2
  let P := T^2+V*(C m.d*X^2)*T+(V-U)*V*(C m.d*X^2)^2
  have a : P=0 := by
    apply transcendental_iff_injective.mp tr
    simp only [P,T,U,V,Y,map_add,map_mul,map_sub,map_pow,map_zero,aeval_X,aeval_C]
    exact h
  have j := congrArg (Polynomial.eval (0:K)) a
  simp [P,T,U,V,Y,hs] at j

lemma identity (m : Move K) (u : base q a r b) (g : m.Matches q a r b) :
    b*((r+ι m.s)^2*phi q-r^2*m.quad q)=
      (1+ι m.h*phi q)*m.quad q-phi q*(ι m.g+ι m.k*(r+ι m.s)^2) := by
  unfold base at u
  unfold Move.Matches at g
  linear_combination phi q * g - m.quad q * u

#print axioms pole
#print axioms identity
end
end SigmaShift
