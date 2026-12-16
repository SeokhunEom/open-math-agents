import SigmaOffsetDefect

/-! Compare the six coefficients around the even rational translation. -/

namespace SigmaOffset
noncomputable section
open Finset Polynomial SigmaAffineLift
open scoped Classical
variable {A B : ℚ[X]} {q r : ℤ} {w x y z M : ℚ}
variable {u v g h : Delta}

structure Jump (u v : Delta) (w : ℚ) : Prop where
  tiny : padicNorm 2 w < 1
  cons : u.a = w^2*v.a-w^3*(v.b-1)+w^4*v.c-w^5*v.d
  lin : u.a+u.b = -2*w*v.a+3*w^2*(v.b-1)-4*w^3*v.c+5*w^4*v.d
  quad : u.a+u.b+u.c = v.a-3*w*(v.b-1)+6*w^2*v.c-10*w^3*v.d
  cub : u.b+u.c+u.d = v.b-4*w*v.c+10*w^2*v.d
  quart : u.c+u.d = v.c-5*w*v.d
  top : u.d=v.d

theorem jump (p : padicNorm 2 w < 1)
    (e : ∀ t : ℚ,(u.val t+1)*(t^2+t+1)-1=v.val (t-w)*(t-w)^2) : Jump u v w := by
  have a (t : ℚ) :
      (u.a-(w^2*v.a-w^3*(v.b-1)+w^4*v.c-w^5*v.d))+
      (u.a+u.b-(-2*w*v.a+3*w^2*(v.b-1)-4*w^3*v.c+5*w^4*v.d))*t+
      (u.a+u.b+u.c-(v.a-3*w*(v.b-1)+6*w^2*v.c-10*w^3*v.d))*t^2+
      (u.b+u.c+u.d-(v.b-4*w*v.c+10*w^2*v.d))*t^3+
      (u.c+u.d-(v.c-5*w*v.d))*t^4+(u.d-v.d)*t^5=0 := by
    have m := e t
    unfold Delta.val at m
    linear_combination m
  obtain ⟨i,j,k,l,m,n⟩ := six a
  exact ⟨p,sub_eq_zero.mp i,sub_eq_zero.mp j,sub_eq_zero.mp k,sub_eq_zero.mp l,
    sub_eq_zero.mp m,sub_eq_zero.mp n⟩

#print axioms jump
end
end SigmaOffset
