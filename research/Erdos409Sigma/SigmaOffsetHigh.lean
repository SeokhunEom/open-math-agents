import SigmaOffsetEliminate

/-! The high coefficients recur linearly modulo the open ball. -/

namespace SigmaOffset
noncomputable section
open Finset Polynomial SigmaAffineLift
open scoped Classical
variable {A B : ℚ[X]} {q r : ℤ} {w x y z M : ℚ}
variable {u v g h : Delta}

lemma Jump.high_b (e : Jump u v w) (p : 0 < M) (b : Bounds M v) :
    Low M ((u.b+u.c+u.d)-v.b) := by
  have t := e.tiny
  have d : Box M (10*v.d) := by simpa using b.d.times 10
  have c : Box M (4*v.c) := by simpa using b.c.times 4
  rw [e.cub,show v.b-4*w*v.c+10*w^2*v.d-v.b=w*(w*(10*v.d))-w*(4*v.c) by ring]
  exact ((d.keep t).shrink p t).sub (c.shrink p t)

lemma Jump.high_c (e : Jump u v w) (p : 0 < M) (b : Bounds M v) :
    Low M (v.c-(u.c+u.d)) := by
  have d : Box M (5*v.d) := by simpa using b.d.times 5
  rw [e.quart,show v.c-(v.c-5*w*v.d)=w*(5*v.d) by ring]
  exact d.shrink p e.tiny

lemma Jump.pair (e : Jump u v w) (p : 0 < M) (a : Bounds M u) (b : Bounds M v)
    (l : Low M v.b) : Low M (u.c+u.d) := by
  have r := ((e.high_b p b).add l).sub (e.low_b p a b)
  rwa [sub_add_cancel,add_assoc,add_sub_cancel_left] at r

lemma Jump.forward (e : Jump u v w) (p : 0 < M) (b : Bounds M v)
    (i : Low M u.b) (j : Low M (u.c+u.d)) : Low M v.b ∧ Low M v.c := by
  have r := (i.add j).sub (e.high_b p b)
  have s := (e.high_c p b).add j
  rw [←add_assoc,sub_sub_cancel] at r
  rw [sub_add_cancel] at s
  exact ⟨r,s⟩

#print axioms Jump.high_b
#print axioms Jump.high_c
#print axioms Jump.pair
#print axioms Jump.forward
end
end SigmaOffset
