import SigmaOffsetMass

/-! Two eliminations remove the inhomogeneous cubic term, including at the right endpoint. -/

namespace SigmaOffset
noncomputable section
open Finset Polynomial SigmaAffineLift
open scoped Classical
variable {A B : ℚ[X]} {q r : ℤ} {w x y z M : ℚ}
variable {u v g h : Delta}

lemma Jump.eliminate (e : Jump u v w) :
    3*u.a = w*(w*(w*(w*((u.c+u.d)+w*(2*u.d))))-
      (2*(u.a+u.b)+w*(u.a+u.b+u.c))) := by
  linear_combination 3*e.cons+2*w*e.lin+w^2*e.quad-w^4*e.quart-2*w^5*e.top

lemma Jump.low_a (e : Jump u v w) (p : 0 < M) (a : Bounds M u) : Low M u.a := by
  apply Low.three
  rw [e.eliminate,mul_sub]
  have t := e.tiny
  have d : Box M (2*u.d) := by simpa using a.d.times 2
  have b : Box M (2*(u.a+u.b)) := by simpa using (a.a.add a.b).times 2
  have l := (a.c.add a.d).add (d.keep t)
  exact (((l.keep t).keep t).keep t |>.shrink p t).sub
    ((b.add (((a.a.add a.b).add a.c).keep t)).shrink p t)

lemma Jump.eliminate_b (e : Jump u v w) :
    u.b = w*(w*(w*(2*v.c)))-(w*(v.a+w*(w*(w*(5*v.d))))+w*(u.a+u.b+u.c)+u.a) := by
  linear_combination e.lin+w*e.quad

lemma Jump.low_b (e : Jump u v w) (p : 0 < M) (a : Bounds M u) (b : Bounds M v) :
    Low M u.b := by
  rw [e.eliminate_b]
  have t := e.tiny
  have d : Box M (5*v.d) := by simpa using b.d.times 5
  have c : Box M (2*v.c) := by simpa using b.c.times 2
  exact (((c.keep t).keep t).shrink p t).sub
    ((((b.a.add (((d.keep t).keep t).keep t)).shrink p t).add
      (((a.a.add a.b).add a.c).shrink p t)).add (e.low_a p a))

#print axioms Jump.eliminate
#print axioms Jump.low_a
#print axioms Jump.eliminate_b
#print axioms Jump.low_b
end
end SigmaOffset
