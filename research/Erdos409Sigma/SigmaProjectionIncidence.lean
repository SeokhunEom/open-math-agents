import SigmaProjectionAdjust

/-! The coordinates of the projection determined by independent samples are algebraically independent. -/

namespace SigmaProjection
noncomputable section
open Filter Finset IntermediateField Module OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Transcendence.FieldDerivation
open scoped Classical
variable {K L E : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
variable {I J B : Type} {x : Bool → L} {v : J → L}
variable [CharZero E] {φ : I → L →ₐ[K] E} {G : IntermediateField K E}
variable [Fintype I] [DecidableEq I] {f : I → L}

variable {D : I → Bool → Derivation K E E} {s t : Bool × I → E}
variable {W : I → I ⊕ Bool → E}

theorem incidence (a : Generic x φ) (c : Closed K L)
    (u : LinearIndependent K (tuple f x)) (m : ∀ j,f j∈Surface K x)
    (o : ∃ j,f j=1) :
    ∃ s : Bool × I → E,Interpolate (evaluate φ f x) s ∧ AlgebraicIndependent K s := by
  have v := invert a c (f:=f) (u.comp Sum.inl Sum.inl_injective) m
  obtain ⟨s,e⟩ := interpolate v x
  obtain ⟨D,h⟩ := axes a
  have M (j) : tuple f x j∈Surface K x := by
    cases j with
    | inl j => exact m j
    | inr j => exact le_acl _ (subset_adjoin _ _ (Set.mem_range_self j))
  have z (i j : I) (n : i≠j) (b r) : D i b (evaluate φ f x j r)=0 :=
    h.fixed n b (M r)
  refine ⟨s,e,algebraicIndependent_iff_deriv.mpr ?_⟩
  intro t
  let y := fun (i : I) (j : Bool) => ∑ r,φ i (f r)*t (j,r)
  obtain ⟨d,k⟩ := spread (tangent a c h u M o) z e y
  refine ⟨d,?_⟩
  rintro ⟨b,i⟩
  have eq : (values φ f).mulVec (fun r => d (s (b,r))) =
      (values φ f).mulVec (fun r => t (b,r)) := funext fun j => k j b
  exact congrFun (Matrix.mulVec_injective_of_isUnit v eq) i

#print axioms incidence
end
end SigmaProjection
