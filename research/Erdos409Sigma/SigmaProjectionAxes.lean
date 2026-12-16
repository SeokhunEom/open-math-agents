import SigmaProjectionValues

/-! Two infinitesimal motions on each copy, fixing all other coordinates. -/

namespace SigmaProjection
noncomputable section
open Filter Finset IntermediateField Module OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Transcendence.FieldDerivation
open scoped Classical
variable {K L E : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
variable {I J B : Type} {x : Bool → L} {v : J → L}
variable [CharZero E] {φ : I → L →ₐ[K] E} {G : IntermediateField K E}
variable [Fintype I] [DecidableEq I] {f : I → L}


def Axes (x : Bool → L) (φ : I → L →ₐ[K] E) (D : I → Bool → Derivation K E E) :=
  ∀ i b j k,D i b (φ j (x k))=if (i,b)=(j,k) then 1 else 0

omit [Fintype I] in
lemma axes (a : Generic x φ) : ∃ D,Axes x φ D := by
  choose D e using fun i b => algebraicIndependent_iff_deriv.mp a
    (fun t => if (i,b)=t then 1 else 0)
  exact ⟨D,fun i b j k => e i b (j,k)⟩

omit [CharZero E] [Fintype I] [DecidableEq I] in
lemma inside (i : I) {z : L} (m : z∈Surface K x) :
    φ i z ∈ Surface K (φ i ∘ x) := by
  have h : φ i z ∈ ((adjoin K (Set.range x)).map (φ i)).acl :=
    (map_mem_acl _).mpr m
  rwa [adjoin_map,←Set.range_comp] at h

variable {D : I → Bool → Derivation K E E}

omit [Fintype I] in
lemma Axes.moves (e : Axes x φ D) (i : I) (b : Bool) {z : L} (m : z∈Surface K x) :
    D i b (φ i z) ∈ Surface K (φ i ∘ x) := by
  apply mem_acl.mpr
  refine SigmaBracketBound.alg_deriv _ ?_ (mem_acl.mp (inside i m))
  rintro _ ⟨k,rfl⟩
  rw [Function.comp_apply,e]
  split
  · exact mem_acl.mp (one_mem _)
  exact mem_acl.mp (zero_mem _)

omit [Fintype I] in
lemma Axes.fixed (e : Axes x φ D) {i j : I} (n : i≠j) (b : Bool) {z : L} (m : z∈Surface K x) :
    D i b (φ j z) = 0 := by
  refine deriv_zero_of_isAlgebraic_adjoin (mem_acl.mp (inside j m)) ?_
  rintro _ ⟨k,rfl⟩
  simp [e i b j k,n]

#print axioms axes
#print axioms inside
#print axioms Axes.moves
#print axioms Axes.fixed
end
end SigmaProjection
