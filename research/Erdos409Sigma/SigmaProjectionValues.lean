import SigmaProjectionIsolate

/-! Invert the evaluation matrix and interpolate the two base coordinates. -/

namespace SigmaProjection
noncomputable section
open Filter Finset IntermediateField Module OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Transcendence.FieldDerivation
open scoped Classical
variable {K L E : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
variable {I J B : Type} {x : Bool → L} {v : J → L}
variable [CharZero E] {φ : I → L →ₐ[K] E} {G : IntermediateField K E}
variable [Fintype I] [DecidableEq I] {f : I → L}


def values (φ : I → L →ₐ[K] E) (f : I → L) : Matrix I I E :=
  Matrix.of (fun i j => φ i (f j))

theorem invert (a : Generic x φ) (c : Closed K L)
    (s : LinearIndependent K f) (m : ∀ j,f j∈Surface K x) :
    IsUnit (values φ f) := by
  rw [←Matrix.linearIndependent_rows_iff_isUnit,Fintype.linearIndependent_iff]
  intro b e i
  apply isolate (others x φ i).acl _ i (row a c i s m) _ b e
  exact fun _ n t => off n (m t)

abbrev tuple (f : I → L) (x : Bool → L) := Sum.elim f x

def evaluate (φ : I → L →ₐ[K] E) (f : I → L) (x : Bool → L) (i : I) :=
  φ i ∘ tuple f x

def Interpolate (W : I → I ⊕ Bool → E) (s : Bool × I → E) :=
  ∀ i j,W i (.inr j)=∑ t,W i (.inl t)*s (j,t)

omit [CharZero E] in
lemma interpolate (v : IsUnit (values φ f)) (x : Bool → L) :
    ∃ s : Bool × I → E,Interpolate (evaluate φ f x) s := by
  choose a e using fun j => Matrix.mulVec_surjective_iff_isUnit.mpr v (fun i => φ i (x j))
  exact ⟨fun t => a t.1 t.2,fun i j => (congrFun (e j) i).symm⟩

#print axioms invert
#print axioms interpolate
end
end SigmaProjection
