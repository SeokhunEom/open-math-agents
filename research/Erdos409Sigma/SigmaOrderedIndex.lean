import SigmaOrderedSpans

/-! Put parameters first, then all initial states, then the transition primes. Retain a subset of each block. -/

namespace SigmaOrdered
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaSaving (join Axis)
variable {A I J E : Type}

abbrev Index (A I J : Type) := A ⊕ₗ (I ⊕ₗ J)
abbrev par (p : A) : Index A I J := toLex (.inl p)
abbrev root (i : I) : Index A I J := toLex (.inr (toLex (.inl i)))
abbrev step (j : J) : Index A I J := toLex (.inr (toLex (.inr j)))

def read (s : A → E) (X : I → E) (q : J → E) (i : Index A I J) :=
  Sum.elim s (fun p => Sum.elim X q (ofLex p)) (ofLex i)

abbrev Params (W : Set (Index A I J)) := {p : A | par p ∈ W}
abbrev Roots (W : Set (Index A I J)) := {i : I | root i ∈ W}
abbrev Steps (W : Set (Index A I J)) := {j : J | step j ∈ W}
abbrev Idx (W : Set (Index A I J)) := Axis ↥(Params W) ↥(Roots W) ↥(Steps W)

def tag (W : Set (Index A I J)) : Idx W → Index A I J :=
  join (fun p => par p.val) (fun i => root i.val) (fun j => step j.val)

lemma tag_mem (W : Set (Index A I J)) (i : Idx W) : tag W i ∈ W := by
  rcases i with p|i|j
  · exact p.property
  · exact i.property
  exact j.property

lemma tag_injective (W : Set (Index A I J)) : Function.Injective (tag W) := by
  rintro (p|i|j) (p'|i'|j') e <;>
    simp only [tag,SigmaSaving.join,Sum.elim_inl,Sum.elim_inr,par,root,step,toLex_inj,Sum.inl.injEq,
      Sum.inr.injEq,reduceCtorEq,Subtype.val_inj] at e ⊢ <;> exact e

lemma tag_all (W : Set (Index A I J)) (j : Index A I J) (h : j ∈ W) :
    ∃ i,tag W i = j := by
  obtain ⟨p|t,rfl⟩ := toLex.surjective j
  · exact ⟨.inl ⟨p,h⟩,rfl⟩
  obtain ⟨i|j,rfl⟩ := toLex.surjective t
  · exact ⟨.inr (.inl ⟨i,h⟩),rfl⟩
  exact ⟨.inr (.inr ⟨j,h⟩),rfl⟩

abbrev slice (x : A → E) (s : Set A) : s → E := fun j => x j.val
abbrev frame (s : A → E) (X : I → E) (q : J → E) (W : Set (Index A I J)) :=
  join (slice s (Params W)) (slice X (Roots W)) (slice q (Steps W))

lemma read_tag (s : A → E) (X : I → E) (q : J → E)
    (W : Set (Index A I J)) (i : Idx W) :
    read s X q (tag W i) = frame s X q W i := by
  rcases i with p|i|j <;> rfl

#print axioms tag_mem
#print axioms tag_injective
#print axioms tag_all
#print axioms read_tag
end
end SigmaOrdered
