import Mathlib

/-! Finitely many observations need only finitely many earlier observations, even at limit stages of a well-order. -/

namespace SigmaSequence
noncomputable section
open Finset
open scoped Classical

variable {I : Type} [LinearOrder I] [WellFoundedLT I] {p : I → Finset I}

lemma tree (h : ∀ i,∀ j∈p i,j< i) (i : I) :
    ∃ t : Finset I,i∈t ∧ ∀ j∈t,p j⊆t := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    choose s a b using fun t : ↥(p i) => ih t.val (h i t.val t.property)
    let f := univ.biUnion s
    have sub (t : ↥(p i)) : s t⊆f := by
      intro x hx
      exact mem_biUnion.mpr ⟨t,mem_univ _,hx⟩
    refine ⟨insert i f,mem_insert_self ..,?_⟩
    intro j g
    apply Subset.trans _ (subset_insert _ _)
    rcases mem_insert.mp g with rfl|g
    · exact fun x hx => sub ⟨x,hx⟩ (a ⟨x,hx⟩)
    obtain ⟨t,_,e⟩ := mem_biUnion.mp g
    exact (b t j e).trans (sub _)

lemma ancestors (h : ∀ i,∀ j∈p i,j< i) (s : Finset I) :
    ∃ t : Finset I,s⊆t ∧ ∀ j∈t,p j⊆t := by
  choose t a b using tree h
  refine ⟨s.biUnion t,fun i e => mem_biUnion.mpr ⟨i,e,a i⟩,?_⟩
  intro j g
  obtain ⟨i,e,f⟩ := mem_biUnion.mp g
  exact fun k w => mem_biUnion.mpr ⟨i,e,b i j f w⟩

#print axioms tree
#print axioms ancestors
end
end SigmaSequence
