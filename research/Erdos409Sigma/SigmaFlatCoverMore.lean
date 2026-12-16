import SigmaFlatCoverBound

/-! If a bounded number of equations does not cover, grow a disjoint collection of clean blocks. -/

namespace SigmaFlatCover
noncomputable section
open Finset Filter Module
open scoped Classical
variable {I V : Type} [AddCommGroup V] [Module ℚ V]
variable {E : I → V →ₗ[ℚ] ℚ} {x : V} {S T : Finset I} {L D B n m : ℕ}
variable {A U : Finset (Finset I)}

def Uncovered (E : I → V →ₗ[ℚ] ℚ) (S : Finset I) (W : Finset V) :=
  S.filter (fun i => ∀ x ∈ W,E i x ≠ 0)

lemma Blocks.more [FiniteDimensional ℚ V] (l : 0 < L) (p : 0 < B)
    (b : Blocks E S L B A)
    (h : ∀ T ⊆ S,B ≤ T.card → ∃ x : V,x≠0 ∧ T.card < L*(cut E T x).card)
    (v : ∀ W : Finset V,W.card ≤ 2^A.card → 0 ∉ W →
      B*(2*L)^finrank ℚ V ≤ (Uncovered E S W).card) :
    ∃ T,T ∉ A ∧ Blocks E S L B (insert T A) := by
  obtain ⟨W,w,z,m⟩ := witnesses E A
  obtain ⟨T,r,k,c,u⟩ := trimmed l (v W w z) E
  have s : T ⊆ S := r.trans (filter_subset ..)
  have e : Avoids E A T := by
    intro U y f
    obtain ⟨x,t,j⟩ := m U y f
    exact ⟨x,j,fun i b => (mem_filter.mp (r b)).2 x t⟩
  have d {R : Finset I} (h : R ∈ A) := e.disjoint b.one h
  have t := card_pos.mp (p.trans_le k)
  obtain ⟨x,y,j⟩ := h T s k
  have f : Has E {T} := ⟨x,y,by simpa [ker,rows] using u.inside j⟩
  refine ⟨T,fun q => ?_,b.general.insert e t,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨i,a⟩ := t
    exact disjoint_left.mp (d q) a a
  · rw [coe_insert,Set.pairwiseDisjoint_insert]
    exact ⟨b.disjoint,fun _ i _ => d i⟩
  all_goals
    intro R g
    rcases mem_insert.mp g with rfl|a
    · assumption
    first | exact b.sub R a | exact b.enough R a | exact b.cap R a |
      exact b.clean R a | exact b.one R a

#print axioms Blocks.more
end
end SigmaFlatCover
