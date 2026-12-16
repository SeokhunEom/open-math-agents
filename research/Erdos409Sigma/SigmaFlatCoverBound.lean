import SigmaFlatCoverTrim
import SigmaFlatCoverExtend

/-! Only boundedly many clean blocks in general position can contribute their whole size to any one equation. -/

namespace SigmaFlatCover
noncomputable section
open Finset Filter Module
open scoped Classical
variable {I V : Type} [AddCommGroup V] [Module ℚ V]
variable {E : I → V →ₗ[ℚ] ℚ} {x : V} {S T : Finset I} {L D B n m : ℕ}
variable {A U : Finset (Finset I)}

def whole (E : I → V →ₗ[ℚ] ℚ) (A : Finset (Finset I)) (x : V) :=
  A.filter fun S => x ∈ vanishing E S

lemma General.whole_le (a : General E A) (e : x≠0) :
    (whole E A x).card ≤ finrank ℚ V := by
  apply le_trans (Nat.le_add_right _ _) (a _ (filter_subset ..) ⟨x,e,?_⟩)
  intro i p
  obtain ⟨T,y,z⟩ := mem_biUnion.mp p
  exact (mem_filter.mp y).2 i z

structure Blocks (E : I → V →ₗ[ℚ] ℚ) (S : Finset I) (L B : ℕ)
    (A : Finset (Finset I)) : Prop where
  general : General E A
  disjoint : Set.PairwiseDisjoint (A : Set (Finset I)) id
  sub : ∀ T ∈ A,T ⊆ S
  enough : ∀ T ∈ A,B ≤ T.card
  cap : ∀ T ∈ A,T.card ≤ B*(2*L)^finrank ℚ V
  clean : ∀ T ∈ A,Clean E L T
  one : ∀ T ∈ A,Has E {T}

lemma Blocks.total (b : Blocks E S L B A) :
    A.card * B ≤ (rows A).card ∧ rows A ⊆ S := by
  constructor
  · rw [rows,card_biUnion b.disjoint]
    simpa using sum_le_sum b.enough
  intro i p
  obtain ⟨T,y,z⟩ := mem_biUnion.mp p
  exact b.sub T y z

lemma Blocks.summand (b : Blocks E S L B A) (x : V) (T : Finset I) (m : T ∈ A) :
    2*L*(cut E T x).card ≤ T.card +
      if x ∈ vanishing E T then 2*L*(B*(2*L)^finrank ℚ V) else 0 := by
  split
  · exact le_add_left ((Nat.mul_le_mul_left _ ((card_filter_le ..).trans (b.cap T m))))
  next w => simpa using b.clean T m x w

#print axioms General.whole_le
#print axioms Blocks.total
#print axioms Blocks.summand
end
end SigmaFlatCover
