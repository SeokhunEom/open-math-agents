import SigmaFlatCoverBound

/-! A capture of the union bounds the number of blocks independently of their sizes up to the trimming loss. -/

namespace SigmaFlatCover
noncomputable section
open Finset Filter Module
open scoped Classical
variable {I V : Type} [AddCommGroup V] [Module ℚ V]
variable {E : I → V →ₗ[ℚ] ℚ} {x : V} {S T : Finset I} {L D B n m : ℕ}
variable {A U : Finset (Finset I)}

def limit (L D : ℕ) := D * (2*L*(2*L)^D)

lemma piecewise (E : I → V →ₗ[ℚ] ℚ) (A : Finset (Finset I)) (x : V) :
    (cut E (rows A) x).card ≤ ∑ T ∈ A,(cut E T x).card := by
  apply le_trans _ (card_biUnion_le (s:=A) (t:=fun T => cut E T x))
  apply card_le_card
  intro i p
  obtain ⟨v,w⟩ := mem_filter.mp p
  obtain ⟨T,t,h⟩ := mem_biUnion.mp v
  exact mem_biUnion.mpr ⟨T,t,mem_filter.mpr ⟨h,w⟩⟩

lemma Blocks.estimate (b : Blocks E S L B A) (e : x≠0) :
    2*L*(cut E (rows A) x).card ≤ (rows A).card + limit L (finrank ℚ V)*B := by
  apply (Nat.mul_le_mul_left _ (piecewise E A x)).trans
  rw [mul_sum]
  apply le_trans (sum_le_sum (b.summand x))
  rw [sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,rows,card_biUnion b.disjoint]
  apply Nat.add_le_add_left
  exact (Nat.mul_le_mul_right _ (b.general.whole_le e)).trans_eq (by unfold limit;ring)

lemma Blocks.count (b : Blocks E S L B A) (e : x≠0)
    (h : (rows A).card < L*(cut E (rows A) x).card) :
    A.card < limit L (finrank ℚ V) := by
  have d := b.estimate e
  rw [mul_assoc] at d
  have a := b.total.1
  by_contra! g
  have w := Nat.mul_le_mul_right B g
  omega

#print axioms piecewise
#print axioms Blocks.estimate
#print axioms Blocks.count
end
end SigmaFlatCover
