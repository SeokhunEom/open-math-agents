import SigmaFlatCoverCount
import SigmaFlatCoverMore

/-! A hereditary positive fraction on a hyperplane gives a constant size list after a constant enlargement of the exceptional set. -/

namespace SigmaFlatCover
noncomputable section
open Finset Filter Module
open scoped Classical
variable {I V : Type} [AddCommGroup V] [Module ℚ V]
variable {E : I → V →ₗ[ℚ] ℚ} {x : V} {S T : Finset I} {L D B n m : ℕ}
variable {A U : Finset (Finset I)}

lemma empty_blocks [FiniteDimensional ℚ V] : Blocks E S L B ∅ := by
  refine ⟨?_,by simp,by simp,by simp,by simp,by simp,by simp⟩
  intro U v _
  rw [subset_empty.mp v,card_empty,zero_add]
  exact Submodule.finrank_le _

theorem cover [FiniteDimensional ℚ V] (l : 0 < L) (p : 0 < B)
    (h : ∀ T ⊆ S,B ≤ T.card → ∃ x : V,x≠0 ∧ T.card < L*(cut E T x).card) :
    ∃ W : Finset V,W.card ≤ 2^(limit L (finrank ℚ V)+1) ∧ 0 ∉ W ∧
      (Uncovered E S W).card < B*(2*L)^finrank ℚ V := by
  by_contra! v
  let n := limit L (finrank ℚ V)+1
  have t : ∀ i ≤ n,∃ A : Finset (Finset I),A.card=i ∧ Blocks E S L B A := by
    intro i y
    induction i with
    | zero => exact ⟨∅,card_empty,empty_blocks⟩
    | succ i ih =>
      obtain ⟨A,r,b⟩ := ih (by omega)
      obtain ⟨T,w,j⟩ := b.more l p h (fun W a z =>
        v W (a.trans (Nat.pow_le_pow_right (by decide) (by rw [r]; exact (Nat.le_succ _).trans y))) z)
      exact ⟨_,by rw [card_insert_of_notMem w,r],j⟩
  obtain ⟨A,a,b⟩ := t n le_rfl
  have g : B ≤ (rows A).card := (Nat.le_mul_of_pos_left _ (by rw [a]; exact Nat.succ_pos _)).trans b.total.1
  obtain ⟨x,e,d⟩ := h _ b.total.2 g
  have m := b.count e d
  unfold n at a
  omega

#print axioms empty_blocks
#print axioms cover
end
end SigmaFlatCover
