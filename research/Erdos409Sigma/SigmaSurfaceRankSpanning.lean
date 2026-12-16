import SigmaSurfaceRankSeed

/-! Extend the three independent entries to a maximal family of at most nineteen. -/

namespace SigmaSurfaceRank
noncomputable section
open Filter Finset Module
open scoped Classical
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaProjection (tuple)
variable {K L : Type} [Field K] [Field L] [Algebra K L] {x : Bool → L} {m : ℕ}
variable {f : Fin m → L} {S : Set L}

theorem spanning [CharZero L] (a : AlgebraicIndependent K x) (b : (1:L)∈S) (w : ∀ i,x i∈S)
    (e : ∀ f : Fin 18 → L,(∀ j,f j∈S) → (∃ j,f j=1) →
      ¬LinearIndependent K (tuple f x)) :
    ∃ W : Finset L,W.card ≤ 19 ∧ (∀ z∈W,z∈S) ∧ S ⊆ Submodule.span K (W : Set L) := by
  by_contra g
  have h (n : ℕ) (y : n≤17) : ∃ f : Fin (n+1) → L,(∀ j,f j∈S) ∧
      (∃ j,f j=1) ∧ LinearIndependent K (tuple f x) := by
    induction n with
    | zero => exact ⟨fun _ => 1,fun _ => b,⟨0,rfl⟩,seed a⟩
    | succ n ih =>
      obtain ⟨f,k,⟨j,c⟩,t⟩ := ih (by omega)
      have v : ¬S ⊆ Submodule.span K (Set.range (tuple f x)) := by
        intro p
        apply g
        refine ⟨univ.image (tuple f x),?_,?_,by simpa using p⟩
        · apply card_image_le.trans
          rw [card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool]
          omega
        · intro z r
          obtain ⟨i,_,rfl⟩ := mem_image.mp r
          rcases i with i|b
          · exact k i
          exact w b
      obtain ⟨z,r,u⟩ := Set.not_subset.mp v
      refine ⟨Fin.cons z f,?_,⟨j.succ,by simpa using c⟩,augment t u⟩
      intro i
      cases i using Fin.cases with
      | zero => exact r
      | succ i => simpa using k i
  obtain ⟨f,k,j,t⟩ := h 17 le_rfl
  exact e f k j t

#print axioms spanning
end
end SigmaSurfaceRank
