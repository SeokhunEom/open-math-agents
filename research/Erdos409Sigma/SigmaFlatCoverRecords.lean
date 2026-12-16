import SigmaFlatCoverEvaluation

/-! Apply concentration to every subset and obtain a constant number of hypersurfaces for distinct records. -/

namespace SigmaFlatCover
noncomputable section
open Finset Filter Module MvPolynomial
open scoped Classical
open SigmaSaving (entries Margin Equation initial states representatives agree present four)
open SigmaSieve (Chain)
open SigmaPaint (point)
variable {I : Type} {m d K L M D : ℕ}

theorem covering (mp : 0 < m) (dp : 0 < D) :
    ∃ K d L : ℕ, 0 < K ∧ 0 < L ∧ ∀ᶠ M : ℕ in atTop,
      ∀ {I : Type} [Fintype I] (q a : I → ℕ → ℕ),
        (∀ i,Margin m D M (q i) (a i)) →
        Function.Injective (fun i => entries m (q i) (a i)) →
        ∃ (R : Finset I) (V : Finset (Equation m)),
          R.card^(K+1) < M^K ∧ V.card ≤ L ∧
          (∀ p ∈ V,p ≠ 0 ∧ p ∈ restrictDegree _ ℚ d) ∧
          ∀ i,i ∈ R ∨ ∃ p ∈ V,aeval (point (entries m (q i) (a i))) p = 0 := by
  obtain ⟨K,d,L,_,t⟩ := SigmaSaving.concentration mp dp
  refine ⟨2*K+1,d,lengthBound m d (L+1),by omega,by unfold lengthBound;positivity,?_⟩
  filter_upwards [t,allowance K ((2*(L+1))^size m d)] with M f g
  intro I inst q a e v
  obtain ⟨W,l,z,h⟩ := group q a (Nat.succ_pos L) (SigmaSaving.removal q a e v f univ)
  refine ⟨_,W.image Subtype.val,(Nat.pow_le_pow_left h.le _).trans_lt g,
    card_image_le.trans l,?_,?_⟩
  · intro p j
    obtain ⟨x,r,rfl⟩ := mem_image.mp j
    exact ⟨fun b => z ((show x=0 from Subtype.ext b) ▸ r),x.property⟩
  intro i
  by_cases y : ∀ x ∈ W,evaluation m d q a i x ≠ 0
  · exact Or.inl (mem_filter.mpr ⟨mem_univ i,y⟩)
  push Not at y
  obtain ⟨x,r,w⟩ := y
  exact Or.inr ⟨_,mem_image_of_mem _ r,w⟩

#print axioms covering
end
end SigmaFlatCover
