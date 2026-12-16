import SigmaOrbitRow
import SigmaJacobianPlaneAll

/-! Pass the two bracket conditions from generators to both linear spans. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
open SigmaJacobianPlane
open SigmaWeight (stable)
variable {L : SigmaWeight.Bracket F K} {S T : Set K} {u : K}

lemma mixed (L : SigmaWeight.Bracket F K)
    (h : ∀ x∈S,∀ y∈T,L.act x y∈Submodule.span F T) :
    ∀ x∈Submodule.span F S,∀ y∈Submodule.span F T,L.act x y∈Submodule.span F T := by
  intro x hx
  apply span_right
  intro y hy
  induction hx using Submodule.span_induction with
  | mem x t => exact h _ t _ hy
  | zero => rw [L.skew,map_zero,neg_zero]; exact Submodule.zero_mem _
  | add x z _ _ i j =>
    rw [L.skew,map_add,neg_add,L.skew y x,L.skew y z,neg_neg,neg_neg]
    exact Submodule.add_mem _ i j
  | smul a x _ i =>
    rw [L.skew,Derivation.map_smul,L.skew y x,smul_neg,neg_neg]
    exact Submodule.smul_mem _ _ i

variable {E H : Type} [Field E] [Field H] [Algebra K E] [Algebra H E]

lemma transfer (M : SigmaWeight.Bracket H E)
    (j : ∀ x y : K, M.act (algebraMap K E x) (algebraMap K E y) = algebraMap K E (L.act x y))
    (d : Action L V W) :
    Action M (Submodule.span H (algebraMap K E '' (V : Set K)))
      (Submodule.span H (algebraMap K E '' (W : Set K))) := by
  constructor
  · apply span_stable
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [j]
    exact Submodule.subset_span ⟨_,d.low _ hx _ hy,rfl⟩
  · exact Submodule.span_mono (Set.image_mono (show (V : Set K) ⊆ W from d.inc))
  apply mixed
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [j]
  exact Submodule.subset_span ⟨_,d.high _ hx _ hy,rfl⟩

#print axioms mixed
#print axioms transfer
end
end SigmaOrbit
