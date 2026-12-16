import SigmaPivotsNet

/-! The lower diagonal block of the logarithmic derivative is diagonal even when each row makes its own choice. -/

namespace SigmaPivots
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
open SigmaSaving (slopes blocks diag slopes_det)
variable {A I K : Type} [Field K] [CharZero K]
variable [Fintype I] [Fintype A]
variable {s : A → K} {x y b t : I → K} {d : A ⊕ I → Derivation ℚ K K}

lemma diagonal (h : Coordinates (Sum.elim s x) d)
    (e : ∀ i j,d (.inr i) (y j) = if i=j then b j/t j else 0) (f : I → Bool) :
    logdet d (chart s x y f) = ∏ i,jac s x y b t f i := by
  let M := slopes d (chart s x y f)
  have z (j : I) (i : A) : M (.inr j) (.inl i) = 0 := by
    have w : d (.inr j) (s i) = 0 := by
      simpa only [Sum.elim_inl,reduceCtorEq,↓reduceIte] using h.dual (.inr j) (.inl i)
    change d (.inr j) (s i) / s i = 0
    rw [w,zero_div]
  have l (i j) : M.toBlocks₁₁ i j = if i=j then jac s x y b t f (.inl j) else 0 := by
    have w : d (.inl i) (s j) = if i=j then 1 else 0 := by
      simpa only [Sum.elim_inl,Sum.inl.injEq] using h.dual (.inl i) (.inl j)
    change d (.inl i) (s j) / s j = _
    rw [w]
    split <;> simp [jac]
  have r (i j) : M.toBlocks₂₂ i j = if i=j then jac s x y b t f (.inr j) else 0 := by
    have w : d (.inr i) (x j) = if i=j then 1 else 0 := by
      simpa only [Sum.elim_inr,Sum.inr.injEq] using h.dual (.inr i) (.inr j)
    change d (.inr i) (switch (x j) (y j) (f j)) / switch (x j) (y j) (f j) = _
    cases a : f j <;> simp only [jac,Sum.elim_inr,switch,weight,a,e,w,Bool.false_eq_true,↓reduceIte] <;>
      split <;> simp
  rw [slopes_det,Fintype.prod_sum_type]
  have b' := blocks M (Or.inr z)
  rw [diag M.toBlocks₁₁ _ l,diag M.toBlocks₂₂ _ r] at b'
  convert! b' using 3

#print axioms diagonal
end
end SigmaPivots
