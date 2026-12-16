import SigmaSavingDual

/-! Compute the determinant after replacing the initial state by a divided affine expression in that state and the transition primes. -/

namespace SigmaSaving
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
variable {A I J K : Type} [Field K] [CharZero K]
variable [Fintype I] [Fintype J]
open SigmaRank (Chart)
variable [Fintype A] {s : A → K} {X z : I → K} {q a : J → K} {Q : K}
variable {d : Axis A I J → Derivation ℚ K K}

lemma replaced (h : Coordinates (join s X q) d)
    (u : ∀ i j, d (.inr (.inl i)) (z j) = if i=j then 1/Q else 0) :
    logdet d (charts s X z q a none) = ∏ i,jac Q s X z q a none i := by
  let M := slopes (d ∘ Sum.inr) (Sum.elim z q)
  have v (i j) : M (.inl i) (.inr j) = 0 := by
    change d (.inr (.inl i)) (q j) / q j = 0
    rw [root_dual h,zero_div]
  have l (i j) : M.toBlocks₁₁ i j = if i=j then 1/(Q*z j) else 0 := by
    change d (.inr (.inl i)) (z j) / z j = _
    rw [u]
    split
    · ring
    rw [zero_div]
  have r (i j) : M.toBlocks₂₂ i j = if i=j then 1/q j else 0 := by
    change d (.inr (.inr i)) (q j) / q j = _
    rw [prime_dual h]
    split <;> simp
  rw [charts,front h,blocks M (Or.inl v),diag M.toBlocks₁₁ _ l,diag M.toBlocks₂₂ _ r,
    jac,Fintype.prod_sum_type,Fintype.prod_sum_type]
  rfl

#print axioms replaced
end
end SigmaSaving
