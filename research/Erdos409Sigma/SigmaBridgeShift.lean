import SigmaBridgeCharts

/-! At divisors of the modulus the original affine-column identity applies. -/

namespace SigmaBridge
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
open SigmaSaving (Axis join rat multipliers balance shared large_unit swap_root profit columns
  root_dual prime_dual front blocks slopes_det diag roots)
open SigmaTall (Chart point factor Cell)
open SigmaUltralog (Z N)
variable {A I K : Type} [Field K] [CharZero K] [Fintype A] [Fintype I]
variable {s : A → K} {X g z q a : I → K} {Q : K}
variable {d : Axis A I I → Derivation ℚ K K}

lemma replaced (g a : I → K) (h : Coordinates (join s X q) d)
    (u : ∀ i j, d (.inr (.inl i)) (z j) = if i=j then 1/Q else 0) :
    logdet d (charts s X z q a none) = ∏ i,jac Q s X g z q a none i := by
  exact SigmaSaving.replaced (a:=a) h u

#print axioms replaced
end
end SigmaBridge
