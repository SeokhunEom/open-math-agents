import SigmaSavingBlocks

/-! Separate the shared parameters in the Jacobian and identify the rows dual to the initial states and transition primes. -/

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

omit [Fintype A] [Fintype I] [Fintype J] in
lemma root_dual (h : Coordinates (join s X q) d) (i : I) (j : J) :
    d (.inr (.inl i)) (q j) = 0 := by
  simpa only [join,Sum.elim_inr,reduceCtorEq,Sum.inr.injEq,↓reduceIte] using
    h.dual (.inr (.inl i)) (.inr (.inr j))

omit [Fintype A] [Fintype I] [Fintype J] in
lemma prime_dual (h : Coordinates (join s X q) d) (i j : J) :
    d (.inr (.inr i)) (q j) = if i=j then 1 else 0 := by
  simpa only [join,Sum.elim_inr,Sum.inr.injEq] using
    h.dual (.inr (.inr i)) (.inr (.inr j))

lemma front (h : Coordinates (join s X q) d) (x : I → K) (y : J → K) :
    logdet d (join s x y) = (∏ i, 1/s i) *
      (slopes (d ∘ Sum.inr) (Sum.elim x y)).det := by
  let M := slopes d (join s x y)
  have z (j : I ⊕ J) (i : A) : M (.inr j) (.inl i) = 0 := by
    have w : d (.inr j) (s i) = 0 := by
      simpa only [join,Sum.elim_inl,reduceCtorEq,↓reduceIte] using h.dual (.inr j) (.inl i)
    change d (.inr j) (s i) / s i = 0
    rw [w,zero_div]
  have t (i j) : M.toBlocks₁₁ i j = if i=j then 1/s j else 0 := by
    have w : d (.inl i) (s j) = if i=j then 1 else 0 := by
      simpa only [join,Sum.elim_inl,Sum.inl.injEq] using h.dual (.inl i) (.inl j)
    change d (.inl i) (s j) / s j = _
    rw [w]
    split <;> simp
  have g := blocks M (Or.inr z)
  rw [diag M.toBlocks₁₁ _ t] at g
  rw [slopes_det]
  convert! g using 3

#print axioms root_dual
#print axioms prime_dual
#print axioms front
end
end SigmaSaving
