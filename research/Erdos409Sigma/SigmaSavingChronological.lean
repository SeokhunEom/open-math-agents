import SigmaSavingReplace

/-! The original transition charts have triangular differential on the chronologically chosen coordinates. -/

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

lemma retained [LinearOrder J] (Q : K) (z : I → K) (h : Coordinates (join s X q) d)
    (ok : ∀ j c,SigmaRank.point (q j) (a j) c ≠ 0)
    (u : ∀ i j, j ≤ i → d (.inr (.inr i)) (a j * q j^2) = 0)
    (c : J → Chart) :
    logdet d (charts s X z q a (some c)) = ∏ i,jac Q s X z q a (some c) i := by
  let P (j) := SigmaRank.point (q j) (a j) (c j)
  let M := slopes (d ∘ Sum.inr) (Sum.elim X P)
  have v (i j) : M (.inr i) (.inl j) = 0 := by
    have b : d (.inr (.inr i)) (X j) = 0 := by
      simpa [join] using h.dual (.inr (.inr i)) (.inr (.inl j))
    change d (.inr (.inr i)) (X j) / X j = 0
    rw [b,zero_div]
  have l (i j) : M.toBlocks₁₁ i j = if i=j then 1/X j else 0 := by
    have b : d (.inr (.inl i)) (X j) = if i=j then 1 else 0 := by
      simpa [join] using h.dual (.inr (.inl i)) (.inr (.inl j))
    change d (.inr (.inl i)) (X j) / X j = _
    rw [b]
    split <;> simp
  let f j := SigmaRank.factor (q j) (a j) (c j)/q j
  have eq (i j) (k : j ≤ i) : M.toBlocks₂₂ i j = if i=j then f j else 0 := by
    have b := SigmaRank.diff_point _ (ok j) (u i j k) (c j)
    unfold SigmaRank.ld at b
    rw [prime_dual h] at b
    change d (.inr (.inr i)) (P j)/P j = _
    unfold P
    rw [b]
    by_cases e : i = j <;> simp [e,f,div_eq_mul_inv]
  have t : M.toBlocks₂₂.IsUpperTriangular := by
    intro i j k
    rw [eq i j k.le]
    simp only [show i ≠ j from k.ne',↓reduceIte]
  have r : M.toBlocks₂₂.det = ∏ j,f j := by
    rw [Matrix.det_of_isUpperTriangular t]
    exact prod_congr rfl fun j _ => by rw [eq j j le_rfl]; simp
  rw [charts,front h,blocks M (Or.inr v),diag M.toBlocks₁₁ _ l,
    jac,Fintype.prod_sum_type,Fintype.prod_sum_type]
  refine congrArg (fun z => (∏ i, 1/s i)*((∏ i,1/X i)*z)) ?_
  convert! r using 2

#print axioms retained
end
end SigmaSaving
