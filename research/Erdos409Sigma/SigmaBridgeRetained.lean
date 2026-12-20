import SigmaBridgeCharts

/-! With the common parameters fixed, the two unshifted diagonal blocks factor independently. -/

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

lemma retained (Q : K) (z : I → K) (h : Coordinates (join s X q) d)
    (ok : ∀ j (c : Chart width),point (q j) (a j) c ≠ 0)
    (u : ∀ i j,d (.inr (.inr i)) (a j * q j^2) = 0)
    (w : ∀ i j,d (.inr (.inl i)) (a j * q j^2) = if i=j then g j else 0)
    (c : (I → Bool) × (I → Chart width)) :
    logdet d (charts s X z q a (some c)) = ∏ i,jac Q s X g z q a (some c) i := by
  let P j := point (q j) (a j) (c.2 j)
  let R j := pick (X j) (a j) (q j) (c.1 j)
  let M := SigmaSaving.slopes (d ∘ Sum.inr) (Sum.elim R P)
  have v (i j) : M (.inr i) (.inl j) = 0 := by
    have b : d (.inr (.inr i)) (X j) = 0 := by
      simpa [SigmaSaving.join] using h.dual (.inr (.inr i)) (.inr (.inl j))
    change d (.inr (.inr i)) (R j) / R j = 0
    unfold R pick
    split <;> simp only [u,b,zero_div]
  have l (i j) : M.toBlocks₁₁ i j = if i=j then cost (X j) (g j) (a j) (q j) (c.1 j) else 0 := by
    have b : d (.inr (.inl i)) (X j) = if i=j then 1 else 0 := by
      simpa [SigmaSaving.join] using h.dual (.inr (.inl i)) (.inr (.inl j))
    change d (.inr (.inl i)) (R j) / R j = _
    unfold R pick cost
    split <;> simp only [w,b] <;> split <;> simp
  let f j := SigmaTall.factor (q j) (a j) (c.2 j)/q j
  have r (i j) : M.toBlocks₂₂ i j = if i=j then f j else 0 := by
    have b := SigmaTall.diff_point _ (ok j) (u i j) (c.2 j)
    unfold SigmaRank.ld at b
    rw [prime_dual h] at b
    change d (.inr (.inr i)) (P j)/P j = _
    unfold P
    rw [b]
    by_cases e : i=j <;> simp [e,f,div_eq_mul_inv]
  rw [charts,front h,blocks M (Or.inr v),diag M.toBlocks₁₁ _ l,
    diag M.toBlocks₂₂ _ r,jac,Fintype.prod_sum_type,Fintype.prod_sum_type]
  rfl

#print axioms retained
end
end SigmaBridge
