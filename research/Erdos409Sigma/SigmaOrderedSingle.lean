import SigmaOrderedGap

/-! When the anchor is constant it contributes no coordinate. A single row already gives a strict rank bound. -/

namespace SigmaOrdered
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
variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
variable {D₀ M h k : ℕ} {s : A → ℕ} {r z : I → ℕ} {y : J → ℕ}

lemma single (p : 0 < h) (mp : 0 < M)
    (c : Fintype.card I ≤ 1) (a : Fintype.card A = 0)
    (l : D₀+1 ≤ Fintype.card I + Fintype.card J)
    (t : ∀ i,0 < z i ∧ z i^h*M ≤ (r i*M^D₀)^h) (g : ∀ j,M < y j)
    (b : ∀ i,M < r i) (s : A → ℕ) :
    (1/(h:ℝ))*log (M:ℝ) ≤ SigmaSaving.balance 1 s z r y := by
  have h0 : (0:ℝ) < h := by positivity
  apply le_of_mul_le_mul_left _ h0
  have := Fintype.card_eq_zero_iff.mp a
  simp only [SigmaSaving.balance,Nat.cast_one,Real.log_one,zero_add,sum_of_isEmpty,
    sub_zero,←mul_assoc,mul_one_div_cancel h0.ne']
  have m := Real.log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast mp)
  have w : (1:ℝ) ≤ (Fintype.card I:ℝ)*(1-(D₀:ℝ)*h) + (h:ℝ)*Fintype.card J := by
    have j : (D₀:ℝ)+1 ≤ (Fintype.card I:ℝ)+Fintype.card J := by exact_mod_cast l
    have k : (Fintype.card I:ℝ) ≤ 1 := by exact_mod_cast c
    have p' : (1:ℝ) ≤ h := by exact_mod_cast p
    have n : 0 ≤ ((D₀:ℝ)+1)*h-1 := by
      linarith only [p',mul_nonneg (Nat.cast_nonneg (α:=ℝ) D₀) h0.le]
    linarith only [mul_le_mul_of_nonneg_left k n,mul_le_mul_of_nonneg_left j h0.le]
  linarith only [mul_le_mul_of_nonneg_right w m,diameters mp b t,
    mul_le_mul_of_nonneg_left (earnings mp g) h0.le]

#print axioms single
end
end SigmaOrdered
