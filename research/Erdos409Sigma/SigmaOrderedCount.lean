import SigmaOrderedPrices

/-! If one more reading per row than the allowed height exponent survives, a positive power improvement in the diameter produces an aggregate contradiction. -/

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
variable {M h k D₀ : ℕ} {s : A → ℕ} {r z : I → ℕ} {y : J → ℕ}

lemma count (p : 0 < h) (w : 7*h ≤ k)
    {a i j : ℕ} (c : i ≤ k) (b : a ≤ 1) (l : (D₀+1)*k ≤ a + (i+j)) :
    (h:ℝ) ≤ (i:ℝ)*(1-(D₀:ℝ)*h) + h*j - h*(a*5) := by
  have p' : (1:ℝ) ≤ h := by exact_mod_cast p
  have w' : 7*(h:ℝ) ≤ k := by exact_mod_cast w
  have c' : (i:ℝ) ≤ k := by exact_mod_cast c
  have b' : (a:ℝ) ≤ 1 := by exact_mod_cast b
  have l' : ((D₀:ℝ)+1)*k ≤ a + ((i:ℝ)+j) := by exact_mod_cast l
  have n : (0:ℝ) ≤ h := by positivity
  linarith only [w',mul_le_mul_of_nonneg_left l' n,
    mul_le_mul_of_nonneg_left b' n,
    mul_le_mul_of_nonneg_left c' (show (0:ℝ) ≤ ((D₀:ℝ)+1)*h-1 by
      linarith only [p',mul_nonneg (Nat.cast_nonneg (α:=ℝ) D₀) n])]

lemma result (p : 0 < h) (w : 7*h ≤ k) (mp : 0 < M)
    (c : Fintype.card I ≤ k) (a : Fintype.card A ≤ 1)
    (l : (D₀+1)*k ≤ Fintype.card A + (Fintype.card I + Fintype.card J))
    (t : ∀ i,0 < z i ∧ z i^h * M ≤ (r i*M^D₀)^h) (g : ∀ j,M < y j)
    (b : ∀ i,M < r i) (u : ∀ p,0 < s p ∧ s p ≤ M^5) :
    log (M:ℝ) ≤ SigmaSaving.balance 1 s z r y := by
  have h0 : (0:ℝ) < h := by positivity
  apply le_of_mul_le_mul_left _ h0
  simp only [SigmaSaving.balance,Nat.cast_one,Real.log_one,zero_add]
  have m := Real.log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast mp)
  linarith only [mul_le_mul_of_nonneg_right (count p w c a l) m,diameters mp b t,
    mul_le_mul_of_nonneg_left (earnings mp g) h0.le,
    mul_le_mul_of_nonneg_left (prices u) h0.le]

#print axioms count
#print axioms result
end
end SigmaOrdered
