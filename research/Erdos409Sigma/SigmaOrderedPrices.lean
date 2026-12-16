import SigmaOrderedTransitions

/-! Lower and upper bounds for the three coordinate blocks when the initial states lie close to a common anchor. -/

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

lemma earnings (mp : 0 < M) (g : ∀ j,M < y j) :
    (Fintype.card J:ℝ)*log (M:ℝ) ≤ ∑ j,log (y j:ℝ) := by
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    (sum_le_sum (s:=univ) fun j _ => SigmaUltralog.log_le_nat mp (g j).le)

lemma prices (u : ∀ p,0 < s p ∧ s p ≤ M^5) :
    ∑ p,log (s p:ℝ) ≤ (Fintype.card A:ℝ)*(5*log (M:ℝ)) := by
  have t := sum_le_sum (s:=univ) fun p _ => SigmaUltralog.log_le_nat (u p).1 (u p).2
  simpa only [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,sum_const,card_univ,nsmul_eq_mul] using t

lemma diameters (mp : 0 < M) (b : ∀ i,M < r i)
    (t : ∀ i,0 < z i ∧ z i^h * M ≤ (r i*M^D₀)^h) :
    (Fintype.card I:ℝ)*((1-(D₀:ℝ)*h)*log (M:ℝ)) ≤
      (h:ℝ)*∑ i,(log (r i:ℝ)-log (z i:ℝ)) := by
  have l (i : I) : (1-(D₀:ℝ)*h)*log (M:ℝ) ≤
      (h:ℝ)*(log (r i:ℝ)-log (z i:ℝ)) := by
    obtain ⟨p,v⟩ := t i
    have a := SigmaUltralog.log_le_nat (Nat.mul_pos (pow_pos p _) mp) v
    have k := mp.trans (b i)
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
      Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow,Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity),Nat.cast_pow,Real.log_pow] at a
    linarith only [a]
  simpa only [sum_const,card_univ,nsmul_eq_mul,←mul_sum] using
    (sum_le_sum (s:=univ) fun i _ => l i)

#print axioms earnings
#print axioms prices
#print axioms diameters
end
end SigmaOrdered
