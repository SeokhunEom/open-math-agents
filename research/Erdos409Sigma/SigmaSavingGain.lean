import SigmaSavingOrder

/-! Translate the strict power margin and the size of the selected modulus into a logarithmic gain on each row. -/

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
open SigmaUltralog (N Z N_add N_mul)
open SigmaRank (nextVal Run)
variable {u : Ultrafilter ℕ} {A I R : Type} {m : ℕ}
variable {M Q D X r : ℕ} {y : R → ℕ}

lemma gain [Fintype R] (b : 0 < Q) (c : Q ≤ M)
    (xp : 0 < X) (rp : 0 < r) (yp : ∀ j,0 < y j)
    (w : M^(2*D) ≤ Q^(2*D+1))
    (e : X^D*M ≤ (M*r*∏ j,y j)^D) :
    log (M:ℝ) ≤ (2*(D:ℝ))*(log (Q:ℝ)+log (r:ℝ)-log (X:ℝ)+∑ j,log (y j:ℝ)) := by
  have mp := b.trans_le c
  have y0 (j : R) : (y j:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (yp j).ne'
  have t := Real.log_le_log (show (0:ℝ) < (X:ℝ)^D*M by positivity)
    (show (X:ℝ)^D*M ≤ ((M:ℝ)*r*∏ j,(y j:ℝ))^D by exact_mod_cast e)
  have k := Real.log_le_log (show (0:ℝ) < (M:ℝ)^(2*D) by positivity)
    (show (M:ℝ)^(2*D) ≤ (Q:ℝ)^(2*D+1) by exact_mod_cast w)
  have v := Real.log_le_log (show (0:ℝ) < (Q:ℝ) by positivity)
    (show (Q:ℝ) ≤ M by exact_mod_cast c)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Real.log_mul (by positivity) (prod_ne_zero_iff.mpr (fun i _ => y0 i)),
    Real.log_mul (by positivity) (by positivity),Real.log_prod (fun i _ => y0 i)] at t
  rw [Real.log_pow,Real.log_pow] at k
  push_cast at k
  linarith

#print axioms gain
end
end SigmaSaving
