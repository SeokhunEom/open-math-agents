import SigmaCofactorCompact

/-! As the integer exponent grows, the cofactor cutoff converges to the log N cutoff. -/

namespace SigmaCofactor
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
open SigmaGenericPair (pair atPoint column evaluate)
open SigmaLookup (Short Small)
open SigmaLong (eqn eqn_bi)
open SigmaAtlas (Bidegree)
open SigmaRigidPaths (OnAny)
open Polynomial
variable {u : Ultrafilter ℕ} {N q a : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {c : ℕ → J} {h k m n : ℕ}
open SigmaTables (Broad atIndex input)
open SigmaSieve (Chain)
open SigmaOrbit (boundedHeight)
variable {A Q : ℕ → ℕ → ℕ} {j : ℕ}

lemma small_height {d : ℕ → ℕ} (l : Tendsto N u atTop)
    (g : Tendsto d u atTop) (p : ∀ᶠ i in u,0<a i)
    (h : ∀ᶠ i in u,a i ^ d i ≤ N i ^ (d i + 1)) :
    boundedHeight l (rate N) (variableAt u a) := by
  refine ⟨nat_mem l a,fits_mk.mpr ?_⟩
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  filter_upwards [p,h,l.eventually (eventually_ge_atTop 1),g.eventually
    (eventually_ge_atTop k),g.eventually (eventually_gt_atTop 0)] with i pi hi ni ki di
  have b : (1:ℝ) ≤ d i * ε := by
    exact ((div_lt_iff₀ he).mp (hk.trans_le (by exact_mod_cast ki))).le
  have e : 1 ≤ (N i:ℝ) := by exact_mod_cast ni
  have z : (a i:ℝ) ^ d i ≤ (N i:ℝ) ^ (d i+1) := by exact_mod_cast hi
  have t := Real.log_le_log (by positivity) z
  rw [Real.log_pow,Real.log_pow] at t
  push_cast at t
  rw [log_nat pi.ne',rate]
  apply le_of_mul_le_mul_left _ (show 0<(d i:ℝ) by exact_mod_cast di)
  linarith only [t,mul_le_mul_of_nonneg_right b (Real.log_nonneg e)]

#print axioms small_height
end
end SigmaCofactor
