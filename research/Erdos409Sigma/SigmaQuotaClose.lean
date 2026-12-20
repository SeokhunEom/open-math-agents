import SigmaQuotaDegree

/-! A single interval of prime sizes controls each logarithmic height and each allowed rational direction. -/

namespace SigmaQuota
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta hiding ratio
open scoped Classical
open ArithmeticJacobian
open SigmaUltralog hiding source
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaPlace SigmaVolumeTest
open SigmaSpin (Vanishes local_unit)
open SigmaLocalization (valuation)
open SigmaLookup (rate rate_top)
open SigmaContact (source output G)
open SigmaIncline (Admits Mode local_price lift_options point ratio Split earn)
open SigmaPitch (enlarge Pays)
open SigmaEcho (Response Low Control Data Motion)
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {u : Ultrafilter ℕ} {M a q r y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {x z w s : U u} {H E : IntermediateField ℚ (U u)}
variable {D : Derivation ℚ (U u) (U u)} {ε C : ℝ}

lemma narrow (l : Tendsto M u atTop) (p : ∀ᶠ i in u,M i≤ q i)
    (g : ∀ᶠ i in u,q i^degree≤ M i^(degree+1)) : SigmaEcho.band u M q := by
  filter_upwards [p,g,l.eventually (eventually_gt_atTop 0)] with i j e t
  have n : 0< q i := t.trans_le j
  have a := weaken t degree_pos floor_degree e
  have w := Real.log_le_log (by positivity : 0<(q i:ℝ)^1000)
    (show (q i:ℝ)^1000≤(M i:ℝ)^(1000+1:ℕ) by exact_mod_cast a)
  rw [Real.log_pow,Real.log_pow] at w
  unfold rate
  push_cast at w
  linarith only [w]

def Close (u : Ultrafilter ℕ) (M a q r : ℕ → ℕ) :=
  ∀ᶠ i in u,M i≤ a i ∧ M i≤ q i ∧ M i≤ r i ∧
    a i^degree≤ M i^(degree+1) ∧ q i^degree≤ M i^(degree+1) ∧ r i^degree≤ M i^(degree+1)

#print axioms narrow
#print axioms Close
end
end SigmaQuota
