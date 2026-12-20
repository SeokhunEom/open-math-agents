import SigmaQuotaFour
import SigmaQuotaAdditional

/-! A row without sufficient income has small slope, and no extra chart can earn a full prime. -/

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
variable (h : Row H D a q r)
include h

lemma Row.slope_low (e : ¬Wins M H D ε) : Low u M ε (slope D r) := by
  by_contra t
  unfold Low at t
  have a := Ultrafilter.eventually_not.mpr t
  apply e
  apply h.assemble h.mq h.qnz (h.normed.trans_ne one_ne_zero)
  filter_upwards [a,SigmaIncline.earned (slope D r) h.good] with i w p
  exact ⟨_,lt_of_not_ge w,extend p _ _⟩

lemma Row.paid (l : Tendsto M u atTop) (e : ε<1) (b : ∀ᶠ i in u,M i≤ y i)
    (g : x∈H) (n : x≠0) (m : ld D x≠0) (p : Pays u y x (ld D x)) :
    Wins M H D ε := by
  apply h.assemble g n m
  filter_upwards [SigmaPitch.enhance (slope D r) h.good p,b,
    l.eventually (eventually_gt_atTop 0),(rate_top l).eventually (eventually_gt_atTop 0)]
    with i t w u v
  refine ⟨_,?_,t⟩
  exact (mul_lt_of_lt_one_left v e).trans_le (Real.log_le_log (by exact_mod_cast u)
    (by exact_mod_cast w))

#print axioms Row.slope_low
#print axioms Row.paid
end
end SigmaQuota
