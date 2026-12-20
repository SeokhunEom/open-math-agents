import SigmaQuotaFour
import SigmaQuotaAdditional

/-! When differentiation increases height beyond the allowance, the violating element itself supplies a chart. -/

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

lemma Row.control (e : ¬Wins M H D ε) (ep : 0≤ε) :
    Control M ε H.toSubfield D := by
  intro x hx
  by_cases nx : x=0
  · subst x
    rw [map_zero]
    filter_upwards with i
    linarith only [height_nonneg ((0:U u).rep i),mul_nonneg ep
      (show 0≤ rate M i from Real.log_natCast_nonneg _)]
  by_cases nd : D x=0
  · rw [nd]
    filter_upwards [eventually_rep_mk u (0:ℕ → ℚ)] with i k
    rw [map_zero,Pi.zero_apply] at k
    rw [k,height_zero]
    exact add_nonneg (mul_nonneg (by norm_num) (height_nonneg _))
      (mul_nonneg ep (Real.log_natCast_nonneg _))
  by_contra t
  have nt := Ultrafilter.eventually_not.mpr t
  have m : D x=ld D x*x := (div_mul_cancel₀ _ nx).symm
  apply e
  apply h.assemble hx nx (div_ne_zero nd nx)
  filter_upwards [nt,SigmaPitch.multiply m,away nx,additional h.good nx (slope D r) (ld D x)]
    with i k eq n f
  refine ⟨_,?_,f⟩
  have g := height_mul_le ((ld D x).rep i) (x.rep i)
  rw [eq] at g
  have a := cost_pow n 1
  rw [pow_one] at a
  linarith only [k,g,a,height_nonneg (x.rep i)]

#print axioms Row.control
end
end SigmaQuota
