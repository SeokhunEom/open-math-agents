import SigmaQuotaPrime

/-! The unit chart at a point or at its translate detects every failure to preserve the local ring. -/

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

lemma Row.localize (l : Tendsto M u atTop) (e : ε<1) (py : ∀ᶠ i in u,(y i).Prime)
    (b : ∀ᶠ i in u,M i≤ y i) (a₀ : ¬Wins M H D ε) :
    ∀ x∈H,x∈place u y → D x∈place u y := by
  intro x g v
  by_contra t
  have z (w : U u) (k : w∈H) (i : invertible u y w) (p : D w=D x) : False := by
    have n : ld D w∉place u y := by
      intro f
      have d := mul_mem f i.2.1
      rw [ld,div_mul_cancel₀ _ i.1,p] at d
      exact t d
    exact a₀ (h.paid l e b k i.1 (SigmaPitch.nonzero n) (SigmaPitch.unit_price py i n))
  by_cases j : Vanishes u y x
  · refine z (x+1) (add_mem g (one_mem _)) ?_ (by rw [map_add,D.map_one_eq_zero,add_zero])
    apply (local_unit py (add_mem v (one_mem _))).mp
    intro a
    have d := sub_mem (show (x+1)/N u y∈place u y from a)
      (show x/N u y∈place u y from j)
    rw [←sub_div,add_sub_cancel_left,one_div] at d
    exact no_inverse py d
  exact z x g ((local_unit py v).mp j) rfl

#print axioms Row.localize
end
end SigmaQuota
