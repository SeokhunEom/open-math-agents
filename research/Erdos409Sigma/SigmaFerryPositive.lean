import SigmaFortResult
import SigmaFerryStationary

/-! Every fresh prime split over the field of negligible heights contributes a strictly positive amount. -/

namespace SigmaFerry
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
open SigmaQuota (line Wins Row slope)
open SigmaLookup (Base)
open SigmaBeam (Observation)
variable {w₀ : ℕ}

lemma Step.positive (g : Step u M a q r y b) (l : Tendsto M u atTop) (k : Fresh E a q r)
    (h : Row (line E (N u q)) D a q r) (f : ∀ t∈E,D t=0)
    (t : (Base l : Set (U u))⊆E) : ∃ ε : ℝ,0<ε ∧ Wins M (line E (N u q)) D ε := by
  by_contra! no
  have e : slope D r∈Base l :=
    mem_little.mpr fun δ hd => h.slope_low (no δ hd)
  exact no (1/2) (by norm_num) (g.stationary l k h f (f _ (t e)) (by norm_num))

theorem active (g : Step u M a q r y b) (l : Tendsto M u atTop)
    (t : (Base l : Set (U u))⊆E) (k : Fresh E a q r) : SigmaFort.Active l E (N u q) := by
  obtain ⟨D,f,n⟩ := k.normalize
  have h := g.row k f n
  obtain ⟨ε,e,w⟩ := g.positive l k h f t
  exact ⟨g.short l,h.qnz,D,ε,f,n,e,w.earns⟩

#print axioms Step.positive
#print axioms active
end
end SigmaFerry
