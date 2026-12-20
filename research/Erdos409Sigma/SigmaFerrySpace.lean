import SigmaBeamChoice
import SigmaQuotaZero

/-! A new natural number must diverge along the ultrafilter. Polynomial bounds give the required height control. -/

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

lemma diverges (e : N u q∉E.acl) : Tendsto q u atTop := by
  apply tendsto_atTop.2
  intro t
  have g (m : ℕ) : ∀ᶠ i in u,q i≠m := by
    apply Ultrafilter.eventually_not.mpr
    intro k
    apply e
    have h : N u q=(m:U u) := by
      unfold N
      let j := (liftQ u).comp (Pi.constRingHom ℕ ℚ)
      rw [←map_natCast j m]
      apply mk_eq_mk.mpr
      exact k.mono fun _ f => congrArg Nat.cast f
    rw [h]
    exact E.acl.natCast_mem _
  have h₀ : ∀ᶠ i in u,∀ m∈Finset.range t,q i≠m :=
    (Filter.eventually_all_finset _).mpr fun m _ => g m
  filter_upwards [h₀] with i k
  exact le_of_not_gt fun h => k (q i) (Finset.mem_range.mpr h) rfl

lemma bounded (l : Tendsto M u atTop) (k : ∀ᶠ i in u,0< q i ∧ q i≤ M i^w₀) :
    N u q∈small (rate_top l) := by
  apply mk_mem_bddHeight.mpr
  refine ⟨(w₀:ℝ),?_⟩
  filter_upwards [k] with i p
  rw [log_nat p.1.ne']
  have v := Real.log_le_log (by exact_mod_cast p.1 : (0:ℝ)< q i) (Nat.cast_le.mpr p.2)
  rw [Nat.cast_pow,Real.log_pow] at v
  exact v

#print axioms diverges
#print axioms bounded
end
end SigmaFerry
