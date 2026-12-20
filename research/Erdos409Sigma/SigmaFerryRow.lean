import SigmaFerryBase
import SigmaFerryStep

/-! The input and the partner determine an admissible logarithmic row. -/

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

lemma Step.row (g : Step u M a q r y b) (k : Fresh E a q r)
    (h : ∀ t∈E,D t=0) (n : D (N u q)=N u q) :
    Row (line E (N u q)) D a q r := by
  let H := line E (N u q)
  have t : source (N u a) (N u q) (N u r)∈H :=
    acl_mono (le_adjoinSet E {N u q}) k.input
  have m : N u q∈H := SigmaQuota.enters E _
  refine ⟨?_,m,k.partner,?_,?_,n⟩
  · filter_upwards [g.pa,g.pq,g.pr,g.dis,(diverges k.fq).eventually (eventually_gt_atTop 2),
      (diverges k.fr).eventually (eventually_gt_atTop 2)] with i d e f j c w
    exact ⟨d.pos,e,f,j.2.2,(Nat.coprime_primes e d).mpr j.1.symm,
      (Nat.coprime_primes f d).mpr j.2.1.symm,c,w⟩
  · have z : N u q*N u r≠0 := mul_ne_zero (prime_nz g.pq) (prime_nz g.pr)
    have y := H.div_mem t (pow_mem (mul_mem m k.partner) 2)
    rw [source,mul_div_cancel_right₀ _ (pow_ne_zero _ z)] at y
    exact y
  exact deriv_zero_of_isAlgebraic (SigmaPitch.based _ h) (mem_acl.mp k.input)

#print axioms Step.row
end
end SigmaFerry
