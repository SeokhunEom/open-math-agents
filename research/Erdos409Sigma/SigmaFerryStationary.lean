import SigmaFerryRow

/-! A stationary slope pays at least one full output prime, with no hypothesis comparing the input primes. -/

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

lemma Step.stationary (g : Step u M a q r y b) (l : Tendsto M u atTop) (k : Fresh E a q r)
    (h : Row (line E (N u q)) D a q r) (f : ∀ t∈E,D t=0)
    (c : D (slope D r)=0) (e : ε<1) :
    Wins M (line E (N u q)) D ε := by
  obtain ⟨s,z⟩ := SigmaPitch.rational f h.qnz h.rnz h.norm h.mr c
  change slope D r=(s:U u) at z
  obtain ⟨n,m⟩ := direction h f k.fr k.fa
  rw [z] at n m
  have v : Observation u D s a q r y := by
    refine ⟨SigmaBeam.large s (diverges k.fa) (diverges k.fq) (diverges k.fr)
      g.pa g.pq g.pr g.dis,g.pa,g.pq,g.pr,g.py,by exact_mod_cast n,by exact_mod_cast m,
      ?_,h.norm,?_⟩
    · rw [h.motion,z,Rat.smul_def]
      push_cast
      rfl
    rw [h.derive,z,Rat.smul_def]
  have t : Tendsto y u atTop := tendsto_atTop_mono' _ g.high l
  obtain ⟨x,hx,p,d,r⟩ := SigmaBeam.choice v t g.bn (g.bundle t) g.eq
  exact h.paid l e g.high
    (SigmaPitch.least (P:=(line E (N u q)).toSubfield) h.ma h.mq h.mr hx) p d r

#print axioms Step.stationary
end
end SigmaFerry
