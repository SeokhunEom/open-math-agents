import SigmaQuotaWindow

/-! A stationary direction in the prescribed finite set gives a full prime of income. -/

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

lemma bounded (l : Tendsto M u atTop) (t : Tendsto y u atTop)
    (m : ∀ᶠ i in u,M i≤ y i) (p : ∀ᶠ i in u,(q i).Prime)
    (h : SigmaEcho.band u M q) : N u q∈small (rate_top t) := by
  apply mk_mem_bddHeight.mpr
  refine ⟨1001/1000,?_⟩
  filter_upwards [p,m,h,l.eventually (eventually_gt_atTop 0)] with i v j k z
  rw [log_nat v.ne_zero]
  exact k.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by exact_mod_cast z) (by exact_mod_cast j)) (by norm_num))

lemma Row.rational (h : Row H D a q r) (g : Window u M a q r y b) (l : Tendsto M u atTop)
    (e : ε<1) (n : slope D r≠0) (k : 1+slope D r≠0) {s : ℚ}
    (a₀ : ∀ᶠ i in u,SigmaSpin.Room s (a i) (q i) (r i))
    (z : slope D r=(s:U u)) : Wins M H D ε := by
  have t : Tendsto y u atTop := tendsto_atTop_mono' _ g.high l
  rw [z] at n k
  have v : SigmaSpin.Sample u D s a q r y := by
    refine ⟨a₀,g.pa,g.pq,g.pr,g.py,by exact_mod_cast n,by exact_mod_cast k,?_,h.norm,?_⟩
    · rw [h.motion,z,Rat.smul_def]
      push_cast
      rfl
    rw [h.derive,z,Rat.smul_def]
  have b₀ := SigmaPitch.least (bounded l t g.high g.pa g.ba)
    (bounded l t g.high g.pq g.bq) (bounded l t g.high g.pr g.br)
  obtain ⟨x,hx,p,d,r⟩ := SigmaPitch.choice v t g.bn b₀ g.eq
  exact h.paid l e g.high (SigmaPitch.least (P:=H.toSubfield) h.ma h.mq h.mr hx) p d r

#print axioms bounded
#print axioms Row.rational
end
end SigmaQuota
