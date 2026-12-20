import SigmaQuotaSubstitute

/-! For large allowances the original prime is itself a valid replacement coordinate. -/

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

lemma ample (l : Tendsto M u atTop) : ∃ C : ℝ,2≤ C ∧ Uniform u M C := by
  obtain ⟨C,c,v⟩ := uniform l
  refine ⟨max 2 C,le_max_left ..,c.trans (le_max_right ..),?_⟩
  intro ε p a q r y F D s e m k x
  exact (v ε p a q r y F D s e m k x).mono p.le (le_max_right ..)

lemma Row.ceiling (h : Row (line E (N u q)) D a q r) (f : ∀ t∈E,D t=0)
    (g : Window u M a q r y b) (c : 2≤ C) (e : 1≤ε) :
    NewAxis M E q r C ε := by
  refine ⟨1,0,by decide,by decide,.inl one_ne_zero,N u q,h.qnz,
    moves f (h.norm.trans_ne h.qnz),rfl,?_,?_⟩
  · rw [monomial,zpow_one,zpow_zero,mul_one,div_self h.qnz]
    exact one_mem _
  have j := c.trans (le_mul_of_one_le_right ((by norm_num : (0:ℝ)≤2).trans c) e)
  filter_upwards [g.pq,g.bq,eventually_rep_mk u (fun i => (q i:ℚ))] with i p k z
  rw [show (N u q).rep i=(q i:ℚ) from z,log_nat p.ne_zero,←mul_assoc]
  exact k.trans (mul_le_mul_of_nonneg_right ((by norm_num : (1001/1000:ℝ)≤2).trans j)
    (Real.log_natCast_nonneg _))

#print axioms ample
#print axioms Row.ceiling
end
end SigmaQuota
