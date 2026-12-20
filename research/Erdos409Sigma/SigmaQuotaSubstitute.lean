import SigmaQuotaExchange

/-! Without the specified gain, a small moving coefficient generates the same extension as the prime. -/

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

def NewAxis (M : ℕ → ℕ) (E : IntermediateField ℚ (U u)) (q r : ℕ → ℕ) (C ε : ℝ) :=
  ∃ m n : ℤ,m.natAbs≤216 ∧ n.natAbs≤216 ∧ (m≠0 ∨ n≠0) ∧
    ∃ x : U u,x≠0 ∧ x∉E.acl ∧ line E x=line E (N u q) ∧
      monomial (N u q) (N u r) m n/x∈E.acl ∧
      ∀ᶠ i in u,height (x.rep i) ≤ C*(ε*rate M i)

lemma Correction.axis (h : Row (line E (N u q)) D a q r) (f : ∀ t∈E,D t=0)
    (v : Correction M (line E (N u q)) D q r C ε) : NewAxis M E q r C ε := by
  obtain ⟨m,n,p,t,c,x,g,e,z,d,k⟩ := v
  have j := moves f z
  refine ⟨m,n,p,t,c,x,e,j,exchange g j,?_,k⟩
  apply SigmaPitch.descent D f (h.norm.trans_ne h.qnz) _ d
  exact div_mem (mul_mem (zpow_mem h.mq _) (zpow_mem h.mr _)) g

theorem result (h : Row (line E (N u q)) D a q r) (f : ∀ t∈E,D t=0)
    (g : Window u M a q r y b) (l : Tendsto M u atTop)
    (j : Uniform u M C) (p : 0<ε) (e : ε<1)
    (n : N u r∉E.acl) (k : N u a∉E.acl) :
    Wins M (line E (N u q)) D ε ∨ NewAxis M E q r C ε := by
  have d := h.norm.trans_ne h.qnz
  have s : slope D r≠0 := by
    intro w
    apply n
    apply SigmaPitch.descent D f d h.mr
    rw [h.derive,w,zero_mul]
  have t : 1+slope D r≠0 := by
    intro w
    apply k
    apply SigmaPitch.descent D f d h.ma
    rw [h.motion,w,mul_zero,zero_mul]
  exact (h.alternative g l j p e (fun _ v => stable f h.norm v) s t).imp_right
    (Correction.axis h f)

#print axioms NewAxis
#print axioms Correction.axis
#print axioms result
end
end SigmaQuota
