import SigmaQuotaZero
import SigmaQuotaCeiling

/-! Along any fixed mesh there are adjacent thresholds with a lower gain and an upper cost. -/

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

lemma grid {P Q : ℝ → Prop} (p : P 0)
    (q : ∀ t,1≤ t → Q t) (h : ∀ t,0< t → t<1 → P t ∨ Q t)
    {δ : ℝ} (d : 0<δ) : ∃ t,0≤ t ∧ P t ∧ Q (t+δ) := by
  have b : ∃ n : ℕ,Q ((n:ℝ)*δ+δ) := by
    obtain ⟨n,e⟩ := exists_nat_gt (1/δ)
    exact ⟨n,q _ (((div_lt_iff₀ d).mp e).le.trans (le_add_of_nonneg_right d.le))⟩
  let n := Nat.find b
  refine ⟨(n:ℝ)*δ,by positivity,?_,Nat.find_spec b⟩
  have a : ∀ i< n,¬Q ((i:ℝ)*δ+δ) := fun _ e => Nat.find_min b e
  clear_value n
  cases n with
  | zero => simpa only [Nat.cast_zero,zero_mul] using p
  | succ n =>
    have w := a n (by omega)
    rw [Nat.cast_succ,add_mul,one_mul]
    have t : 0<(n:ℝ)*δ+δ := by positivity
    exact (h _ t (lt_of_not_ge fun e => w (q _ e))).resolve_right w

#print axioms grid
end
end SigmaQuota
