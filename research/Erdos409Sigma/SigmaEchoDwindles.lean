import SigmaEchoSample
import SigmaEchoMultiplier

/-! Failure at linearly growing multipliers forces the corresponding positive allowances to tend to zero. -/

namespace SigmaEcho
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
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
open SigmaContact (Flow ShortOrder box powers source output Resonance)
variable {u v : Ultrafilter ℕ} {M : ℕ → ℕ} {A : Type}
variable {D : ℕ → Derivation ℚ (U u) (U u)} {x z : ℕ → U u} {q r a y b : ℕ → ℕ → ℕ}
variable {w t : U (together v u)} {H : ℕ → Subfield (U u)}
variable {s : ℕ → U u} {ε : ℕ → ℝ}

lemma dwindles (p : ∀ i,0<ε i) (h : ∀ i : ℕ,((i:ℝ)+1)*ε i<2) :
    Tendsto ε (hyperfilter ℕ) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro δ d
  obtain ⟨n,k⟩ := exists_nat_gt (2/δ)
  have a : ∀ᶠ i in hyperfilter ℕ,n≤ i := Nat.hyperfilter_le_atTop (eventually_ge_atTop n)
  filter_upwards [a] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_pos (p i)]
  apply lt_of_mul_lt_mul_left _ (show 0≤(i:ℝ)+1 by positivity)
  refine (h i).trans ?_
  exact (div_lt_iff₀ d).mp (k.trans ((Nat.cast_le.mpr hi).trans_lt (lt_add_one _)))

#print axioms dwindles
end
end SigmaEcho
