import SigmaStripFilter

/-! Widths bounded by every positive power of the scale have negligible logarithmic cost in all three comparisons. -/

namespace SigmaStrip
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
variable {u v : Ultrafilter ℕ} {N q a r f g h : ℕ → ℕ}
variable {l : Tendsto N u atTop} {x : Fin 3 → U u}

lemma shift (l : Tendsto N u atTop) (p : ∀ᶠ i in u, f i< g i)
    (e : ∀ d : ℕ,∀ᶠ i in u,(g i-f i)^d≤ N i) :
    Shift l (variableAt u f) (variableAt u g) := by
  let t := fun i => g i - f i
  have v : ∀ᶠ i in u,0 < t i := p.mono fun _ h => Nat.sub_pos_of_lt h
  refine ⟨t,v,?_,?_⟩
  · intro ε he
    obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
    have w : 1 < (k:ℝ)*ε := (div_lt_iff₀ he).mp hk
    have z : 0 < (k:ℝ) := (one_div_pos.mpr he).trans hk
    filter_upwards [v,e k,l.eventually (eventually_ge_atTop 1)] with i hi b o
    have y : ((t i:ℝ)^k) ≤ (N i:ℝ) := by exact_mod_cast b
    have b' := Real.log_le_log (by positivity : 0 < (t i:ℝ)^k) y
    rw [Real.log_pow] at b'
    have r := Real.log_nonneg (show 1≤ (N i:ℝ) by exact_mod_cast o)
    apply le_of_mul_le_mul_left _ z
    rw [←mul_assoc]
    exact b'.trans (le_mul_of_one_le_left r w.le)
  rw [variableAt,variableAt,←map_sub]
  apply mk_eq_mk.mpr
  filter_upwards [p] with i hi
  exact (Nat.cast_sub (R:=ℚ) hi.le).symm

theorem Projection.moves (d : Projection u N q a) (l : Tendsto N u atTop) :
    let k := l.comp d.p
    Shift k (variableAt d.v (q ∘ d.x)) (variableAt d.v (q ∘ d.y)) ∧
    Shift k (variableAt d.v (q ∘ d.x)) (variableAt d.v (q ∘ d.z)) ∧
    Shift k (variableAt d.v (q ∘ d.y)) (variableAt d.v (q ∘ d.z)) := by
  let k := l.comp d.p
  have i := (d.near 1).mono fun _ g => g.2.2.1
  have j := (d.near 1).mono fun _ g => g.2.2.2.1
  refine ⟨shift k i ?_,shift k ((d.near 1).mono fun _ h => h.2.2.1.trans h.2.2.2.1) ?_,
    shift k j ?_⟩
  · intro e
    filter_upwards [d.near e] with i h
    exact (Nat.pow_le_pow_left (Nat.sub_le_sub_right h.2.2.2.1.le _) e).trans h.2.2.2.2
  · intro e
    exact (d.near e).mono fun _ g => g.2.2.2.2
  intro e
  filter_upwards [d.near e] with i h
  exact (Nat.pow_le_pow_left (Nat.sub_le_sub_left h.2.2.1.le _) e).trans h.2.2.2.2

#print axioms shift
#print axioms Projection.moves
end
end SigmaStrip
