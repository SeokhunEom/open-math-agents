import SigmaEchoEquation
import SigmaEchoSamples

/-! Componentwise normalized differentiation and the criticality assumptions pass to the combined field. -/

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

lemma motion (g : ∀ᶠ i in v,Motion (H i) (D i) (s i) (a i) (q i) (r i) (y i)) :
    Motion (family v H) (action v D) (combine v u s) (join a) (join q) (join r) (join y) := by
  constructor
  · rw [←number,belongs]
    exact g.mono fun _ k => k.ma
  · rw [←number,belongs]
    exact g.mono fun _ k => k.mq
  · rw [←number,belongs]
    exact g.mono fun _ k => k.mr
  · exact belongs.mpr (g.mono fun _ k => k.ms)
  · rw [←map_one (combine v u),←map_add,neq]
    exact g.mono fun _ k => k.ns
  · rw [←number,action_at,←map_one (combine v u),←map_add,←map_ofNat (combine v u) 2,
      ←map_neg,←map_mul,←map_mul,compare]
    filter_upwards [g] with i k
    simpa only [Pi.mul_apply,Pi.neg_apply,Pi.ofNat_apply,Pi.add_apply,Pi.one_apply] using k.da
  · rw [←number,action_at,compare]
    exact g.mono fun _ k => k.dq
  · rw [←number,action_at,←map_mul,compare]
    exact g.mono fun _ k => k.dr
  · rw [←equation,divisible]
    exact g.mono fun _ k => k.out
  · rw [←equation,action_at,divisible]
    exact g.mono fun _ k => k.der
  · exact fun _ h => stable (g.mono fun _ k => k.field) h
  · exact fun _ h e => integral_act (g.mono fun _ k => k.localize) h e

#print axioms motion
end
end SigmaEcho
