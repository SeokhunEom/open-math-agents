import SigmaQuotaCell

/-! Finite triangular families only need the arithmetic conditions on their original samples. -/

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
open SigmaTri (cl prior)
open SigmaVolumeModel (Hull Coordinates)
open Finset
variable {u : Ultrafilter ℕ} {M : ℕ → ℕ} {l : Tendsto M u atTop}
variable {I A : Type} [LinearOrder I]
variable {z : A → U u} {x c : I → U u} {f : I → Slot → U u}
variable {D : A ⊕ I → Derivation ℚ (U u) (U u)}
variable {Q R B Y P : I → ℕ → ℕ} {ε δ C : ℝ}

structure Family (M : ℕ → ℕ) (z : A → U u) (B Q R Y P : I → ℕ → ℕ) : Prop where
  entries : ∀ i,Cells u M (B i) (Q i) (R i) (Y i) (P i)
  free : AlgebraicIndependent ℚ (Sum.elim z (primes u Q))
  known : ∀ i,source (N u (B i)) (N u (Q i)) (N u (R i))∈cl (prior z (primes u Q) i)
  partner : ∀ i,N u (R i)∈fieldAt z (primes u Q) i
  fresh : ∀ i,N u (B i)∉cl (prior z (primes u Q) i) ∧ N u (R i)∉cl (prior z (primes u Q) i)

lemma Family.layers (h : Family M z B Q R Y P) (l : Tendsto M u atTop) :
    Layers M z B Q R Y P := by
  refine ⟨fun i => (h.entries i).check l,?_,h.free,h.known,h.partner,
    fun i => (h.fresh i).1,fun i => (h.fresh i).2⟩
  intro i
  filter_upwards [h.entries i,l.eventually (eventually_gt_atTop 2)] with j a t
  exact ⟨t.trans_le a.box.2.1,t.trans_le a.box.2.2.1⟩

#print axioms Family
#print axioms Family.layers
end
end SigmaQuota
