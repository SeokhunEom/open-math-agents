import SigmaQuotaApproximation
import SigmaQuotaPrefix

/-! A triangular family of balanced prime triples with algebraically known inputs and dependent new factors. -/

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

abbrev primes (u : Ultrafilter ℕ) (Q : I → ℕ → ℕ) (i : I) := N u (Q i)

structure Layers (M : ℕ → ℕ) (z : A → U u) (B Q R Y P : I → ℕ → ℕ) : Prop where
  scope : ∀ i,Window u M (B i) (Q i) (R i) (Y i) (P i)
  odd : ∀ i,∀ᶠ j in u,2< Q i j ∧ 2< R i j
  free : AlgebraicIndependent ℚ (Sum.elim z (primes u Q))
  known : ∀ i,source (N u (B i)) (N u (Q i)) (N u (R i))∈cl (prior z (primes u Q) i)
  partner : ∀ i,N u (R i)∈fieldAt z (primes u Q) i
  newA : ∀ i,N u (B i)∉cl (prior z (primes u Q) i)
  newR : ∀ i,N u (R i)∉cl (prior z (primes u Q) i)

lemma Window.good {a q r y b : ℕ → ℕ} (g : Window u M a q r y b)
    (o : ∀ᶠ i in u,2< q i ∧ 2< r i) : ∀ᶠ i in u,Split (q i) (r i) (a i) := by
  filter_upwards [g.pa,g.pq,g.pr,g.ready 1 1 (by decide) (by decide) one_ne_zero,o]
    with i k h p j t
  obtain ⟨_,_,_,_,_,_,e,f,r⟩ := j
  exact ⟨k.pos,h,p,r,(Nat.coprime_primes h k).mpr e.symm,
    (Nat.coprime_primes p k).mpr f.symm,t.1,t.2⟩

#print axioms primes
#print axioms Layers
#print axioms Window.good
end
end SigmaQuota
