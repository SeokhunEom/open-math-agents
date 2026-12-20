import SigmaQuotaRecovery

/-! Equal spans up to algebraic closure preserve the independence of a finite coordinate system. -/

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

omit [LinearOrder I] in
lemma independence {v w : I → U u} [Finite I]
    (h : AlgebraicIndependent ℚ v) (e : Hull w=Hull v) : AlgebraicIndependent ℚ w := by
  apply ai_bot.mp
  apply ai_of_le_relDegree
  apply mk_le_relDegree (ai_bot.mpr h)
  intro i
  rw [bot_sup_eq,adjoinSet_bot]
  change v i∈Hull w
  rw [e]
  exact SigmaVolumeModel.axis v i

variable [Fintype I] [Fintype A]

def Equivalent (z : A → U u) (x c : I → U u) :=
  Hull (Sum.elim z c)=Hull (Sum.elim z x) ∧ AlgebraicIndependent ℚ (Sum.elim z c)

lemma Layers.equivalent (h : Layers M z B Q R Y P)
    (v : ∀ i,Replaces (earlier z (primes u Q) i) (Q i) (R i) (c i)) :
    Equivalent z (primes u Q) c := by
  have w := restore (z:=z) (x:=primes u Q) (c:=c) (fun i => (v i).2.2.1)
  exact ⟨w,independence h.free w⟩

#print axioms independence
#print axioms Equivalent
#print axioms Layers.equivalent
end
end SigmaQuota
