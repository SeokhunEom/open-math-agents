import SigmaQuotaTriangular
import SigmaQuotaLayers

/-! A coordinate direction for a split normalizes automatically and fixes each known input. -/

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

lemma Layers.row (h : Layers M z B Q R Y P) (ax : Coordinates (Sum.elim z (primes u Q)) D)
    (i : I) : Row (fieldAt z (primes u Q) i) (act (primes u Q) D i) (B i) (Q i) (R i) := by
  let K := fieldAt z (primes u Q) i
  let E := earlier z (primes u Q) i
  let X := source (N u (B i)) (N u (Q i)) (N u (R i))
  have v : X∈E.acl := h.known i
  have t : X∈K := acl_mono (le_adjoinSet E {N u (Q i)}) v
  have q : N u (Q i)∈K := enters E _
  have p := h.scope i
  refine ⟨p.good (h.odd i),q,h.partner i,?_,?_,value ax i⟩
  · have g : N u (Q i)*N u (R i)≠0 := mul_ne_zero (prime_nz p.pq) (prime_nz p.pr)
    have m := K.div_mem t (pow_mem (mul_mem q (h.partner i)) 2)
    exact (mul_div_cancel_right₀ (N u (B i)) (pow_ne_zero _ g)) ▸
      (show N u (B i)*(N u (Q i)*N u (R i))^2/(N u (Q i)*N u (R i))^2∈K from m)
  exact deriv_zero_of_isAlgebraic (SigmaPitch.based _ (base ax i)) (mem_acl.mp v)

lemma Layers.bounded (h : Layers M z B Q R Y P)
    (l : Tendsto M u atTop) (k : ∀ j,z j∈small (rate_top l)) :
    ∀ j,Sum.elim z (primes u Q) j∈small (rate_top l) := by
  rintro (j|j)
  · exact k j
  exact SigmaQuota.bounded l l (.of_forall fun _ => le_rfl) (h.scope j).pq (h.scope j).bq

#print axioms Layers.row
#print axioms Layers.bounded
end
end SigmaQuota
