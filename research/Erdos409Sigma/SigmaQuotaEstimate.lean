import SigmaQuotaTriangular
import SigmaQuotaLayers

/-! A simultaneous determinant estimate for the total heights of all replacement coordinates. -/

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

variable [Fintype I] [Fintype A]

theorem estimate (l : Tendsto M u atTop) (p : 0< C) (ep : 0<ε)
    (ax : Coordinates (Sum.elim z x) D)
    (h : ∀ j,Sum.elim z x j∈small (rate_top l))
    (m : ∀ i t,f i t∈fieldAt z x i) (n : ∀ i t,f i t≠0)
    (g : ∀ i t,ld (act x D i) (f i t)≠0)
    (a : ∀ i,Invoice M C δ (act x D i) (f i) (c i)) :
    ∀ᶠ j in u,(∑ i,height ((c i).rep j)) ≤ C*((∑ i,SigmaUltralog.cost ((z i).rep j))+
      charge ℚ ℚ + (ε + Fintype.card I * δ)*rate M j) := by
  have b := SigmaIncline.estimate (rate_top l) ax h (fun i t => inside i (m i t))
    n g (along ax m) ep
  filter_upwards [b,eventually_all.mpr a] with j e k
  choose r v w using k
  have q := e r v
  apply (Finset.sum_le_sum (s:=univ) fun i _ => w i).trans
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ p.le
  linarith only [q]

#print axioms estimate
end
end SigmaQuota
