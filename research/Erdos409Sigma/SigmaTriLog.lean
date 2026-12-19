import SigmaTriJacobian
import SigmaTriNormalize

/-! All logarithmic determinants agree with the products of local factors up to the same scalar. -/

namespace SigmaTri
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open Finset SigmaRank
variable {I H F : Type} [Fintype I] [Fintype H] [Field F]
variable {r : H → F} {w x a : I → F}
open SigmaVolumeModel SigmaVolumeTest
variable [CharZero F] [LinearOrder I]
variable {D : H ⊕ I → Derivation ℚ F F}

lemma evaluate (ax : Coordinates (Sum.elim r x) D)
    (rn : ∀ j,r j ≠ 0) (n : ∀ i j,point (x i) (a i) j≠0)
    (z : ∀ i j,j≤ i → D (.inr i) (a j*x j^2)=0) (c : I → Chart) :
    volume x a c=SigmaVolumeModel.logdet D (charts r x a c)*((∏ j,r j)*(∏ i,x i)) := by
  have u : (∏ j,r j)≠0 := prod_ne_zero_iff.mpr fun j _ => rn j
  have v : (∏ j,x j)≠0 := prod_ne_zero_iff.mpr fun j _ => n j .base
  have w : (∏ j,point (x j) (a j) (c j))≠0 := prod_ne_zero_iff.mpr fun j _ => n j _
  unfold SigmaVolumeModel.logdet
  rw [jacobian ax n z,prod_mul_distrib,prod_div_distrib]
  simp only [charts,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,volume]
  rw [mul_div_mul_right _ _ w]
  field_simp

#print axioms evaluate
end
end SigmaTri
