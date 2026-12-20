import SigmaCargoVolume
import SigmaTriBlock
import SigmaTriNormalize

/-! Compute the logarithmic Jacobian of any triangular family of prime choices. -/

namespace SigmaCargo
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open Finset
variable {width : ℕ}
open SigmaTri (block)

section
variable {I H F : Type} [Fintype I] [Fintype H] [Field F]
variable {r : H → F} {w x a p : I → F}
open SigmaVolumeModel SigmaVolumeTest
variable [CharZero F] [LinearOrder I]
variable {D : H ⊕ I → Derivation ℚ F F}

def charts (r : H → F) (x a p : I → F) (c : I → Chart width) : H ⊕ I → F :=
  Sum.elim r (fun j => point (x j) (a j) (p j) (c j))

set_option maxHeartbeats 1000000 in
lemma jacobian (ax : Coordinates (Sum.elim r x) D)
    (n : ∀ i (j : Chart width),point (x i) (a i) (p i) j≠0)
    (z : ∀ i j,j ≤ i → D (.inr i) (a j*x j^2)=0)
    (q : ∀ i j,j ≤ i → D (.inr i) (p j)=0) (c : I → Chart width) :
    ordinary D (charts r x a p c) =
      ∏ j, (factor (x j) (a j) (p j) (c j) / x j) * point (x j) (a j) (p j) (c j) := by
  unfold ordinary
  convert! block (I:=I) (H:=H) (w:=fun j => (factor (x j) (a j) (p j) (c j) / x j) * point (x j) (a j) (p j) (c j))
    (Matrix.of fun i j => D i (charts r x a p c j)) ?_ ?_ ?_ using 3
  · intro i j
    simpa only [Matrix.of_apply,charts,Sum.inl.injEq,Sum.elim_inl] using! ax.dual (.inl i) (.inl j)
  · intro i j
    simpa only [Matrix.of_apply,charts,Sum.elim_inl,reduceCtorEq,↓reduceIte] using! ax.dual (.inr i) (.inl j)
  intro i j e
  let v := point (x j) (a j) (p j) (c j)
  let t := factor (x j) (a j) (p j) (c j)
  have m : D (.inr i) v / v=t*(D (.inr i) (x j)/x j) :=
    diff_point _ (n j) (z _ _ e) (q _ _ e) (c j)
  have p : D (.inr i) (x j)=if i=j then 1 else 0 := by
    simpa only [Sum.inr.injEq,Sum.elim_inr] using ax.dual (.inr i) (.inr j)
  have h := (div_eq_iff (show v≠0 from n j _)).mp m
  change D (.inr i) v=if i=j then t/x j*v else 0
  rw [h,p]
  split <;> simp [div_eq_mul_inv]
end

section
variable {I H F : Type} [Fintype I] [Fintype H] [Field F]
variable {r : H → F} {w x a p : I → F}
open SigmaVolumeModel SigmaVolumeTest
variable [CharZero F] [LinearOrder I]
variable {D : H ⊕ I → Derivation ℚ F F}

lemma evaluate (ax : Coordinates (Sum.elim r x) D)
    (rn : ∀ j,r j ≠ 0) (n : ∀ i (j : Chart width),point (x i) (a i) (p i) j≠0)
    (z : ∀ i j,j≤ i → D (.inr i) (a j*x j^2)=0)
    (q : ∀ i j,j ≤ i → D (.inr i) (p j)=0) (c : I → Chart width) :
    volume x a p c=SigmaVolumeModel.logdet D (charts r x a p c)*((∏ j,r j)*(∏ i,x i)) := by
  have u : (∏ j,r j)≠0 := prod_ne_zero_iff.mpr fun j _ => rn j
  have v : (∏ j,x j)≠0 := prod_ne_zero_iff.mpr fun j _ => n j .base
  have w : (∏ j,point (x j) (a j) (p j) (c j))≠0 := prod_ne_zero_iff.mpr fun j _ => n j _
  unfold SigmaVolumeModel.logdet
  rw [jacobian ax n z q,prod_mul_distrib,prod_div_distrib]
  simp only [charts,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,volume]
  rw [mul_div_mul_right _ _ w]
  field_simp
end

#print axioms jacobian
#print axioms evaluate
end
end SigmaCargo
