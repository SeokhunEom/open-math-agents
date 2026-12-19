import SigmaTriBlock
import SigmaVolumeModelAll

/-! With the input products fixed in the later directions, each diagonal entry is the relative logarithmic derivative. -/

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

def charts (r : H → F) (x a : I → F) (c : I → Chart) : H ⊕ I → F :=
  Sum.elim r (fun j => point (x j) (a j) (c j))

set_option maxHeartbeats 1000000 in
lemma jacobian (ax : Coordinates (Sum.elim r x) D)
    (n : ∀ i j,point (x i) (a i) j≠0)
    (z : ∀ i j,j ≤ i → D (.inr i) (a j*x j^2)=0) (c : I → Chart) :
    ordinary D (charts r x a c) =
      ∏ j, (factor (x j) (a j) (c j) / x j) * point (x j) (a j) (c j) := by
  unfold ordinary
  convert! block (I:=I) (H:=H) (w:=fun j => (factor (x j) (a j) (c j) / x j) * point (x j) (a j) (c j))
    (Matrix.of fun i j => D i (charts r x a c j)) ?_ ?_ ?_ using 3
  · intro i j
    simpa only [Matrix.of_apply,charts,Sum.inl.injEq,Sum.elim_inl] using! ax.dual (.inl i) (.inl j)
  · intro i j
    simpa only [Matrix.of_apply,charts,Sum.elim_inl,reduceCtorEq,↓reduceIte] using! ax.dual (.inr i) (.inl j)
  intro i j e
  let v := point (x j) (a j) (c j)
  let t := factor (x j) (a j) (c j)
  have m : D (.inr i) v / v=t*(D (.inr i) (x j)/x j) :=
    diff_point _ (n j) (z _ _ e) (c j)
  have p : D (.inr i) (x j)=if i=j then 1 else 0 := by
    simpa only [Sum.inr.injEq,Sum.elim_inr] using ax.dual (.inr i) (.inr j)
  have h := (div_eq_iff (show v≠0 from n j _)).mp m
  change D (.inr i) v=if i=j then t/x j*v else 0
  rw [h,p]
  split <;> simp [div_eq_mul_inv]

#print axioms jacobian
end
end SigmaTri
