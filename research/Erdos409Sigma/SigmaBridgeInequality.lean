import SigmaBridgeRevenue
import SigmaBridgeLift

/-! Apply the pointwise bound to a whole family of compatible fourth and second powers. -/

namespace SigmaBridge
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
open ArithmeticJacobian
open SigmaSaving (Axis join rat multipliers balance shared large_unit swap_root profit columns
  root_dual prime_dual front blocks slopes_det diag roots)
open SigmaTall (Chart point factor Cell)
open SigmaUltralog (Z N)
variable {A I : Type} {u : Ultrafilter ℕ}
variable {s : ℕ → A → ℕ} {X g z q a y b : ℕ → I → ℕ}
variable {Q lvl : ℕ → ℕ} {H : ℕ → ℝ}
variable [Fintype A] [Fintype I]

def Boxes (u : Ultrafilter ℕ) (lvl Q : ℕ → ℕ) (s : ℕ → A → ℕ)
    (X g z : ℕ → I → ℕ) (q a y b : ℕ → I → ℕ) :=
  ∀ᶠ n in u, Box (lvl n) (Q n) (s n) (X n) (g n) (z n) (q n) (a n) (y n) (b n)

variable (e : Boxes u lvl Q s X g z q a y b)
include e

lemma Boxes.transfer
    (l : Budget u H (charts (Z u s) (Z u X) (Z u z) (Z u q) (Z u a))
      (fun t => ∏ i,jac (N u Q) (Z u s) (Z u X) (Z u g) (Z u z) (Z u q) (Z u a) t i))
    {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ n in u,balance (Q n) (s n) (X n) (q n) (y n) ≤ charge ℚ ℚ + ε*H n := by
  have t : ∀ᶠ n in u,∀ c i,family s X z q a n c i =
      (charts (Z u s) (Z u X) (Z u z) (Z u q) (Z u a) c i).rep n :=
    eventually_all.mpr fun c => eventually_all.mpr fun i => mk_eq_iff.mp (lift_chart c i).symm
  have v : ∀ᶠ n in u,∀ c,(∏ i,values Q s X g z q a n c i) =
      (∏ i,jac (N u Q) (Z u s) (Z u X) (Z u g) (Z u z) (Z u q) (Z u a) c i).rep n :=
    eventually_all.mpr fun c => mk_eq_iff.mp (lift_product c).symm
  filter_upwards [t,v,e,l ε h] with n a b r g
  apply r.bound
  intro sel
  simpa only [←a,←b,family,values] using g sel

omit [Fintype A] [Fintype I] in
lemma Boxes.points (j : I) (c : SigmaTall.Chart width) :
    SigmaTall.point (Z u q j) (Z u a j) c ≠ 0 := by
  have v := lift_chart (s := s) (X := X) (z := z) (q := q) (a := a) (u := u)
    (some (fun _ => false,fun _ => c)) (.inr (.inr j))
  exact fun h => (show liftQ u (fun n => family s X z q a n (some (fun _ => false,fun _ => c))
    (.inr (.inr j))) ≠ 0 from mk_ne_zero.mpr (e.mono fun _ l => (l.step j).point_ne c)) (v.symm.trans h)

lemma Boxes.det (c : Menu I) :
    (∏ i,jac (N u Q) (Z u s) (Z u X) (Z u g) (Z u z) (Z u q) (Z u a) c i) ≠ 0 := by
  rw [lift_product]
  exact mk_ne_zero.mpr (e.mono fun _ l => prod_ne_zero_iff.mpr (fun i _ => l.dne c i))

#print axioms Boxes.transfer
#print axioms Boxes.points
#print axioms Boxes.det
end
end SigmaBridge
