import SigmaSavingTransfer

/-! Pass a logarithmic Jacobian budget to the numerical estimate and verify the nonvanishing requirements. -/

namespace SigmaSaving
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
open SigmaUltralog (Z N)
variable {A I J : Type} {u : Ultrafilter ℕ}
variable {s : ℕ → A → ℕ} {X r z : ℕ → I → ℕ} {q a y b : ℕ → J → ℕ}
variable {Q lvl : ℕ → ℕ} {H : ℕ → ℝ}
variable [Fintype A] [Fintype I] [Fintype J]

def Boxes (u : Ultrafilter ℕ) (lvl Q : ℕ → ℕ) (s : ℕ → A → ℕ)
    (X r z : ℕ → I → ℕ) (q a y b : ℕ → J → ℕ) :=
  ∀ᶠ n in u, Box (lvl n) (Q n) (s n) (X n) (r n) (z n) (q n) (a n) (y n) (b n)

variable (e : Boxes u lvl Q s X r z q a y b)
include e

lemma Boxes.transfer
    (l : Budget u H (charts (Z u s) (Z u X) (Z u z) (Z u q) (Z u a))
      (fun t => ∏ i,jac (N u Q) (Z u s) (Z u X) (Z u z) (Z u q) (Z u a) t i))
    {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ n in u,balance (Q n) (s n) (X n) (r n) (y n) ≤ charge ℚ ℚ + ε*H n := by
  have t : ∀ᶠ n in u,∀ c i,family s X z q a n c i =
      (charts (Z u s) (Z u X) (Z u z) (Z u q) (Z u a) c i).rep n :=
    eventually_all.mpr fun c => eventually_all.mpr fun i => mk_eq_iff.mp (lift_chart c i).symm
  have v : ∀ᶠ n in u,∀ c,(∏ i,values Q s X z q a n c i) =
      (∏ i,jac (N u Q) (Z u s) (Z u X) (Z u z) (Z u q) (Z u a) c i).rep n :=
    eventually_all.mpr fun c => mk_eq_iff.mp (lift_product c).symm
  filter_upwards [t,v,e,l ε h] with n a b r g
  apply r.bound
  intro sel
  simpa only [←a,←b,family,values] using g sel

omit [Fintype A] [Fintype I] [Fintype J] in
lemma Boxes.points (j : J) (c : SigmaRank.Chart) :
    SigmaRank.point (Z u q j) (Z u a j) c ≠ 0 := by
  have v := lift_chart (s := s) (X := X) (z := z) (q := q) (a := a) (u := u)
    (some fun _ => c) (.inr (.inr j))
  exact fun h => (show liftQ u (fun n => family s X z q a n (some fun _ => c)
    (.inr (.inr j))) ≠ 0 from mk_ne_zero.mpr (e.mono fun _ l => (l.step j).point_ne c)) (v.symm.trans h)

lemma Boxes.det (c : Menu J) :
    (∏ i,jac (N u Q) (Z u s) (Z u X) (Z u z) (Z u q) (Z u a) c i) ≠ 0 := by
  rw [lift_product]
  exact mk_ne_zero.mpr (e.mono fun _ l => prod_ne_zero_iff.mpr (fun i _ => l.dne c i))

#print axioms Boxes.transfer
#print axioms Boxes.points
#print axioms Boxes.det
end
end SigmaSaving
