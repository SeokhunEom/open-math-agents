import SigmaPivotsLift

/-! Pushing the ultrafield budget back to observable integer data. -/

namespace SigmaPivots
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
open SigmaSaving (rat)
open SigmaUltralog (N Z)
variable {A I : Type} {u : Ultrafilter ℕ}
variable {s : ℕ → A → ℕ} {x y b t : ℕ → I → ℕ}
variable {H : ℕ → ℝ}
variable [Fintype A] [Fintype I]

def Rows (u : Ultrafilter ℕ) (s : ℕ → A → ℕ) (x y b t : ℕ → I → ℕ) :=
  ∀ᶠ n in u,Valid (s n) (x n) (y n) (b n) (t n)

lemma Rows.det (e : Rows u s x y b t) (f : I → Bool) :
    (∏ i,jac (Z u s) (Z u x) (Z u y) (Z u b) (Z u t) f i) ≠ 0 := by
  rw [lift_product]
  exact mk_ne_zero.mpr (e.mono fun _ l => prod_ne_zero_iff.mpr fun i _ => l.jne f i)

lemma Rows.transfer (e : Rows u s x y b t)
    (l : Budget u H (chart (Z u s) (Z u x) (Z u y))
      (fun f => ∏ i,jac (Z u s) (Z u x) (Z u y) (Z u b) (Z u t) f i))
    {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ n in u,net (s n) (x n) (t n) ≤ charge ℚ ℚ + ε*H n := by
  have p : ∀ᶠ n in u,∀ f i,atN s x y n f i =
      (chart (Z u s) (Z u x) (Z u y) f i).rep n :=
    eventually_all.mpr fun f => eventually_all.mpr fun i => mk_eq_iff.mp (lift f i).symm
  have v : ∀ᶠ n in u,∀ f,(∏ i,jacN s x y b t n f i) =
      (∏ i,jac (Z u s) (Z u x) (Z u y) (Z u b) (Z u t) f i).rep n :=
    eventually_all.mpr fun f => mk_eq_iff.mp (lift_product f).symm
  filter_upwards [p,v,e,l ε h] with n a b' r g
  apply r.net
  intro sel
  simpa only [←a,←b',atN,jacN] using g sel

#print axioms Rows.det
#print axioms Rows.transfer
end
end SigmaPivots
