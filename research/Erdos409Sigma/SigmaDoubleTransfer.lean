import SigmaDoubleFamilies

/-! A global budget on the menu bounds the net sum on rational specializations. -/

namespace SigmaDouble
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
open ArithmeticJacobian SigmaSum
open SigmaUltralog (Z)
open SigmaSaving (rat)
variable {u : Ultrafilter ℕ} {F A I J : Type} [Field F] [Fintype A] [Fintype I]
variable {M N : ℕ → ℕ} {a q w b r : ℕ → I → ℕ} {s : ℕ → A → ℕ}
variable {x y z : ℕ → I → ℚ} {H : ℕ → ℝ} {l : Tendsto N u atTop}

def Rows (u : Ultrafilter ℕ) (M : ℕ → ℕ) (s : ℕ → A → ℕ)
    (a q w b r : ℕ → I → ℕ) (x y z : ℕ → I → ℚ) :=
  ∀ᶠ n in u,(∀ j,0<s n j) ∧ ∀ i,
    Valid (M n) (a n i) (q n i) (w n i) (b n i) (r n i) (x n i) (y n i) (z n i)

abbrev net (M : ℕ → ℕ) (s : ℕ → A → ℕ) (a q r : ℕ → I → ℕ)
    (x y z : ℕ → I → ℚ) (n : ℕ) :=
  (∑ i,reward (M n) (a n i) (q n i) (r n i) (x n i) (y n i) (z n i)) - expense (s n)

variable (e : Rows u M s a q w b r x y z)
include e

lemma Rows.dne (t : I → Mode) :
    density (variableAt u M) (Z u s) (Z u a) (Z u q) (Z u w) (Z u b) (Z u r)
      (lift u x) (lift u y) (lift u z) t ≠ 0 := by
  rw [liftdensity]
  apply mk_ne_zero.mpr
  filter_upwards [e] with n hn
  exact mul_ne_zero (inv_ne_zero (prod_ne_zero_iff.mpr (fun j _ =>
    Nat.cast_ne_zero.mpr (hn.1 j).ne'))) (prod_ne_zero_iff.mpr fun i _ => (hn.2 i).jne _)

lemma Rows.transfer
    (B : Budget u H (menu (Z u s) (Z u a) (Z u q) (Z u w) (Z u b) (Z u r)
      (lift u x) (lift u y))
      (density (variableAt u M) (Z u s) (Z u a) (Z u q) (Z u w) (Z u b) (Z u r)
      (lift u x) (lift u y) (lift u z)))
    {ε : ℝ} (p : 0<ε) :
    ∀ᶠ n in u,net M s a q r x y z n ≤ charge ℚ ℚ + ε*H n := by
  have f : ∀ᶠ n in u,∀ t j,menuAt s a q w b r x y n t j =
      (menu (Z u s) (Z u a) (Z u q) (Z u w) (Z u b) (Z u r) (lift u x) (lift u y) t j).rep n :=
    eventually_all.mpr fun t => eventually_all.mpr fun j => mk_eq_iff.mp (liftmenu t j).symm
  have g : ∀ᶠ n in u,∀ t,densityAt M s a q w b r x y z n t =
      (density (variableAt u M) (Z u s) (Z u a) (Z u q) (Z u w) (Z u b) (Z u r)
      (lift u x) (lift u y) (lift u z) t).rep n :=
    eventually_all.mpr fun t => mk_eq_iff.mp (liftdensity t).symm
  filter_upwards [f,g,e,B ε p] with n h v a' c
  refine total a'.1 _ _ _ _ (fun i => (a'.2 i).rne) (fun i => (a'.2 i).jne)
    (fun _ => benefit_mean) (fun i => (a'.2 i).pick) ?_
  intro sel
  have d := c sel
  simp only [←h,←v] at d
  exact d

#print axioms Rows.dne
#print axioms Rows.transfer
end
end SigmaDouble
