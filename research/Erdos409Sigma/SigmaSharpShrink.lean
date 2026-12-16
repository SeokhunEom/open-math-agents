import SigmaSharpComponents

/-! Below the ninth-power margin a short Hamiltonian lowers height and its second derivative vanishes. -/

namespace SigmaSharp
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
open SigmaExcess (den_eq split_height)
open SigmaTables (Broad plain coords input atIndex record)
open SigmaOrbit (boundedHeight)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y z : ℚ} {a q b r M T k m n D K : ℕ} {ε C B : ℝ}
open SigmaDouble
variable {w : ℕ}

lemma den_le_height (x : ℚ) : den x≤height x := by
  rw [split_height]
  exact le_add_of_nonneg_right (size_nn _)

lemma log_abs (x : ℚ) : log (x:ℝ)+den x≤height x := by
  rw [split_height,add_comm]
  exact add_le_add le_rfl (le_max_right ..)

lemma num_nonneg (p : z≠0) : 0 ≤ den z + log (z:ℝ) := by
  rw [←signed z p]
  exact Real.log_nonneg (by
    exact_mod_cast (show 1≤z.num.natAbs from Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr p)))

lemma shrink (p : 0<C) (h : height x ≤ C/8) (g : height y ≤ 10*C/9) (d : den y ≤ 0)
    (l : log a+log q-log r-C ≤ C/9) (u : price a q r x y z+C ≤ 1/200*C) :
    height z ≤ 37/100*C := by
  unfold price at u
  have m := le_max_left (log r-log a-log q) (log (z:ℝ)-log (x:ℝ)-log (y:ℝ))
  have w := le_max_right (log r-log a-log q) (log (z:ℝ)-log (x:ℝ)-log (y:ℝ))
  rw [split_height,size,add_max]
  refine max_le ?_ ?_
  · linarith only [h,d,l,u,m,den_le_height x,p]
  linarith only [h,g,d,u,w,den_le_height x,log_abs x,log_abs y,p]

lemma annihilate (p : 0<C) (h : height x ≤ C/8) (g : height y ≤ 37/100*C)
    (u : price a q r x y z+C ≤ 1/200*C) (nz : z≠0) : False := by
  unfold price at u
  have w := le_max_right (log r-log a-log q) (log (z:ℝ)-log (x:ℝ)-log (y:ℝ))
  linarith only [p,h,g,u,w,den_le_height x,den_le_height y,log_abs x,log_abs y,num_nonneg nz]

#print axioms shrink
#print axioms annihilate
end
end SigmaSharp
