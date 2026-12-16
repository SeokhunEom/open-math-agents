import SigmaOrbitIntegral

/-! Clearing a finite list of denominators at arbitrary polynomial height. -/

namespace SigmaOrbit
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
open SigmaBracketBound SigmaJacobianPlane
open SigmaThreeMin (Step)
variable {u : Ultrafilter ℕ} {N q a r b : ℕ → ℕ} {l : Tendsto N u atTop}
variable {P Q : Partial l} {x y c : U u} {S T : Set (U u)} {I J : Type} {k m : ℕ}

lemma integer_bound {j : ℕ} {n : ℕ} (hn : 0< n) {z : ℤ} (h : height (z:ℚ)≤j*log n) :
    |z|≤((n^j:ℕ):ℤ) := by
  rw [height_intCast,Int.norm_eq_abs] at h
  have a : (1:ℝ)≤ max 1 |(z:ℝ)| := le_max_left ..
  have k : log (max 1 |(z:ℝ)|) ≤ log ((n:ℝ)^j) := by
    rw [Real.log_pow]
    exact h
  have y := (Real.log_le_log_iff (zero_lt_one.trans_le a) (by positivity)).mp k
  exact_mod_cast (le_max_right _ _).trans y

theorem box [Fintype I] (l : Tendsto N u atTop)
    (x : I → U u) (h : ∀ t,x t∈regular l) (b : ∀ t,Tiny u (rate N) (fun i => height ((x t).rep i)-m*rate N i)) :
    IntegralList N (m+1) x := by
  choose y e using scaled x
  let p : ℕ → ℚ := fun i => (product x i:ℚ)
  refine ⟨liftQ u p,y,?_,?_,?_⟩
  · exact mk_ne_zero.mpr (.of_forall fun i => by
      unfold p
      exact_mod_cast (product_pos x i).ne')
  · intro t
    rw [←mk_rep (x t),←map_mul]
    exact congrArg (liftQ u) (funext fun i => e i t)
  have a (t : I) := Tiny.add (product_small l x h) (show
      Tiny u (rate N) (fun i => height ((x t).rep i)-m*rate N i) from b t)
  filter_upwards [eventually_all.mpr (fun t => a t 1 zero_lt_one),
      l.eventually (eventually_gt_atTop 0)] with i hi pn
  intro t
  apply integer_bound pn
  rw [←e i t]
  apply (height_mul_le ..).trans
  have k := hi t
  unfold rate at k
  push_cast
  linarith

#print axioms integer_bound
#print axioms box
end
end SigmaOrbit
