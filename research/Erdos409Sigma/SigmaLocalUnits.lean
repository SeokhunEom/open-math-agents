import SigmaCrossFrames

/-! The regular units are small. The same conclusion holds for both components of a unit at a nonreal cube root of one. -/

namespace SigmaLocal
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
open SigmaGradeRing
open SigmaSum (size size_nn)
open SigmaExcess (split_height den_eq)
open SigmaDenominators (cost)
open SigmaJacobianClosure (size_height)
variable {u : Ultrafilter ℕ} {N p : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y z : U u}

lemma price (x : ℚ) : height x ≤ SigmaDenominators.cost x+SigmaDenominators.cost x⁻¹ := by
  by_cases e : x=0
  · simp [e,SigmaDenominators.cost]
  rw [height_log,SigmaDenominators.cost,SigmaDenominators.cost,Rat.den_inv_of_ne_zero e,
    ←Real.log_mul (by positivity) (by exact_mod_cast Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr e)),←Nat.cast_mul]
  have p := x.den_pos
  have n := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr e)
  exact Real.log_le_log (by positivity) (by exact_mod_cast max_le (Nat.le_mul_of_pos_left _ p) (Nat.le_mul_of_pos_right _ n))

lemma small_unit (a : x∈regular l) (b : x⁻¹∈regular l) : x∈Base l := by
  have e : liftQ u x.rep = x := mk_rep x
  rw [←e,mem_regular,liftQ,←mk_inv] at b
  change cheap u N (liftQ u x.rep⁻¹) at b
  apply mem_little.mpr
  exact ((mem_regular.mp a).add (cheap_mk.mp b)).mono (.of_forall fun i => price _)

def norm (x y : U u) := x^2-x*y+y^2

lemma price_part (a b : ℚ) : size a ≤ log 2+height (a^2-a*b+b^2) := by
  let h := a^2-a*b+b^2
  have nn := size_nn h
  have p : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
  apply le_trans _ (add_le_add_right (size_height h) _)
  apply max_le (by linarith)
  by_cases y : |(a:ℝ)|≤1
  · have r : log (a:ℝ) ≤ 0 := by rw [←Real.log_abs]; exact Real.log_nonpos (abs_nonneg _) y
    linarith
  have f : (h:ℝ) = (a:ℝ)^2-a*b+(b:ℝ)^2 := by simp [h]
  have w : |(a:ℝ)|≤2*(h:ℝ) := by
    nlinarith [sq_abs (a:ℝ),sq_nonneg ((a:ℝ)-b),sq_nonneg (b:ℝ)]
  have k : 0 < (h:ℝ) := by linarith [abs_nonneg (a:ℝ)]
  have t := Real.log_le_log (show 0 < |(a:ℝ)| by linarith) w
  rw [Real.log_abs,Real.log_mul (by norm_num) k.ne'] at t
  exact t.trans (add_le_add_right (le_max_right _ _) _)

lemma part (a : x∈regular l) (b : norm x y∈Base l) : x∈Base l := by
  have r := grade_zero.mpr b
  rw [norm,←mk_rep x,←mk_rep y,←map_pow,←map_pow,←map_mul,←map_sub,←map_add] at r
  have t := (test.mp r).2
  simp only [Nat.cast_zero,zero_mul,sub_zero,Pi.add_apply,Pi.sub_apply,Pi.pow_apply,Pi.mul_apply] at t
  apply mem_little.mpr
  refine ((mem_regular.mp a).add ((Tiny.const (rate_top l) (log 2)).add t)).mono (.of_forall fun i => ?_)
  rw [split_height,den_eq]
  exact add_le_add_right (price_part _ _) _

lemma parts (a : x∈regular l) (b : y∈regular l) (c : z∈regular l)
    (e : norm x y*z=1) : x∈Base l ∧ y∈Base l := by
  have n : norm x y∈regular l := add_mem (sub_mem (pow_mem a _) (mul_mem a b)) (pow_mem b _)
  have v := small_unit n (by rwa [inv_eq_of_mul_eq_one_right e])
  exact ⟨part a v,part b (by rw [show norm y x=norm x y by unfold norm;ring];exact v)⟩

#print axioms price
#print axioms small_unit
#print axioms price_part
#print axioms part
#print axioms parts
end
end SigmaLocal
