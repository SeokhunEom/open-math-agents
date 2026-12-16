import SigmaTablesForced

/-! Two coprime scalings cannot both absorb the same large denominator. -/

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
open SigmaExcess (den_eq split_height)
open SigmaTables (Broad plain coords input atIndex record)
open SigmaOrbit (boundedHeight)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y z : ℚ} {a q b r M T k m n D K : ℕ} {ε C B : ℝ}

lemma scale_int (x : ℚ) (t : ℤ) : den ((t:ℚ)*x) ≤ den x := by
  have h := cost_dvd (Rat.mul_den_dvd (t:ℚ) x)
  rw [den_eq,den_eq]
  simpa only [SigmaDenominators.cost,Rat.den_intCast,Nat.cast_one,Real.log_one,zero_add] using h

lemma coprime (h : M.Coprime T) (x : ℚ) :
    den x ≤ den (M*x)+den (T*x) := by
  let d := M.gcdA T
  let e := M.gcdB T
  have a : (1:ℚ)=(M:ℚ)*d+(T:ℚ)*e := by
    have f := Nat.gcd_eq_gcd_ab M T
    rw [h.gcd_eq_one] at f
    exact_mod_cast f
  have b : x = d*(M*x)+e*(T*x) := by linear_combination x*a
  have t : den x ≤ den (d*(M*x))+den (e*(T*x)) := by
    conv_lhs => rw [b]
    rw [den_eq,den_eq,den_eq]
    exact cost_dvd (Rat.add_den_dvd ..)
  exact t.trans (add_le_add (scale_int ..) (scale_int ..))

lemma stretch (m : 0<M) (p : x≠0) :
    log M+log (x:ℝ) ≤ height (M*x) := by
  have h := den_eq ((M:ℚ)*x)
  rw [split_height,h]
  apply le_trans _ (le_add_of_nonneg_left (cost_pos _))
  unfold size
  rw [Rat.cast_mul,Rat.cast_natCast,Real.log_mul (by positivity)
    (by exact_mod_cast p : (x:ℝ)≠0)]
  exact le_max_right ..

#print axioms scale_int
#print axioms coprime
#print axioms stretch
end
end SigmaDouble
