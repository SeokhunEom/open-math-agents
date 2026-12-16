import SigmaSharpCancellation

/-! Keep the entire real contribution, even if both available charts have negative value. -/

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

def realPart (M a q r : ℕ) (x y z : ℚ) :=
  max (log r-log a-log q) (log (z:ℝ)-log (x:ℝ)-log (y:ℝ)) + log M

def localIncome (M a q r : ℕ) (x y z : ℚ) (v : Place ℚ) :=
  localDen (M*z) v-2*(localDen x v + localDen y v)+arch v (realPart M a q r x y z) -
    log (v.abv (M*(r:ℚ)))

lemma local_mean : HasMean (localIncome M a q r x y z) (income M a q r x y z) := by
  have h := (((den_mean (M*z)).sub (((den_mean x).add (den_mean y)).const_mul 2)).add
    (hasMean_arch (realPart M a q r x y z))).sub (hasMean_log (M*(r:ℚ)))
  rw [sub_zero,drop] at h
  convert h using 1
  · rfl
  unfold income price realPart
  ring

lemma real_chart (h : Valid M a q w b r x y z) (v : NumberField.InfinitePlace ℚ) :
    ∃ t,realPart M a q r x y z ≤ log ((Place.inf v).abv
      (M*(r:ℚ)*jaclog (M:ℚ) a q w b r x y z t)) -
      penalty (.inf v) (row (a:ℚ) q w b r x y t) := by
  have e (t) : penalty (.inf v) (row (a:ℚ) q w b r x y t)=0 :=
    le_antisymm (penalty_le ..) (penalty_nonneg ..)
  have pm := h.pm
  have pr := h.pr
  have pa := h.pa
  have pq := h.pq
  unfold realPart
  rcases le_total (log r-log a-log q) (log (z:ℝ)-log (x:ℝ)-log (y:ℝ)) with p|p
  · refine ⟨.probe,?_⟩
    rw [e,sub_zero,real_log,max_eq_right p]
    have X : (x:ℝ)≠0 := by exact_mod_cast h.nx
    have Y : (y:ℝ)≠0 := by exact_mod_cast h.ny
    have Z : (z:ℝ)≠0 := by exact_mod_cast h.nz
    simp only [jaclog,SigmaDouble.factor,row,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
      Rat.cast_mul,Rat.cast_div,Rat.cast_natCast]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),Real.log_div Z (by positivity),Real.log_mul X Y]
    linarith
  refine ⟨.raw,?_⟩
  rw [e,sub_zero,real_log,max_eq_left p]
  simp only [jaclog,SigmaDouble.factor,row,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_one]
  rw [←mul_div_assoc,mul_one,Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
  linarith

#print axioms local_mean
#print axioms real_chart
end
end SigmaSharp
