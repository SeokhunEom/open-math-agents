import SigmaLocal3Charts

/-! Record the signed real contribution and the finite denominator correction. -/

namespace SigmaLocal3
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
open SigmaTables (Broad plain coords constants Partial)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
open SigmaDouble (Band fiber_packet relabel)
open ArithmeticJacobian SigmaSum
open SigmaSaving (rat)
open SigmaThreeMin (phi)
open SigmaVolume3 (Good Profit view coeff logs)
variable {n M a q b r c z t w : ℕ} {x : Fin 3 → ℚ} {y : ℚ} {v : FinPlace ℚ}


def gross (a q t r z : ℕ) := log (norm r z) - (log a+log q+log t)

def score (a q t r z : ℕ) (x : Fin 3 → ℚ) (y : ℚ) :=
  max (gross a q t r z) (log (y:ℝ) - ∑ j,log (x j:ℝ))

def price (M a q t r z : ℕ) (x : Fin 3 → ℚ) (y : ℚ) :=
  den (M*y)-2*(∑ j,den (x j)) + (score a q t r z x y + log M)

def gain (M a q t r z : ℕ) (x : Fin 3 → ℚ) (y : ℚ) (v : Place ℚ) :=
  localDen (M*y) v-2*(∑ j,localDen (x j) v)+arch v (score a q t r z x y+log M)
    -log (v.abv ((M:ℚ)*norm r z))

lemma mean : HasMean (gain M a q t r z x y) (price M a q t r z x y) := by
  have e := hasMean_sum (s:=univ) (f:=fun j => localDen (x j))
    (m:=fun j => den (x j)) (fun _ _ => den_mean _)
  have h := (((den_mean (M*y)).sub (e.const_mul 2)).add
    (hasMean_arch (score a q t r z x y+log M))).sub (hasMean_log ((M:ℚ)*norm r z))
  rw [sub_zero] at h
  exact h

#print axioms mean
end
end SigmaLocal3
