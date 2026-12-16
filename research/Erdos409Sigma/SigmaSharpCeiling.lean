import SigmaSharpGather

/-! A poor modulus bounds the entire denominator by a power of the original level. -/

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

lemma ceiling (pr : 0<r) (m : 0<M)
    (u : log a≤3*C) (v : log q≤2*C) (hx : den x≤C) (hy : den y≤C)
    (h : income M a q r x y z ≤ ε*C) :
    log z.den ≤ (9+ε)*C := by
  have d : log (cut M z) ≤ log M := log_le_nat (cut_pos _ _)
    (Nat.le_of_dvd m (Nat.gcd_dvd_left ..))
  have w : 0≤log r := Real.log_nonneg (by exact_mod_cast pr)
  unfold income price at h
  rw [den_eq z,SigmaDenominators.cost] at h
  linarith only [h,u,v,d,hx,hy,w,le_max_left (log r-log a-log q)
    (log (z:ℝ)-log (x:ℝ)-log (y:ℝ))]

lemma log_power (p : 0<a) (h : a≤n^m) : log a ≤ m*log n := by
  simpa only [Nat.cast_pow,Real.log_pow] using log_le_nat p h

#print axioms ceiling
#print axioms log_power
end
end SigmaSharp
