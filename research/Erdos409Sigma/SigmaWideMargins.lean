import SigmaWideTrack

/-! Logarithmic margins from the product bound below nine quarters. -/

namespace SigmaWide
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
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (exps expansion witness)
open SigmaCorrespondence (Triple)
open SigmaWidePath (Tables suffix indexed select)
open SigmaStateRules (input Form onForm)
open SigmaConvert (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
variable {p : ℕ → Form}
open SigmaPlace (region Window)
open SigmaSharp (belongs)
open SigmaBand (cap margin slack)
open SigmaGenericPair (pair)
open SigmaTables (Partial bounded)
variable {P Q : Partial l} {v w : ℤ}
variable (t : Track d e u N) (v : ℤ)

def gap (d e : ℕ) : ℝ := (d:ℝ)/e

def width (d e : ℕ) : ℝ := (gap d e+1/4)/2

lemma room (k : 4*d<e) :
    gap d e<width d e ∧ 4*width d e<1 ∧ 4*gap d e<1 := by
  have h : 4*gap d e < 1 := by
    unfold gap
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ (by exact_mod_cast (by omega : 0<e) : (0:ℝ)<e)).mpr
    rw [one_mul]
    exact_mod_cast k
  unfold width
  exact ⟨by linarith,by linarith,h⟩

lemma scope.logarithm {N a q : ℕ} (s : scope d e N a q) (k : 4*d<e)
    (ha : N<a) (hq : N<q) (p : 0<N) :
    log a+log q-2*log N ≤ gap d e * log N := by
  have a₀ := p.trans ha
  have q₀ := p.trans hq
  have t := log_le_nat (pow_pos (Nat.mul_pos (p.trans ha) (p.trans hq)) e) s
  rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow,
    Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at t
  unfold gap
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by exact_mod_cast (by omega : 0<e) : (0:ℝ)<e)).mpr
  push_cast at t
  linarith only [t]

#print axioms room
#print axioms scope.logarithm
end
end SigmaWide
