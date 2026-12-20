import SigmaFourthCapCost

/-! Leave adequate room for bounded images under the strict cofactor cap. -/

namespace SigmaFourthCap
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
open SigmaCapacity (Window fee level)
open SigmaSharp (belongs)
open SigmaBand (cap margin slack)
open SigmaGenericPair (pair)
open SigmaTables (Partial bounded)
variable {P Q : Partial l} {v w : ℤ}
open SigmaLocalization (fractions)
open SigmaPlace (place)
open SigmaTables (ringAt)
open SigmaControlled (Route)
open SigmaLocalization (chart chart_mem)
open SigmaPackBox (Low Fit)

def gap (d e : ℕ) : ℝ := (d:ℝ)/e

lemma room (k : d < e) : gap d e + 11*SigmaCapacity.fee e < 1 := by
  have p : (0:ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  have t : (d:ℝ)+1 ≤ e := by exact_mod_cast k
  unfold gap SigmaCapacity.fee SigmaCapacity.length
  push_cast
  field_simp
  linarith only [t]

lemma SmallChain.logarithm {N : ℕ} (s : SmallChain d e N a q) (k : d < e) :
    log (a 0)+log (q 0)-log (q 1)-log N ≤ gap d e * log N := by
  have g := SigmaTables.step s.two
  have a₀ := g.src.ap.pos
  have q₀ := g.src.qp.pos
  have r₀ := g.dst.qp.pos
  have p := g.src.scale
  have t := log_le_nat (pow_pos (Nat.mul_pos a₀ q₀) e) s.cost
  push_cast at t
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at t
  unfold gap
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by exact_mod_cast (by omega : 0<e) : (0:ℝ)<e)).mpr
  push_cast at t
  linarith only [t]

#print axioms room
#print axioms SmallChain.logarithm
end
end SigmaFourthCap
