import SigmaLocalizationIntegral

/-! The vanishing Jacobian criterion over the constant field of the surface. -/

namespace SigmaBand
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
open SigmaTables (listed ringAt allowed)
variable {a q b r z c p N₁ : ℕ → ℕ} {x y t w : U u} {m d : ℕ}
open SigmaPlace (Window place mem_place prime_nz clear_mk)
open SigmaSharp (belongs)
open SigmaTables (Partial)
open Polynomial
variable {P Q : Partial l} {s : U u} {F : IntermediateField (constants l) (U u)}
open SigmaPlace (tangent fall_table no_inverse fall_mem)
open SigmaTables (bounded)
open SigmaTables (jac)
open SigmaSharp (source_mem zero_partials coordinates den_le_height log_abs num_nonneg price)
open SigmaGenericPair (pair)
open SigmaLocalization (fractions)
open ArithmeticJacobian SigmaSum
open SigmaExcess (split_height den_eq)
variable {δ η : ℝ} {P₁ Q₁ : Partial l}

lemma dependent (f : Window a q r b P Q) (g : x∈belongs l a q)
    (h : y∈belongs l a q) (e : x∉constants l)
    (z : jac P Q (variableAt u r) x y=0) :
    IsAlgebraic (adjoin (constants l) {x}) y := by
  have j := (mul_eq_zero.mp z).resolve_left (prime_nz f.prime)
  apply isAlgebraic_iff_deriv_zero.mpr
  intro d
  let D : Partial l := d.restrictScalars (constants l)
  have v : D x=0 := d.map_algebraMap ⟨_,mem_adjoin_simple_self _ _⟩
  rw [coordinates f.basis g D] at v
  change D y=0
  rw [coordinates f.basis h D]
  by_cases p : P x=0
  · have k : Q x≠0 := fun w => e (zero_partials f.basis (mem_acl.mp g) p w)
    apply mul_left_cancel₀ k
    linear_combination Q y*v-D (variableAt u a)*j
  apply mul_left_cancel₀ p
  linear_combination P y*v+D (variableAt u q)*j

#print axioms dependent
end
end SigmaBand
