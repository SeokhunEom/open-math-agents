import SigmaHalfBandUnit

/-! Reverse a nonconstant one-variable dependence on the common surface and compose dependences. -/

namespace SigmaHalfBand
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
open SigmaSharp (factor area derivatives output components cancel divide_num)
open SigmaThreeMin (Step)
variable {M T : ℕ → ℕ}
variable {G : IntermediateField (constants l) (U u)}
open SigmaBand (margin)
variable {X Y D H : U u}
open SigmaJoint (rel scalar)
open SigmaCorrespondence (phi)
open SigmaTableFactor (signed constant)
variable {Y₀ : ℕ → ℕ}
open SigmaBand (dependent local_unit regular_Q precise)
open SigmaAlternate (SmallInt)
variable {β : ℝ}

lemma reverse (f : Window a q r b P Q) (j : x∈belongs l a q)
    (k : y∈belongs l a q) (h : x∉constants l)
    (g : IsAlgebraic (adjoin (constants l) {y}) x) :
    IsAlgebraic (adjoin (constants l) {x}) y := by
  apply dependent f j k h
  let D := SigmaJacobianPlane.coord (variableAt u r) P Q y
  have d : D y=0 := by rw [show D=SigmaJacobianPlane.coord _ P Q y from rfl,
    SigmaJacobianPlane.eval_coord];ring
  have t : D x=0 := deriv_zero_of_isAlgebraic_adjoin g
    (fun _ v => by rw [Set.mem_singleton_iff.mp v];exact d)
  unfold D at t
  rw [SigmaJacobianPlane.eval_coord] at t
  unfold jac
  linear_combination -t

lemma compose (a : IsAlgebraic (adjoin (constants l) {x}) y)
    (b : IsAlgebraic (adjoin (constants l) {y}) w) :
    IsAlgebraic (adjoin (constants l) {x}) w := by
  apply isAlgebraic_iff_deriv_zero.mpr
  intro D
  let T : Partial l := D.restrictScalars (constants l)
  have d : T x=0 := D.map_algebraMap ⟨_,mem_adjoin_simple_self _ _⟩
  have v : T y=0 := deriv_zero_of_isAlgebraic_adjoin a
    (fun _ g => by rw [Set.mem_singleton_iff.mp g];exact d)
  show T w=0
  exact deriv_zero_of_isAlgebraic_adjoin b
    (fun _ g => by rw [Set.mem_singleton_iff.mp g];exact v)

#print axioms reverse
#print axioms compose
end
end SigmaHalfBand
