import SigmaBandCurve

/-! Implicit differentiation of an algebraic function in the old base is regular at the new one. -/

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

lemma regular_Q (f : Window a q r b P Q)
    (h : IsAlgebraic (adjoin (constants l) {variableAt u q}) x) :
    Q x∈place u r := by
  let K := adjoin (constants l) {variableAt u q}
  have k : ∀ y∈K,Q y∈K.acl := by
    intro y hy
    apply SigmaSharp.adjoin_values (le_acl K) _ hy
    intro z hz
    rw [Set.mem_singleton_iff.mp hz,show Q (variableAt u q)=1 from f.basis.2.2.2]
    exact one_mem _
  exact SigmaLocalization.closed (F:=K) f.prime (fun _ => f.line)
    (mem_acl.mp (SigmaSharp.preserve (le_acl K) k (mem_acl.mpr h) h))

#print axioms regular_Q
end
end SigmaBand
