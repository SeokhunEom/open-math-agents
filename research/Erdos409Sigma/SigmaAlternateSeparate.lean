import SigmaJointCommon

/-! A different scaling forces the alternative base to be a unit at the true successor. -/

namespace SigmaAlternate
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

lemma avoid (f : Window a q r b P Q) (m : t∈constants l) (n : t≠0) (h : t≠1)
    (v : SigmaCorrespondence.Step (variableAt u a/t^2) (t*variableAt u q) x y)
    (k : x∈ringAt l) (j : y∈ringAt l) : y⁻¹∈place u r := by
  by_contra e
  have z := prime_nz f.prime
  have c : SigmaCorrespondence.Step (variableAt u a/t^2) (t*variableAt u q) x
      (y/variableAt u r*variableAt u r) := by rwa [div_mul_cancel₀ _ z]
  have g : SigmaCorrespondence.Separates (constants l) (place u r)
      (variableAt u q) (variableAt u r) := f.avoid
  exact h (g.unique (SigmaBracketBound.step f.step) c n z m (f.ring (scalar m))
    (fall_mem f.prime e (f.ring j)) (f.ring (SigmaTables.includes (nat_mem l _)))
    (f.ring k) (f.ring (SigmaTables.includes (nat_mem l _)))
    (f.ring (SigmaTables.includes (nat_mem l _))))

#print axioms avoid
end
end SigmaAlternate
