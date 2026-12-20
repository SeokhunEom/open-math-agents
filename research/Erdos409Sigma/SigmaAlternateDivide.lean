import SigmaAlternateDerivative
import SigmaAlternateSplit
import SigmaAlternateSeparate

/-! The two equations eliminate the cyclotomic multiplier from the divisibility. -/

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

lemma divide (f : Window a q r b P Q) (m : t∈constants l) (n : t≠0) (p : y≠0)
    (v : SigmaCorrespondence.Step (variableAt u a/t^2) (t*variableAt u q) x y)
    (k : x∈ringAt l) (j : y∈ringAt l) (d : D∈ringAt l)
    (b₁ : D*rel P r x ∈ ringAt l) (b₂ : D*rel P r y ∈ ringAt l) :
    D*variableAt u r/y∈ringAt l := by
  have s := change f m n v
  have w : D*variableAt u r/y =
      (variableAt u a*(t^2)⁻¹+1)*t^2*(y*(D*rel P r x)+2*x*(D*rel P r y))
      - D*variableAt u r*x*y := by
    unfold SigmaCorrespondence.Step at v
    rw [div_eq_mul_inv] at v
    rw [div_eq_iff p]
    linear_combination (D*(variableAt u a*(t^2)⁻¹+1))*s + D*(variableAt u r)*v
  have g := SigmaTables.includes (nat_mem l a)
  rw [w]
  exact sub_mem (mul_mem (mul_mem (add_mem (mul_mem g
    (scalar (inv_mem (pow_mem m 2)))) (one_mem _)) (pow_mem (scalar m) 2))
      (add_mem (mul_mem j b₁) (mul_mem (mul_mem (by norm_num : (2:U u)∈ringAt l) k) b₂)))
    (mul_mem (mul_mem (mul_mem d (SigmaTables.includes (nat_mem l r))) k) j)

#print axioms divide
end
end SigmaAlternate
