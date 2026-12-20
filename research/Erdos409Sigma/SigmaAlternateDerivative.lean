import SigmaJointScalar

/-! For an alternative factorization, the scaled gradient is divisible by the new base. -/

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

lemma change (f : Window a q r b P Q) (m : t∈constants l) (n : t≠0)
    (v : SigmaCorrespondence.Step (variableAt u a/t^2) (t*variableAt u q) x y) :
    variableAt u r * phi (t*variableAt u q) =
      y*t^2*(y*rel P r x+2*x*rel P r y) := by
  have s : x*y^2*t^2+t^2=(variableAt u a+t^2)*phi (t*variableAt u q) := by
    unfold SigmaCorrespondence.Step at v
    field_simp at v
    linear_combination v
  have i : P t=0 := P.map_algebraMap ⟨_,m⟩
  have j : P (variableAt u q)=0 := f.basis.2.1
  have k : P (variableAt u a)=1 := f.basis.1
  have g := congrArg P s
  simp only [phi,pow_two,map_add,Derivation.leibniz,Derivation.map_one_eq_zero,
    smul_eq_mul,i,j,k,mul_zero,mul_one,add_zero,zero_add] at g
  unfold rel phi
  linear_combination -(variableAt u r)*g

#print axioms change
end
end SigmaAlternate
