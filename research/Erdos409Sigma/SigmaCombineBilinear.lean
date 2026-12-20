import SigmaCombineArea

/-! The scaled Jacobian is bilinear on the integral combinations used in interpolation. -/

namespace SigmaCombine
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
open SigmaJoint (joint row joint_pos)
variable {B C : ℕ → ℕ} {f : ℕ → ℕ → ℕ}

lemma left (P Q : Partial l) (r : ℕ → ℕ) (x y z : U u) (j : ℕ) :
    jac P Q (variableAt u r) (x+(j:U u)*y) z =
      jac P Q (variableAt u r) x z+(j:U u)*jac P Q (variableAt u r) y z := by
  simp only [jac,map_add,Derivation.leibniz,Derivation.map_natCast,smul_eq_mul,mul_zero,add_zero]
  ring

lemma right (P Q : Partial l) (r : ℕ → ℕ) (x y z : U u) (j : ℕ) :
    jac P Q (variableAt u r) z (x+(j:U u)*y) =
      jac P Q (variableAt u r) z x+(j:U u)*jac P Q (variableAt u r) z y := by
  simp only [jac,map_add,Derivation.leibniz,Derivation.map_natCast,smul_eq_mul,mul_zero,add_zero]
  ring

#print axioms left
#print axioms right
end
end SigmaCombine
