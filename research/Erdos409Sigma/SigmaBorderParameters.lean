import SigmaBorderOriginal

/-! The scale-dependent Jacobian coefficients and the discrepancy are invariant under the common derivation. -/

namespace SigmaBorder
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
open SigmaPlace (place mem_place prime_nz clear_mk)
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
open SigmaPackBox (Low Fit width controlled)
open SigmaJoint (rel scalar)
open SigmaCombine (Budget both debt)
open SigmaCorrespondence (phi)
variable {B K : ℕ → ℕ} {k : ℕ} {ε : ℝ}
open SigmaCombine (triple ok)
open SigmaOrbit (boundedHeight)
variable {α β γ : ℝ} {f g h : U u}
open SigmaPlace (invertible nat_place oust)
variable {A₀ A₁ A₂ A₃ : U u}
open SigmaJacobianPlane (plane plane_act coord eval_coord)
open SigmaBracketBound (fieldAt)
open SigmaOrbit (piece)
variable {L₀ : Set (U u)}

abbrev ratio (t q : U u) := phi (t*q)/t^2/phi q

lemma frozen_phi (D : Partial l) (i : D x=0) : D (phi x)=0 := by
  rw [SigmaCorrespondence.phi,sq,map_add,map_add,Derivation.leibniz,i,Derivation.map_one_eq_zero]
  simp

lemma frozen_div (D : Partial l) (i : D x=0) (j : D y=0) : D (x/y)=0 := by
  rw [div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,i,j]
  simp

variable (v : Window a q r b P Q) (j : Fork l a q x y t)
include v j

lemma Window.freeze : flow P Q q r y (phi (t*variableAt u q)/t^2)=0 := by
  refine frozen_div _ (frozen_phi _ ?_) ?_
  · rw [Derivation.leibniz,v.fixed j.scale,v.flat,smul_zero,smul_zero,add_zero]
  rw [sq,Derivation.leibniz,v.fixed j.scale,smul_zero,add_zero]

lemma Window.d_ratio : flow P Q q r y (ratio t (variableAt u q))=0 :=
  frozen_div _ (v.freeze j) (frozen_phi _ (v.flat y))

lemma Window.d_residual :
    flow P Q q r y (x*y^2-ratio t (variableAt u q)*(variableAt u b*variableAt u r^2))=0 := by
  rw [map_sub,v.right j,Derivation.leibniz,v.d_ratio j,smul_zero,add_zero,smul_eq_mul,
    v.left,sub_eq_zero,ratio]
  field_simp [no_phi (variableAt u q)]

#print axioms frozen_phi
#print axioms frozen_div
#print axioms Window.freeze
#print axioms Window.d_ratio
#print axioms Window.d_residual
end
end SigmaBorder
