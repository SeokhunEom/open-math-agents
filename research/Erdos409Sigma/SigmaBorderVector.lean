import SigmaBorderInputs
import SigmaBorderMotion

/-! Equations for the derivatives of the two outputs and a Bezout identity for the rescaled branch. -/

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

variable (v : Window a q r b P Q) (j : Fork l a q x y t)
include v

lemma Window.origin (y : U u) :
    variableAt u r * flow P Q q r y (variableAt u b) +
    2*variableAt u b * flow P Q q r y (variableAt u r) = y*phi (variableAt u q) := by
  rw [v.motion,v.motion,←v.identity]
  ring

lemma Window.left (y : U u) :
    flow P Q q r y (variableAt u b*variableAt u r^2)=
      phi (variableAt u q)*(variableAt u r*y) := by
  simp only [sq,Derivation.leibniz,smul_eq_mul]
  linear_combination variableAt u r*v.origin y

include j
lemma Window.right :
    flow P Q q r y (x*y^2)=phi (t*variableAt u q)/t^2*(y*variableAt u r) := by
  rw [div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ j.nz)]
  simp only [sq,Derivation.leibniz,smul_eq_mul]
  rw [v.motion,v.motion]
  have h := change v j.scale j.nz j.eq
  linear_combination -y*h

lemma Window.bezout :
    variableAt u r=(variableAt u a+t^2)*
      (y*flow P Q q r y x+2*x*flow P Q q r y y)-variableAt u r*x*y^2 := by
  rw [v.motion,v.motion]
  apply mul_right_cancel₀ (j.high.nz l zero_lt_one)
  linear_combination -division v j.scale j.nz j.eq y

#print axioms Window.origin
#print axioms Window.left
#print axioms Window.right
#print axioms Window.bezout
end
end SigmaBorder
