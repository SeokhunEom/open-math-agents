import SigmaBorderVector
import SigmaBorderMoving

/-! The two original logarithmic derivatives are nonstationary by testing at the two original primes. -/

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

variable (v : Extension a q r b z c P Q) (j : Fork l a q x y t)
include v j

lemma Extension.move_r :
    variableAt u r*flow P Q q r y (flow P Q q r y (variableAt u r))≠
      (flow P Q q r y (variableAt u r))^2 := by
  refine move_at l v.prime v.big_r (v.origin y)
    (mul_ne_zero (j.high.nz l zero_lt_one) (no_phi _)) ?_ (v.good j v.bq).2
    (mul_mem (by simp) v.bq.2) (v.good j v.rq).2 (v.good j (v.good j v.rq)).2
  rw [mul_inv_rev]
  exact mul_mem v.phi_r (v.avoid j)

lemma Extension.move_b :
    variableAt u b*flow P Q q r y (flow P Q q r y (variableAt u b))≠
      (flow P Q q r y (variableAt u b))^2 := by
  have p := v.step.mono fun _ h => h.dst.ap
  have n := j.high.nz l zero_lt_one
  refine move_at l p (v.step.mono fun _ h => h.dst.la.le) ?_
    (mul_ne_zero n (no_phi (variableAt u q))) ?_
    (mul_mem (by simp : (2:U u)∈regular l) (v.good j v.rq).2) v.rq.2
    (v.good j v.bq).2 (v.good j (v.good j v.bq)).2
  · linear_combination v.origin y
  rw [mul_inv_rev]
  exact mul_mem v.phi_b (reg_cross p (v.size_y j) n j.second.2 (v.ab j).2)

#print axioms Extension.move_r
#print axioms Extension.move_b
end
end SigmaBorder
