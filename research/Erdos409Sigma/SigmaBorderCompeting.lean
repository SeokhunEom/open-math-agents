import SigmaBorderVector
import SigmaBorderSquare

/-! Neither square base can be an eigenvector of the common motion. The alternate cofactor moves. -/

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

lemma Extension.vary :
    y*flow P Q q r y (flow P Q q r y y)≠(flow P Q q r y y)^2 := by
  intro s
  have a : variableAt u a+t^2∈regular l :=
    add_mem (nat_mem l a) (pow_mem (base_reg j.small) _)
  apply v.no_square (v.avoid j) j.high
  refine square_clear (j.high.nz l zero_lt_one) j.second.2
    (sub_mem (mul_mem a (v.good j j.first).2)
      (mul_mem (mul_mem v.rq.2 j.first.2) j.second.2))
    (mul_mem (mul_mem a (by simp : (2:U u)∈regular l)) j.first.2)
    (v.good j j.second).2 (v.good j (v.good j j.second)).2 ?_ s
  linear_combination v.bezout j

lemma Extension.moves : flow P Q q r y x≠0 := by
  intro s
  have a : variableAt u a+t^2∈regular l :=
    add_mem (nat_mem l a) (pow_mem (base_reg j.small) _)
  have h := (v.output_size j).1
  have n := h.nz l (by norm_num)
  apply prime_nz v.prime
  refine h.force (l:=l) ?_ (v.ra j) (by norm_num) n
  convert sub_mem (mul_mem (mul_mem a (by simp : (2:U u)∈regular l)) (v.good j j.second).2)
    (mul_mem v.rq.2 (pow_mem j.second.2 2)) using 1
  rw [div_eq_iff n]
  have e := v.bezout j
  rw [s] at e
  linear_combination e

#print axioms Extension.vary
#print axioms Extension.moves
end
end SigmaBorder
