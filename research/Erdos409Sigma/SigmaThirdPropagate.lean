import SigmaThirdPoise

/-! The third base has nonzero derivative in the q direction. -/

namespace SigmaThird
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

open SigmaBorder (High Scale subpower Order phi_nz base_reg enter 
    no_phi high_nat scale_base frozen_div frozen_phi budget_height level)
variable {α β γ : ℝ} {f g : U u} {R D₁ D₂ : Partial l} {n : ℕ}

variable (v : Slice q b r z c P Q G)
include v

lemma Slice.quotient (h : Q (variableAt u z)=0) :
    move P z (variableAt u c)/variableAt u z^2∈regular l := by
  have k : move P z (move P z (variableAt u z))=0 :=
    (move P z).map_algebraMap (⟨_,SigmaTables.initial l (v.constant h)⟩ : constants l)
  have e := euler_third v.derivative (frozen_phi _ (by rw [move_apply,v.dr,mul_zero])) rfl k
  have j := v.repeat_value h v.mc (v.kills h) (nat_mem l c)
  have m : (12:U u)*move P z (variableAt u z)^2∈Base l :=
    mul_mem (by simp : (12:U u)∈Base l) (pow_mem (v.constant h) 2)
  convert mul_mem (base_reg (inv_mem m)) j using 1
  rw [←div_eq_inv_mul,div_eq_div_iff (pow_ne_zero _ v.nz)
    (mul_ne_zero (by norm_num : (12:U u)≠0) (pow_ne_zero _ (v.ne_z h)))]
  rw [mul_comm,←e,mul_comm]

lemma Slice.propagate (hc : Scale u N 2 (variableAt u c)) : Q (variableAt u z)≠0 := by
  intro h
  have s := v.zsize.1.times v.zsize.1 v.nz v.nz
  rw [←sq] at s
  have b := v.lowering v.mc (nat_mem l c) (v.kills h) (by norm_num) hc
  exact v.ne_c h (s.force (v.quotient h) b (by norm_num) (pow_ne_zero _ v.nz))

#print axioms Slice.quotient
#print axioms Slice.propagate
end
end SigmaThird
