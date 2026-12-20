import SigmaThirdSlice

/-! If the next base is constant in the q direction then z times the b derivative preserves its kernel and regularity. -/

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

lemma Slice.nz : variableAt u z≠0 := v.zsize.1.nz l zero_lt_one

lemma Slice.speed (i : x∈G) : move P z x∈G := by
  rw [move_apply]
  exact mul_mem v.mz (v.keep _ i)

variable (h : Q (variableAt u z)=0)
include h

lemma Slice.fixed (w : Q x=0) : Q (move P z x)=0 := by
  rw [move_apply,Derivation.leibniz,h,←v.co x,w,map_zero,smul_zero,smul_zero,add_zero]

lemma Slice.closed (i : x∈G) (w : Q x=0) (g : x∈regular l) :
    move P z x∈regular l := by
  apply regular_speed v.mq v.qsize.2 v.dq (v.speed i) (v.fixed h w)
  intro y j t
  rw [←depart w]
  exact v.reg _ i _ j g t

lemma Slice.kills : Q (variableAt u c)=0 := by
  have e := congrArg Q (SigmaBracketBound.step v.step)
  simp only [sq,map_add,Derivation.map_one_eq_zero,Derivation.leibniz,h,v.qb,v.qr,
    smul_eq_mul,mul_zero,add_zero,zero_add] at e
  exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero v.nz v.nz)

lemma Slice.repeat_value (i : x∈G) (w : Q x=0) (g : x∈regular l) :
    move P z (move P z (move P z x))∈regular l :=
  v.closed h (v.speed (v.speed i)) (v.fixed h (v.fixed h w))
    (v.closed h (v.speed i) (v.fixed h w) (v.closed h i w g))

#print axioms Slice.nz
#print axioms Slice.speed
#print axioms Slice.fixed
#print axioms Slice.closed
#print axioms Slice.kills
#print axioms Slice.repeat_value
end
end SigmaThird
