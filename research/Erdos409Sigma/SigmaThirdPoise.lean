import SigmaThirdEuler
import SigmaThirdKilled
import SigmaThirdExtremal

/-! Neither speed vanishes if the outgoing base is fixed by Q. -/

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

variable (h : Q (variableAt u z)=0)
include h

lemma Slice.ne_z : move P z (variableAt u z)≠0 := by
  intro e
  have t := v.derivative
  rw [e,mul_zero,zero_mul,add_zero] at t
  have p := v.step.mono fun _ i => i.dst.qp
  exact no_inverse p (SigmaBorder.factor_unit t (no_phi _)
    (enter l p (v.step.mono fun _ i => i.dst.lq.le)
      (v.closed h v.mc (v.kills h) (nat_mem l c))) v.at_z)

lemma Slice.ne_c : move P z (variableAt u c)≠0 := by
  intro e
  have t := v.derivative
  rw [e,mul_zero,zero_add,mul_comm] at t
  have p := v.step.mono fun _ i => i.dst.ap
  exact no_inverse p (SigmaBorder.factor_unit t (no_phi _)
    (enter l p (v.step.mono fun _ i => i.dst.la.le)
      (mul_mem (by simp : (2:U u)∈regular l) (v.closed h v.mz h (nat_mem l z)))) v.at_c)

lemma Slice.constant : move P z (variableAt u z)∈Base l :=
  subpower (v.closed h v.mz h (nat_mem l z))
    ((v.lowering v.mz (nat_mem l z) h le_rfl v.zsize.2).up (by norm_num))

#print axioms Slice.ne_z
#print axioms Slice.ne_c
#print axioms Slice.constant
end
end SigmaThird
