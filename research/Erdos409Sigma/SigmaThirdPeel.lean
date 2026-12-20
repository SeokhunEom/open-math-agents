import SigmaThirdPropagate
import SigmaThirdSplit

/-! Two powers of the outgoing prime divide the first variation. -/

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

lemma Slice.split :
    cut P Q q z (variableAt u b) (variableAt u z)/variableAt u z^2 *
      phi (variableAt u r)=cut P Q q z (variableAt u c) (variableAt u z) := by
  have k : traceAlong P Q q z (variableAt u z) (variableAt u r)=0 := by
    rw [along,cut,v.dr,v.qr,zero_mul,zero_mul,sub_self,mul_zero]
  have e := chain_rule _ v.step k
  rw [diag,mul_zero,add_zero,along,along] at e
  rw [div_mul_eq_mul_div,div_eq_iff (pow_ne_zero _ v.nz),e]
  ring

lemma Slice.first (mb : variableAt u b∈G) :
    cut P Q q z (variableAt u b) (variableAt u z)/variableAt u z^2∈regular l := by
  apply SigmaBorder.peel_twice l (v.step.mono fun _ i => i.dst.qp)
    (v.step.mono fun _ i => i.dst.lq.le) (v.reg _ mb _ v.mz (nat_mem l b) (nat_mem l z))
    _ v.at_z (no_phi _)
  rw [←div_mul_eq_mul_div,v.split]
  exact v.reg _ v.mc _ v.mz (nat_mem l c) (nat_mem l z)

#print axioms Slice.split
#print axioms Slice.first
end
end SigmaThird
