import SigmaThirdSlice

/-! A regular invariant velocity at the scale of a square base is a constant. -/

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

lemma Slice.lowering (i : x∈G) (g : x∈regular l) (w : Q x=0) (a : 1≤α)
    (k : Scale u N α x) : Scale u N (α-1) (move P z x) := by
  by_cases n : move P z x=0
  · rw [n];exact Scale.zero (sub_nonneg.mpr a)
  have s := v.size _ i g _ (zero_le_one.trans a) k
  rw [depart w,v.dq,mul_one] at s
  exact (s.cancel (v.qsize.phi l).1 n (no_phi _)).up (by linarith)

lemma Slice.derivative :
    variableAt u z * move P z (variableAt u c) +
      2*move P z (variableAt u z)*variableAt u c=phi (variableAt u r) := by
  have e := congrArg P (SigmaBracketBound.step v.step)
  simp only [sq,map_add,Derivation.map_one_eq_zero,Derivation.leibniz,v.db,v.dr,smul_eq_mul] at e
  rw [move_apply,move_apply]
  unfold SigmaCorrespondence.phi
  linear_combination e

lemma Slice.at_z :
    (phi (variableAt u r))⁻¹∈place u z := by
  have i : variableAt u (SigmaThreeMin.phi ∘ r)=phi (variableAt u r) :=
    SigmaTwoPartials.phi_lift ..
  rw [←i]
  exact SigmaPlace.nat_inverse (v.step.mono fun _ t => t.unit_b.2.symm)
    (.of_forall fun _ => by simp [SigmaThreeMin.phi])

lemma Slice.at_c :
    (phi (variableAt u r))⁻¹∈place u c := by
  have i : variableAt u (SigmaThreeMin.phi ∘ r)=phi (variableAt u r) :=
    SigmaTwoPartials.phi_lift ..
  rw [←i]
  exact SigmaPlace.nat_inverse (v.step.mono fun _ t => t.unit_b.1.symm)
    (.of_forall fun _ => by simp [SigmaThreeMin.phi])

#print axioms Slice.lowering
#print axioms Slice.derivative
#print axioms Slice.at_z
#print axioms Slice.at_c
end
end SigmaThird
