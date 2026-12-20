import SigmaBorderIdentity

/-! If the transverse derivative vanishes at the outgoing prime it has at most subpower magnitude. -/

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

lemma Window.slow (v : Window a q r b P Q)
    (s : rel P r (variableAt u r)/variableAt u r∈place u r) :
    Scale u N 0 (rel P r (variableAt u r)) := by
  have o := full_of_pole l v.prime v.big_r (v.obstruction s)
  have h := (v.large v.bq (qb l a q) o).2
  obtain ⟨w,m⟩ := v.critical v.bq (qb l a q) o
  have k : Scale u N 1 (rel P r (variableAt u b)) := by
    rw [v.rel_jac]
    exact o.control (v.signed v.bq (qb l a q) (size_nat v.factors.2) (size_nat w)
      (by norm_num) (by norm_num))
  have p : (0:ℝ)≤2 := by norm_num
  have e := ((size_nat w).phi l).sub l p ((size_nat m).mul k p (by norm_num))
  rw [←v.identity,add_sub_cancel_left,mul_comm] at e
  by_cases z : rel P r (variableAt u r)=0
  · rw [z];exact Scale.zero le_rfl
  have n : (2:U u)*variableAt u b≠0 := mul_ne_zero (by norm_num) (h.nz l (by norm_num))
  have ht : High u N 2 (2*variableAt u b) := by
    have i : (2:U u)∈regular l := by simp
    have t := (high_of_regular i (by norm_num)).times h (by norm_num) (h.nz l (by norm_num))
    rwa [zero_add] at t
  exact (e.cancel ht z n).up (by norm_num)

#print axioms Window.slow
end
end SigmaBorder
