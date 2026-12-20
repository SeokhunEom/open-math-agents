import SigmaThirdPeel
import SigmaThirdFollowing

/-! Normalize the outgoing derivative by the two following prime bases. -/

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

variable (nxt : ∀ᶠ i in u,Step (N i) (z i) (c i) (M i) (T i))
    (mm : variableAt u M∈G) (mt : variableAt u T∈G)
include nxt mm mt

lemma Slice.three (mb : variableAt u b∈G) (m : ∀ᶠ i in u,M i%3=2) :
    cut P Q q z (variableAt u b) (variableAt u z) /
      (variableAt u z^2*variableAt u M)∈regular l := by
  have p := nxt.mono fun _ i => i.dst.qp
  rw [←div_div]
  refine SigmaBorder.peel l p (nxt.mono fun _ i => i.dst.lq.le)
    (v.first mb) ?_ (SigmaBorder.phi_coprime p m r) (no_phi _)
  rw [v.split]
  exact v.second nxt mm mt

lemma Slice.ratio (mb : variableAt u b∈G) (m : ∀ᶠ i in u,M i%3=2)
    (hc : Scale u N 2 (variableAt u c))
    (hs : Scale u N 3 (cut P Q q z (variableAt u b) (variableAt u z))) :
    ∃ x∈Base l,x≠0 ∧
      phi (variableAt u q)*Q (variableAt u z)=x*variableAt u z*variableAt u M := by
  have t := v.three nxt mm mt mb m
  have j := v.zsize.1.times v.zsize.1 v.nz v.nz
  rw [←sq] at j
  have n := prime_nz (nxt.mono fun _ i => i.dst.qp)
  have k := j.times (high_nat (nxt.mono fun _ i => i.dst.lq.le) (l.eventually (eventually_gt_atTop 0)))
    (pow_ne_zero 2 v.nz) n
  have a : cut P Q q z (variableAt u b) (variableAt u z) =
      phi (variableAt u q)*Q (variableAt u z)*variableAt u z := by
    rw [cut,v.db,v.qb];ring
  have f := mul_ne_zero (pow_ne_zero 2 v.nz) n
  have d := div_ne_zero (show cut P Q q z (variableAt u b) (variableAt u z)≠0 by
    rw [a];exact mul_ne_zero (mul_ne_zero (no_phi _) (v.propagate hc)) v.nz) f
  refine ⟨_, subpower t ?_,d,?_⟩
  · have h : Scale u N 3 ((cut P Q q z (variableAt u b) (variableAt u z) /
        (variableAt u z^2*variableAt u M))*(variableAt u z^2*variableAt u M)) := by
      rwa [div_mul_cancel₀ _ f]
    exact (h.cancel k d f).up (by norm_num)
  rw [a]
  field_simp [v.nz,n]

#print axioms Slice.three
#print axioms Slice.ratio
end
end SigmaThird
