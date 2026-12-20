import SigmaBorderAvoid
import SigmaBorderRemove

/-! Each normalized Jacobian is regular. The alternate derivative alone pays for the square base. -/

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

variable (v : Extension a q r b z c P Q) (j : Fork l a q x y t)
include v j

lemma Extension.paid (s : ok l a q f) (i : ok l a q g) :
    y*jac P Q (variableAt u r) f g∈regular l := by
  have h := v.joint j.first j.second s (qb l a q) i
  rw [←v.rel_jac,←v.rel_jac] at h
  refine absorb_clear h (.of_forall (SigmaCombine.triple_pos _ _ _)) j.high ?_
    (.of_forall fun _ => Nat.dvd_lcm_right _ _)
  refine payoff v.toWindow j (v.avoid j) (nat_mem l _) (mul_mem j.second.2 ?_) ?_
  · exact SigmaJoint.clear l (.of_forall fun _ =>
      (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _))
  exact SigmaJoint.clear l (.of_forall fun _ =>
    (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _))

lemma Extension.cover :
    variableAt u (debt (jac P Q (variableAt u r) y (variableAt u q)))/y∈regular l := by
  have m := v.paid j j.first (qb l a q)
  rw [←v.rel_jac] at m ⊢
  apply payoff v.toWindow j (v.avoid j) (nat_mem l _)
  · rw [mul_left_comm]
    exact mul_mem (nat_mem l _) m
  exact SigmaJoint.clear l (.of_forall fun _ => dvd_refl _)

lemma Extension.full : Full u N (jac P Q (variableAt u r) y (variableAt u q)) :=
  j.high.full (v.cover j)

lemma Extension.size_y : Scale u N 1 y :=
  High.divides (v.budget j.second (qb l a q)) (.of_forall (SigmaCombine.pos _))
    j.high (v.cover j)

#print axioms Extension.paid
#print axioms Extension.cover
#print axioms Extension.full
#print axioms Extension.size_y
end
end SigmaBorder
