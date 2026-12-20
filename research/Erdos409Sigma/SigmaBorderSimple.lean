import SigmaBorderDifferentiate
import SigmaBorderConstants

/-! No separable cubic over small constants can have a double outgoing-prime factor. -/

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

lemma Extension.simple (v : Extension a q r b z c P Q)
    (i : A₃∈Base l) (j : A₂∈Base l) (h : A₁∈Base l) (g : A₀∈Base l)
    (n : disc A₃ A₂ A₁ A₀≠0) :
    cubic A₃ A₂ A₁ A₀ (variableAt u q)/variableAt u r^2∉regular l := by
  intro e
  have w : ∀ t∈Base l,t∈place u r := fun _ x => enter l v.prime v.big_r (base_reg x)
  have p := nat_place u r q
  have f : cubic A₃ A₂ A₁ A₀ (variableAt u q)∈belongs l a q := by
    have a₁ := (qb l a q).1
    unfold cubic
    exact add_mem (add_mem (add_mem (mul_mem (in_chart a q i) (pow_mem a₁ _))
      (mul_mem (in_chart a q j) (pow_mem a₁ _))) (mul_mem (in_chart a q h) a₁)) (in_chart a q g)
  have t : slope A₃ A₂ A₁ (variableAt u q)∈place u r :=
    add_mem (add_mem (mul_mem (mul_mem (by simp) (w _ i)) (pow_mem p _))
      (mul_mem (mul_mem (by simp) (w _ j)) p)) (w _ h)
  have s := v.derivative f e t (diff_cubic _ i j h g _)
  apply (invert l v.prime v.big_r (disc_base i j h g) n).residue v.prime
  refine multiple (w _ i) (w _ j) (w _ h) (w _ g) p s ?_
  convert mul_mem (enter l v.prime v.big_r e) (nat_place u r r) using 1
  field_simp [prime_nz v.prime]

#print axioms Extension.simple
end
end SigmaBorder
