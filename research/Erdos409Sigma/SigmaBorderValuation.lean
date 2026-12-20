import SigmaBorderOriginal

/-! A prime times a unit satisfies the single-factor hypothesis in the differential-field obstruction. -/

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

lemma prime_single (p : ∀ᶠ i in u,(q i).Prime) (k : invertible u q f) :
    SigmaForkFlow.Single (place u q) (variableAt u q*f) := by
  have n := prime_nz p
  refine ⟨mul_ne_zero n k.1,?_⟩
  intro x y i j e
  have v : y⁻¹∈place u q := by
    by_contra o
    apply k.residue p
    convert mul_mem i (pow_mem (fall_mem p o j) 2) using 1
    rw [div_pow,←mul_div_assoc,div_eq_div_iff n (pow_ne_zero _ n)]
    linear_combination -(variableAt u q)*e
  refine ⟨v,fun d => no_inverse p ?_⟩
  apply factor_unit e.symm (by rw [e];exact mul_ne_zero n k.1) k.2.1
  rw [mul_inv_rev,←inv_pow]
  exact mul_mem (pow_mem v _) d

lemma prime_linear (p : ∀ᶠ i in u,(q i).Prime) (g : t∈place u q) :
    invertible u q (phi (t*variableAt u q)) := by
  have i : invertible u q (1:U u) := ⟨one_ne_zero,one_mem _,by simp⟩
  convert i.perturb p (add_mem (mul_mem (pow_mem g 2) (nat_place u q q)) g) using 1
  unfold SigmaCorrespondence.phi
  ring

lemma prime_plain (p : ∀ᶠ i in u,(q i).Prime) :
    invertible u q (phi (variableAt u q)) := by
  simpa using prime_linear p (show (1:U u)∈place u q by simp)

#print axioms prime_single
#print axioms prime_linear
#print axioms prime_plain
end
end SigmaBorder
