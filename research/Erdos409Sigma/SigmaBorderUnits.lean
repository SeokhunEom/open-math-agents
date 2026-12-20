import SigmaBorderValuation

/-! At the initial prime all normalized constant factors and the residual cubic are units. -/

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

lemma inv_flip (g : invertible u q x) : invertible u q x⁻¹ :=
  ⟨inv_ne_zero g.1,g.2.2,by rw [inv_inv];exact g.2.1⟩

lemma inv_divide (g : invertible u q x) (h : invertible u q y) : invertible u q (x/y) := by
  rw [div_eq_mul_inv]
  exact g.mul (inv_flip h)

lemma twist_unit (l : Tendsto N u atTop) (p : ∀ᶠ i in u,(q i).Prime)
    (h : ∀ᶠ i in u,N i≤q i) (i : t∈Base l) : invertible u q (twist t (variableAt u q)) := by
  have k : phi t∈Base l := add_mem (add_mem (pow_mem i _) i) (one_mem _)
  have w := enter l p h (base_reg i)
  have g := add_mem w (one_mem _)
  have z := nat_place u q q
  have b := invert l p h k (no_phi t)
  have d := b.perturb p (add_mem (add_mem (mul_mem (mul_mem (pow_mem w 2) g) (pow_mem z 2))
    (mul_mem (mul_mem w (pow_mem g 2)) z)) (mul_mem g b.2.1))
  convert d using 1
  unfold twist cubic
  ring

lemma prime_factors (l : Tendsto N u atTop) (p : ∀ᶠ i in u,(q i).Prime)
    (h : ∀ᶠ i in u,N i≤q i) (i : t∈Base l) (n : t≠0) :
    invertible u q (phi (t*variableAt u q)/t^2) := by
  exact inv_divide (prime_linear p (enter l p h (base_reg i)))
    (invert l p h (pow_mem i _) (pow_ne_zero _ n))

#print axioms inv_flip
#print axioms inv_divide
#print axioms twist_unit
#print axioms prime_factors
end
end SigmaBorder
