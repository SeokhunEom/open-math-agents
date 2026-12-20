import SigmaBorderCubic

/-! If a cubic and its derivative vanish in the residue field then so does the discriminant. -/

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

lemma divide_disc {R : Subring (U u)} (i : A₃∈R) (j : A₂∈R) (h : A₁∈R)
    (g : A₀∈R) (k : A₁/w∈R) (m : A₀/w∈R) : disc A₃ A₂ A₁ A₀/w∈R := by
  have e : disc A₃ A₂ A₁ A₀/w=
      (A₂^2*A₁-4*A₃*A₁^2)*(A₁/w)+
        (-4*A₂^3-27*A₃^2*A₀+18*A₃*A₂*A₁)*(A₀/w) := by
    unfold disc
    simp only [div_eq_mul_inv]
    ring
  rw [e]
  repeat' first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply neg_mem |
    apply pow_mem | solve | simp

lemma multiple {R : Subring (U u)} (i : A₃∈R) (j : A₂∈R) (h : A₁∈R)
    (g : A₀∈R) (b : x∈R) (k : slope A₃ A₂ A₁ x/w∈R)
    (m : cubic A₃ A₂ A₁ A₀ x/w∈R) : disc A₃ A₂ A₁ A₀/w∈R := by
  rw [translated _ _ _ _ x]
  refine divide_disc i ?_ ?_ ?_ k m
  all_goals
    try unfold slope
    try unfold cubic
    repeat' first | assumption | apply add_mem | apply mul_mem | apply pow_mem | solve | simp

#print axioms divide_disc
#print axioms multiple
end
end SigmaBorder
