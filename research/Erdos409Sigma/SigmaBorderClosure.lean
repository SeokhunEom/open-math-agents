import SigmaBorderPaid

/-! Multiplying the Jacobian by the alternate base makes the two height cutoffs stable. -/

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

lemma Extension.qa : Scale u N 1 (variableAt u q) :=
  size_nat (v.critical j.second (qb l a q) (v.full j)).1

lemma Extension.ra : Scale u N 1 (variableAt u r) :=
  size_nat (v.critical j.second (qb l a q) (v.full j)).2

lemma Extension.ab :
    High u N 2 (variableAt u a) ∧ High u N 2 (variableAt u b) :=
  v.large j.second (qb l a q) (v.full j)

lemma Extension.keeps (s : ok l a q f) (i : ok l a q g)
    (p : Scale u N 1 f) (k : Scale u N α g) (w : 1≤α) :
    boundedHeight l (level N α) (jac P Q (-(y*variableAt u r)) f g) := by
  have e : jac P Q (-(y*variableAt u r)) f g= -(y*jac P Q (variableAt u r) f g) := by
    rw [jac,jac];ring
  rw [e]
  have n := zero_le_one.trans w
  apply budget_height l n (neg_mem (v.paid j s i))
  have e := v.size zero_le_one n (sub_nonneg.mpr w) (by linarith only [w])
    s i j.second (qb l a q) p k (v.size_y j) ((v.qa j).up w) (v.full j)
  exact ((v.size_y j).mul e n (by linarith only [w])).neg

#print axioms Extension.qa
#print axioms Extension.ra
#print axioms Extension.ab
#print axioms Extension.keeps
end
end SigmaBorder
