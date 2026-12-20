import SigmaRelativeAreaPatch

/-! Undo the constant multipliers in the two test rows. -/

namespace SigmaRelativeArea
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
open SigmaPlace (Window place mem_place prime_nz clear_mk)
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
open SigmaJoint (rel scalar)
open SigmaCorrespondence (phi)
open SigmaTableFactor (signed constant)
variable {Y₀ : ℕ → ℕ}
open SigmaCombine (ok)
open SigmaBand (den_small)
variable {L : IntermediateField (constants l) (U u)}
variable (f g h : Patch L η)

lemma Patch.unscale {c : U u} (h : c ∈ constants l) (n : c≠0)
    (k : D*f.J (c*x) y∈regular l) : D*f.J x y∈ringAt l := by
  have a : f.P c=0 := f.P.map_algebraMap ⟨_,h⟩
  have b : f.Q c=0 := f.Q.map_algebraMap ⟨_,h⟩
  have v : c⁻¹*(D*f.J (c*x) y) = D*f.J x y := by
    simp only [J,jac,Derivation.leibniz,smul_eq_mul,a,b,mul_zero,add_zero]
    field_simp
  rw [←v]
  exact mul_mem (scalar (inv_mem h)) (SigmaTables.includes k)

lemma Patch.rel_eq (x : U u) : f.J x (variableAt u f.q)=rel f.P f.r x := by
  rw [J,jac,show f.Q (variableAt u f.q)=1 from f.window.basis.2.2.2,
    show f.P (variableAt u f.q)=0 from f.window.basis.2.1,mul_one,mul_zero,sub_zero,rel]

#print axioms Patch.unscale
#print axioms Patch.rel_eq
end
end SigmaRelativeArea
