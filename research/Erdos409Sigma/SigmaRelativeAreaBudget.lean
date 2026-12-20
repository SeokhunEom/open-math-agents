import SigmaRelativeAreaTransition
import SigmaRelativeAreaReduction
import SigmaRelativeAreaUnscale

/-! A single budget clears two tests at one position as well as a volume ratio for another. -/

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

lemma Patch.budget (m : 0 ≤ η) (s : η < δ) (g₁ : x∈L) (g₂ : y∈L)
    (r₁ : x∈ringAt l) (r₂ : y∈ringAt l) :
    ∃ D : ℕ → ℕ,(∀ᶠ i in u,0 < D i ∧ log (D i) ≤ δ*rate N i) ∧
      variableAt u D*f.J x (variableAt u g.q)∈ringAt l ∧
      variableAt u D*f.J y (variableAt u g.q)∈ringAt l ∧
      ∀ᶠ i in u,((f.ratio h).rep i).den ∣ D i := by
  obtain ⟨c,p,n,d,z⟩ := SigmaJoint.scale r₁ (f.mem.mpr g₁)
  obtain ⟨e,w,k,a,b⟩ := SigmaJoint.scale r₂ (f.mem.mpr g₂)
  obtain ⟨D,t,u₁,u₂,u₃⟩ := SigmaCombine.common f.window f.cost m s ⟨z,d⟩ ⟨b,a⟩
    ⟨f.mem.mpr h.source,nat_mem l _⟩ ⟨f.mem.mpr g.base,nat_mem l _⟩ ⟨f.mem.mpr h.base,nat_mem l _⟩
  refine ⟨D,t,f.unscale p n u₁,f.unscale w k u₂,?_⟩
  filter_upwards [u₃,f.no_loss h] with i u₀ v
  rwa [v]

#print axioms Patch.budget
end
end SigmaRelativeArea
