import SigmaAlternateDivide
import SigmaAlternateRemove
import SigmaAlternateNormalize

/-! Every nontrivially rescaled continuation has a small integral base up to table constants. -/

namespace SigmaAlternate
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

theorem exception (f : Window a q r b P Q) (e : margin u N η a q r)
    (g : x ∈ belongs l a q) (h : y ∈ belongs l a q)
    (k : x ∈ ringAt l) (j : y ∈ ringAt l) (a₀ : 0 ≤ η) (b₀ : η < δ)
    (m : t∈constants l) (n : t≠0) (s : t≠1) (p : y ∉ constants l)
    (v : SigmaCorrespondence.Step (variableAt u a/t^2) (t*variableAt u q) x y) :
    ∃ c ∈ constants l,∃ v : U u,SmallInt u N δ v ∧ y=c*v := by
  obtain ⟨D,l₀,i₁,i₂⟩ := SigmaJoint.common f e g h k j a₀ b₀
  have w : variableAt u D ∈ ringAt l := SigmaTables.includes (nat_mem l _)
  have r : y≠0 := fun z => p (z.symm ▸ zero_mem _)
  have b := divide f m n r v k j w i₁ i₂
  exact normalize j r (remove f w b (avoid f m n s v k j)) l₀

#print axioms exception
end
end SigmaAlternate
