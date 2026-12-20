import SigmaCleanBudget
import SigmaCleanReserve
import SigmaCleanObstruction
import SigmaCleanPower

/-! No alternative scale survives a small denominator and size test below the unit margin. -/

namespace SigmaClean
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
open SigmaPackBox (Low Fit width controlled)
open SigmaJoint (rel scalar)
open SigmaCombine (Budget both debt)
open SigmaCorrespondence (phi)
variable {B K : ℕ → ℕ} {k : ℕ} {ε : ℝ}

theorem unique (f : Window a q r b P Q) (e : margin u N η a q r)
    (p₁ : 0 ≤ η) (p₂ : η+11*ε < 1) (p₃ : 0 ≤ ε)
    (h₁ : ∀ᶠ i in u,log (K i) ≤ ε*rate N i) (h₂ : ∀ᶠ i in u,0 < K i)
    (w : ∀ᶠ i in u,0 < B i ∧ B i*(N i)^2 ≤ 4*(a i*(q i)^2))
    (t₀ : t∈constants l) (n : t≠0) (p : y≠0)
    (s : SigmaCorrespondence.Step (variableAt u a/t^2) (t*variableAt u q) x y)
    (k : x∈ringAt l) (j : y∈ringAt l) (i : t∈place u q)
    (g : x ∈ belongs l a q) (d : y ∈ belongs l a q)
    (m : Fit u B K (t*variableAt u q)) (v : Fit u B K x) (z : Fit u B K y) : t=1 := by
  by_contra h
  have o := budget f e g d v z h₁ (by linarith only [p₁,p₂]) (by linarith only [p₁,p₃])
  apply obstruction f w t₀ n h p s k j i m v z
  exact reserve l p₂ h₁ o (SigmaCombine.both_pos _ _) h₂

#print axioms unique
end
end SigmaClean
