import SigmaFrameFixed

/-! The first scale factor is algebraic over any field defining the initial surface. -/

namespace SigmaFrame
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
open SigmaSharp
open SigmaTables (Broad plain constants axes Partial Surface input atIndex listed allowed ringAt jac)
open SigmaThreeMin (Step)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N a q b r z c m : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y w t : U u} {P Q D : Partial l} {i k n d : ℕ}
open SigmaPlace
open Polynomial
variable {P₁ Q₁ : Partial l} {v g h : U u}
open SigmaBranch (flow flow_a flow_q zeroAt clear_third contains)
open SigmaRecover
variable {α β γ : U u}
variable {B : Type} [Field B] [Algebra B (U u)]
variable {F : Subfield (U u)}
variable {u₁ u₂ : ℕ → ℕ} {P₂ Q₂ : Partial l}

theorem algebraic_factor (f : Window a q r b P Q) (e : Window b r z c P₁ Q₁)
    (v : Window c z u₁ u₂ P₂ Q₂)
    (j : Walk a q r b z c P Q) (k : Walk b r z c u₁ u₂ P₁ Q₁)
    (g : AlgebraicIndependent (constants l) (pair u b r))
    (p : AlgebraicIndependent (constants l) (pair u c z))
    (h : F≤constants l) (s : IsAlgebraic (firstTwo F a q) (variableAt u r)) :
    IsAlgebraic F (factor P Q r b z) := by
  obtain ⟨m,y⟩ := outputs f e h s j
  have a₀ := j.constant_factor
  have b₀ := k.constant_factor
  have t := j.nonzero g
  apply fixed f h s v a₀ t m y
  · rw [scaled a₀]
    change _*area P Q r c z≠0
    rw [chain j e k]
    exact mul_ne_zero (mul_ne_zero t (pow_ne_zero _ (prime_nz e.prime)))
      (mul_ne_zero t (mul_ne_zero (prime_nz v.prime) (k.nonzero p)))
  rw [scaled a₀]
  change zeroAt u u₁ (_*area P Q r c z)
  rw [chain j e k]
  have d := v.constant a₀
  refine ⟨_,mul_mem (mul_mem d (pow_mem (nat_place u u₁ z) 2))
    (mul_mem d (v.constant b₀)),?_⟩
  ring

#print axioms algebraic_factor
end
end SigmaFrame
