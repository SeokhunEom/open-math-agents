import SigmaBothPlacesLeading

/-! Clear the rational function denominators in a putative quadratic equation. -/

namespace SigmaBothPlaces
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
open SigmaLogarithm (tangentAt)
open SigmaJacobianPlane (coord eval_coord)
open SigmaDouble
variable {F : IntermediateField (constants l) (U u)} {h₀ h₁ h₂ : Polynomial F}

lemma represent (s : y∈adjoin F {x}) :
    ∃ a b : Polynomial F,aeval x b ≠ 0 ∧ aeval x a = y*aeval x b := by
  by_cases h : y=0
  · exact ⟨0,1,by simp,by simp [h]⟩
  obtain ⟨a,b,t⟩ := (mem_adjoin_simple_iff _ _).mp s
  have w : aeval x b≠0 := by
    intro p
    rw [p,div_zero] at t
    exact h t
  exact ⟨a,b,w,(eq_div_iff w).mp t |>.symm⟩

theorem exclude (p : ∀ᶠ i in u,(r i).Prime) (k : ∀ᶠ i in u,(b i).Prime)
    (s : ∀ z∈F,z∈place u r) (v : ∀ z∈F,z∈place u b)
    (g : invertible u b (variableAt u r))
    (t : x=variableAt u b * variableAt u r^2)
    (c : w∈adjoin F {x}) (d : y∈adjoin F {x}) :
    w + variableAt u r * y + variableAt u r^2 ≠ 0 := by
  intro e
  obtain ⟨M,D,a,h⟩ := represent c
  obtain ⟨L,E,z,j⟩ := represent d
  apply mul_ne_zero a z
  rw [←map_mul]
  have u₀ : aeval x (M*E) + variableAt u r * aeval x (L*D) +
      variableAt u r^2 * aeval x (D*E)=0 := by
    rw [map_mul,map_mul,map_mul,h,j]
    linear_combination aeval x D * aeval x E * e
  rw [leading p k s v g t u₀,map_zero]

#print axioms represent
#print axioms exclude
end
end SigmaBothPlaces
