import SigmaBothPlacesStrip

/-! A nonzero leading coefficient cannot be divisible by every power of the state variable. -/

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

theorem leading {h₀ h₁ h₂ : Polynomial F} (p : ∀ᶠ i in u,(r i).Prime) (k : ∀ᶠ i in u,(b i).Prime)
    (s : ∀ z∈F,z∈place u r) (v : ∀ z∈F,z∈place u b)
    (g : invertible u b (variableAt u r))
    (t : x=variableAt u b * variableAt u r^2)
    (e : aeval x h₀ + variableAt u r * aeval x h₁ + variableAt u r^2 * aeval x h₂=0) : h₂=0 := by
  by_contra m
  obtain ⟨a,c,d⟩ := strip p k s v g t e
  rw [stripped _ a,stripped _ c,stripped _ d] at e
  have n : x≠0 := t ▸ mul_ne_zero (prime_nz k) (pow_ne_zero 2 (prime_nz p))
  have w : aeval x h₀.divX + variableAt u r * aeval x h₁.divX +
      variableAt u r^2 * aeval x h₂.divX=0 := by
    apply mul_left_cancel₀ n
    linear_combination e
  have z := leading p k s v g t w
  apply m
  conv_lhs => rw [←X_mul_divX_add h₂,z,d]
  simp
termination_by h₂.natDegree
decreasing_by
  rw [natDegree_divX_eq_natDegree_tsub_one]
  have v : h₂.natDegree ≠ 0 := fun v => m (by rw [eq_C_of_natDegree_eq_zero v,d,map_zero])
  omega

#print axioms leading
end
end SigmaBothPlaces
