import SigmaBothPlacesResidue

/-! Two reductions at the double prime followed by one at the simple prime. -/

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

lemma strip (p : ∀ᶠ i in u,(r i).Prime) (k : ∀ᶠ i in u,(b i).Prime)
    (s : ∀ z∈F,z∈place u r) (v : ∀ z∈F,z∈place u b)
    (g : invertible u b (variableAt u r))
    (t : x=variableAt u b * variableAt u r^2)
    (e : aeval x h₀ + variableAt u r * aeval x h₁ + variableAt u r^2 * aeval x h₂=0) :
    h₀.coeff 0=0 ∧ h₁.coeff 0=0 ∧ h₂.coeff 0=0 := by
  have n := prime_nz p
  have l₀ := prime_nz k
  have a := nat_place u r b
  have y := nat_place u r r
  have c : x∈place u r := t.symm ▸ mul_mem a (pow_mem y 2)
  have j : x/variableAt u r∈place u r := by
    rw [t,pow_two,←mul_assoc,mul_div_cancel_right₀ _ n]
    exact mul_mem a y
  have e₀ : h₀.coeff 0=0 := by
    apply residue p s c j
    convert neg_mem (add_mem (evaluate s c h₁) (mul_mem y (evaluate s c h₂))) using 1
    rw [div_eq_iff n]
    linear_combination e
  rw [stripped _ e₀] at e
  have e₁ : h₁.coeff 0=0 := by
    apply residue p s c j
    convert neg_mem (add_mem (mul_mem a (evaluate s c h₀.divX)) (evaluate s c h₂)) using 1
    rw [div_eq_iff n,←mul_left_inj' n]
    conv_lhs => rw [mul_comm]
    rw [t] at e ⊢
    linear_combination e
  rw [stripped _ e₁] at e
  refine ⟨e₀,e₁,?_⟩
  have d : x∈place u b := t.symm ▸ mul_mem (nat_place u b b) (pow_mem g.2.1 2)
  apply residue k v d (by rw [t,mul_div_cancel_left₀ _ l₀];exact pow_mem g.2.1 _)
  convert neg_mem (add_mem (evaluate v d h₀.divX)
    (mul_mem g.2.1 (evaluate v d h₁.divX))) using 1
  rw [div_eq_iff l₀,←mul_right_inj' (pow_ne_zero 2 n)]
  rw [t] at e ⊢
  linear_combination e

#print axioms strip
end
end SigmaBothPlaces
