import SigmaSurfaceRankLogarithmic

/-! A vanishing specialization at a prime detects divisibility by the indeterminate. -/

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

lemma split (h : Polynomial F) (x : U u) :
    aeval x h = x * aeval x h.divX + h.coeff 0 := by
  conv_lhs => rw [←X_mul_divX_add h]
  rw [map_add,map_mul,aeval_X,aeval_C]
  rfl

lemma residue (p : ∀ᶠ i in u,(r i).Prime) (s : ∀ z∈F,z∈place u r)
    (hx : x ∈ place u r) (hd : x/variableAt u r ∈ place u r)
    (h : Polynomial F) (e : aeval x h / variableAt u r ∈ place u r) : h.coeff 0=0 := by
  by_contra m
  have v : invertible u r (h.coeff 0 : U u) :=
    ⟨Subtype.coe_ne_coe.mpr m,s _ (h.coeff 0).property,s _ (inv_mem (h.coeff 0).property)⟩
  apply v.residue p
  rw [split h x,add_div,mul_div_right_comm] at e
  simpa only [add_sub_cancel_left] using sub_mem e (mul_mem hd (evaluate s hx h.divX))

lemma stripped (h : Polynomial F) (n : h.coeff 0=0) (x : U u) :
    aeval x h = x * aeval x h.divX := by
  rw [split h x,n,IntermediateField.coe_zero,add_zero]

#print axioms split
#print axioms residue
#print axioms stripped
end
end SigmaBothPlaces
