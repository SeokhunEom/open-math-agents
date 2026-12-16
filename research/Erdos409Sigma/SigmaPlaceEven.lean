import SigmaPlaceOrders

/-! Substituting a unit times the square of the prime gives even order for every nonzero polynomial. -/

namespace SigmaPlace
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
open Polynomial
variable {F : IntermediateField (constants l) (U u)}

lemma evaluate (s : ∀ x∈F,x∈place u r) (h : w∈place u r) (p : Polynomial F) :
    aeval w p ∈ place u r := by
  induction p using Polynomial.induction_on' with
  | add _ _ a b => rw [map_add];exact add_mem a b
  | monomial n a =>
    rw [aeval_monomial]
    exact mul_mem (s _ a.property) (pow_mem h _)

lemma even_order (p : ∀ᶠ i in u,(r i).Prime) (s : ∀ x∈F,x∈place u r)
    (h : invertible u r w) (g : Polynomial F) (n : g≠0) :
    ∃ (m : ℕ) (z : U u),invertible u r z ∧
      aeval (w*variableAt u r^2) g = variableAt u r^(2*m)*z := by
  let y := w*variableAt u r^2
  have e : aeval y g = y * aeval y g.divX + g.coeff 0 := by
    conv_lhs => rw [←X_mul_divX_add g]
    rw [map_add,map_mul,aeval_X,aeval_C]
    rfl
  by_cases a : g.coeff 0=0
  · have k : g.divX ≠ 0 := by
      intro t
      apply n
      conv_lhs => rw [←X_mul_divX_add g,t,a]
      simp
    obtain ⟨m,z,v,t⟩ := even_order p s h _ k
    refine ⟨m+1,w*z,h.mul v,?_⟩
    change aeval y g=_
    rw [e,a,IntermediateField.coe_zero,add_zero]
    dsimp only [y]
    rw [t,pow_mul,pow_succ,pow_mul]
    ring
  have k : invertible u r (g.coeff 0 : U u) :=
    ⟨Subtype.coe_ne_coe.mpr a,s _ (g.coeff 0).property,s _ (inv_mem (g.coeff 0).property)⟩
  refine ⟨0,aeval y g,?_,by simp [y]⟩
  have m := nat_place u r r
  have c : y ∈ place u r := mul_mem h.2.1 (pow_mem m _)
  rw [e]
  convert k.perturb p (mul_mem (mul_mem h.2.1 m) (evaluate s c g.divX)) using 1
  dsimp only [y]
  ring
termination_by g.natDegree
decreasing_by
  rw [natDegree_divX_eq_natDegree_tsub_one]
  have v : g.natDegree ≠ 0 := fun v => n (by rw [eq_C_of_natDegree_eq_zero v,a,map_zero])
  omega

#print axioms evaluate
#print axioms even_order
end
end SigmaPlace
