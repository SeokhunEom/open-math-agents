import SigmaBothPlacesTangent

/-! The residue of the preceding base is transcendental at the new cofactor. -/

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
variable (f : Window a q r b P Q)

include f

lemma derive (p : Polynomial (constants l))
    (h : aeval (variableAt u q) p/variableAt u b ∈place u b) :
    aeval (variableAt u q) (derivative p)/variableAt u b ∈place u b := by
  have s : variableAt u q ∈ belongs l a q := source_mem l a q false
  have v : aeval (variableAt u q) p∈belongs l a q := by
    clear h
    induction p using Polynomial.induction_on' with
    | add _ _ a b => rw [map_add];exact add_mem a b
    | monomial k c =>
      rw [aeval_monomial]
      exact mul_mem ((belongs l _ _).algebraMap_mem c) (pow_mem s _)
  have t := stable f v (table_eval l q p) h
  rw [Derivation.map_aeval,smul_eq_mul,mul_comm,mul_div_assoc] at t
  have y := unit f
  simpa only [inv_mul_cancel_left₀ y.1] using mul_mem y.2.2 t

theorem avoid (p : Polynomial (constants l)) (n : p≠0) :
    aeval (variableAt u q) p/variableAt u b ∉ place u b := by
  intro s
  by_cases h : p.natDegree=0
  · rw [eq_C_of_natDegree_eq_zero h] at n s
    rw [aeval_C] at s
    have j : p.coeff 0≠0 := fun z => n (by rw [z,map_zero])
    have g : (p.coeff 0 : U u)≠0 := Subtype.coe_ne_coe.mpr j
    apply no_inverse (prime f)
    change (p.coeff 0 : U u)/variableAt u b∈place u b at s
    simpa only [div_eq_mul_inv,inv_mul_cancel_left₀ g] using
      mul_mem (constant_inv f (p.coeff 0).property) s
  exact avoid (derivative p) (derivative_ne_zero.mpr h) (derive f p s)
termination_by p.natDegree
decreasing_by exact natDegree_derivative_lt h

lemma inverse_eval (p : Polynomial (constants l)) :
    (aeval (variableAt u q) p)⁻¹∈place u b := by
  by_cases n : p=0
  · rw [n,map_zero,inv_zero];exact zero_mem _
  by_contra t
  exact avoid f p n (fall_mem (prime f) t (table_mem (l:=l) (prime f) (fresh f) (table_eval l q p)))

lemma line (h : x∈adjoin (constants l) {variableAt u q}) : x∈place u b := by
  obtain ⟨p,w,rfl⟩ := (mem_adjoin_simple_iff _ _).mp h
  rw [div_eq_mul_inv]
  exact mul_mem (table_mem (l:=l) (prime f) (fresh f) (table_eval l q p)) (inverse_eval f w)

#print axioms derive
#print axioms avoid
#print axioms inverse_eval
#print axioms line
end
end SigmaBothPlaces
