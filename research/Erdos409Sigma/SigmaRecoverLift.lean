import SigmaRecoverAlgebraic

/-! Nearby parameters give the same polynomial evaluations after reduction to the residue field. -/

namespace SigmaRecover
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

lemma scalar_eval (f : Window b r z c P₁ Q₁) (m : x∈place u z)
    (p : Polynomial (constants l)) : aeval x p∈place u z := by
  induction p using Polynomial.induction_on' with
  | add _ _ h k => rw [map_add]; exact add_mem h k
  | monomial n a =>
    rw [aeval_monomial]
    exact mul_mem (f.constant a.property) (pow_mem m _)

lemma close_eval (f : Window b r z c P₁ Q₁) (a : x∈place u z) (d : y∈place u z)
    (m : zeroAt u z (x-y)) (p : Polynomial (constants l)) :
    zeroAt u z (aeval x p-aeval y p) := by
  by_cases k : p.natDegree=0
  · rw [eq_C_of_natDegree_eq_zero k,aeval_C,aeval_C,sub_self]
    exact ⟨0,zero_mem _,(mul_zero _).symm⟩
  have g := close_eval f a d m p.divX
  rw [term x p,term y p]
  convert (g.mul a).add (m.mul (scalar_eval f d p.divX)) using 1
  ring
termination_by p.natDegree
decreasing_by
  rw [natDegree_divX_eq_natDegree_tsub_one]
  omega

lemma lift_units (f : Window b r z c P₁ Q₁) (a : x∈place u z)
    (d : y∈axis l r) (m : zeroAt u z (x-y))
    (n : Transcendental (constants l) y) :
    ∀ w∈adjoin (constants l) ({x} : Set (U u)),w∈place u z := by
  intro w h
  obtain ⟨p,q,rfl⟩ := (mem_adjoin_simple_iff _ _).mp h
  by_cases v : q=0
  · rw [v,map_zero,div_zero];exact zero_mem _
  have e : aeval y q ∈axis l r := by
    clear v h
    induction q using Polynomial.induction_on' with
    | add _ _ a b => rw [map_add];exact add_mem a b
    | monomial i s =>
      rw [aeval_monomial];exact mul_mem ((axis l r).algebraMap_mem s) (pow_mem d _)
  have b : invertible u z (aeval y q) :=
    ⟨fun k => n ⟨q,v,k⟩,f.line e,f.line (inv_mem e)⟩
  obtain ⟨t,i,j⟩ := close_eval f a (f.line d) m q
  rw [div_eq_mul_inv,sub_eq_iff_eq_add.mp j]
  exact mul_mem (scalar_eval f a p) (b.perturb f.prime i).2.2

#print axioms scalar_eval
#print axioms close_eval
#print axioms lift_units
end
end SigmaRecover
