import SigmaFrameDominance

/-! Polynomial substitution and congruence over an arbitrary integral coefficient field. -/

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

lemma poly_mem (s : ∀ t : B,algebraMap B (U u) t∈place u z)
    (p : Polynomial B) (h : x∈place u z) : aeval x p∈place u z := by
  induction p using Polynomial.induction_on' with
  | add _ _ a b => rw [map_add];exact add_mem a b
  | monomial n a => rw [aeval_monomial];exact mul_mem (s _) (pow_mem h _)

lemma poly_close (s : ∀ t : B,algebraMap B (U u) t∈place u z)
    (m : x∈place u z) (j : y∈place u z) (h : zeroAt u z (x-y)) (p : Polynomial B) :
    zeroAt u z (aeval x p-aeval y p) := by
  induction p using Polynomial.induction_on' with
  | add _ _ a b =>
    rw [map_add,map_add]
    convert a.add b using 1
    ring
  | monomial n a =>
    rw [aeval_monomial,aeval_monomial,←mul_sub]
    apply SigmaBranch.zeroAt.mul _ (s _)
    induction n with
    | zero => rw [pow_zero,pow_zero,sub_self];exact ⟨0,zero_mem _,(mul_zero _).symm⟩
    | succ n ih =>
      rw [pow_succ,pow_succ]
      convert (ih.mul m).add (h.mul (pow_mem j n)) using 1
      ring

#print axioms poly_mem
#print axioms poly_close
end
end SigmaFrame
