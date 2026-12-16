import SigmaLogarithmStable
import SigmaLogarithmScaling

/-! The derivative of the first base in the direction preserving the third is a unit at the third. -/

namespace SigmaLogarithm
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
open SigmaRecover (motion weight)
open SigmaJacobianPlane (coord eval_coord)
open SigmaDouble

lemma unit (f : Window a q r b P Q) (e : Window b r z c P₁ Q₁)
    (j : Walk a q r b z c P Q) (m : Function.Commute P Q) (n : near u N q) :
    invertible u z (tangentAt r z P Q (variableAt u q)) := by
  have s : variableAt u q∈belongs l a q := source_mem l a q false
  have t := clear_third f e j.next' s (nat_mem l z) (nat_mem l q)
  rw [tangentAt,eval_coord]
  have p : area P Q r z q/variableAt u z∉place u z :=
    fun h => ratio f e j m (scaled j n h)
  refine ⟨?_,t,?_⟩
  · change area P Q r z q≠0
    intro b
    rw [b,zero_div] at p
    exact p (zero_mem _)
  by_contra h
  exact p (fall_mem e.prime h t)

lemma derive (f : Window a q r b P Q) (e : Window b r z c P₁ Q₁)
    (j : Walk a q r b z c P Q) (m : Function.Commute P Q) (n : near u N q)
    (p : Polynomial (constants l))
    (h : aeval (variableAt u q) p/variableAt u z ∈place u z) :
    aeval (variableAt u q) (derivative p)/variableAt u z ∈place u z := by
  have s : variableAt u q ∈ belongs l a q := source_mem l a q false
  have v : aeval (variableAt u q) p∈belongs l a q := by
    clear h
    induction p using Polynomial.induction_on' with
    | add _ _ a b => rw [map_add];exact add_mem a b
    | monomial k c =>
      rw [aeval_monomial]
      exact mul_mem ((belongs l _ _).algebraMap_mem c) (pow_mem s _)
  have t := stable f e v (table_eval l q p) h
  rw [Derivation.map_aeval,smul_eq_mul,mul_comm,mul_div_assoc] at t
  have y := unit f e j m n
  simpa only [inv_mul_cancel_left₀ y.1] using mul_mem y.2.2 t

#print axioms unit
#print axioms derive
end
end SigmaLogarithm
