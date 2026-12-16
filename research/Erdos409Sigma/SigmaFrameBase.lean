import SigmaFrameLift

/-! Restrict the two derivations to a smaller constant field and retain the quartic relation. -/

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

def lower (h : F≤constants l) (P : Partial l) : Derivation F (U u) (U u) where
  toFun := P
  map_add' := map_add P
  map_smul' := by
    intro a x
    have e : P a.val=0 := P.map_algebraMap ⟨_,h a.property⟩
    change P (a.val*x)=a.val*P x
    rw [Derivation.leibniz,e,smul_zero,add_zero,smul_eq_mul]
  map_one_eq_zero' := P.map_one_eq_zero
  leibniz' := P.leibniz

lemma lower_axes (f : Window a q r b P Q) (h : F≤constants l) :
    Axes (lower h P) (lower h Q) (variableAt u a) (variableAt u q) :=
  ⟨f.basis.1,f.basis.2.1,f.basis.2.2.1,f.basis.2.2.2⟩

lemma over_graph (u : Ultrafilter ℕ) (r : ℕ → ℕ) (F : Subfield (U u)) :
    IsAlgebraic (adjoin F {graph (variableAt u r)}) (variableAt u r) := by
  let E := adjoin F {graph (variableAt u r)}
  let g : E := ⟨_,subset_adjoin F _ (Set.mem_singleton _)⟩
  refine ⟨_,SigmaSeparation.state_ne g,?_⟩
  rw [SigmaSeparation.state_eval,add_comm]
  exact SigmaAffine.graph_eq r u

#print axioms lower_axes
#print axioms over_graph
end
end SigmaFrame
