import SigmaRecoverGraph

/-! All rational functions of the middle state are integral at the third base. -/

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

abbrev stateField (l : Tendsto N u atTop) (b r : ℕ → ℕ) :=
  adjoin (constants l) {variableAt u b*variableAt u r^2}

lemma phi_inverse (e : Window b r z c P₁ Q₁) :
    (phi (variableAt u r))⁻¹∈place u z := by
  have g : (variableAt u (SigmaThreeMin.phi ∘ r))⁻¹∈place u z :=
    nat_inverse (e.step.mono fun _ h => h.unit_b.2.symm)
      (.of_forall fun _ => by simp [SigmaThreeMin.phi])
  rwa [SigmaTwoPartials.phi_lift] at g

lemma state (e : Window b r z c P₁ Q₁) :
    ∀ x∈stateField l b r,x∈place u z := by
  let R := variableAt u r
  have y : R ∈ axis l r := subset_adjoin _ _ (Set.mem_singleton _)
  have t : graph R∈axis l r :=
    div_mem (neg_mem (mul_mem (pow_mem y _) (add_mem y (one_mem _))))
      (add_mem (add_mem (pow_mem y _) y) (one_mem _))
  apply lift_units e (mul_mem (nat_place u z b) (pow_mem (nat_place u z r) _)) t _ (graph_free e)
  refine ⟨_,mul_mem (mul_mem (mul_mem (nat_place u z c) (nat_place u z z))
    (pow_mem (nat_place u z r) 2)) (phi_inverse e),?_⟩
  have m := SigmaBracketBound.step e.step
  unfold graph
  dsimp only [R]
  field_simp [nonzero u r]
  unfold phi
  linear_combination -(variableAt u r)^2*m

#print axioms phi_inverse
#print axioms state
end
end SigmaRecover
