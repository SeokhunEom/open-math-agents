import SigmaAffineImages

/-! The middle state specializes to the quartic state map. -/

namespace SigmaAffine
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

lemma graph_eq (r : ℕ → ℕ) (u : Ultrafilter ℕ) :
    eqn (graph (variableAt u r)) (variableAt u r)=0 := by
  rw [eqn,graph,div_mul_cancel₀ _ (nonzero u r),neg_add_cancel]

lemma linkH (e : Window b r z c P₁ Q₁) :
    Link l r z (variableAt u b*variableAt u r^2) (graph (variableAt u r)) := by
  have m := (linkR e).line
  refine ⟨mul_mem (nat_place u z b) (pow_mem (nat_place u z r) _),
    div_mem (neg_mem (mul_mem (pow_mem m 3) (add_mem m (one_mem _)))) ((linkR e).phi.line),?_⟩
  have j := transition e.step
  have t := graph_eq r u
  refine ⟨_,mul_mem (mul_mem (mul_mem (pow_mem (nat_place u z r) 2) (nat_place u z c))
    (nat_place u z z)) (phi_inverse e),?_⟩
  apply mul_right_cancel₀ (nonzero u r)
  rw [mul_assoc (variableAt u z),mul_assoc _ _ (phi (variableAt u r)),
    inv_mul_cancel₀ (nonzero u r),mul_one]
  unfold eqn at j t
  linear_combination j-t

lemma imageH (e : Window b r z c P₁ Q₁) : graph (variableAt u r) ∈ lifted e :=
  ⟨_,(stateField l b r).le_acl (subset_adjoin _ _ (Set.mem_singleton _)),linkH e⟩

#print axioms graph_eq
#print axioms linkH
#print axioms imageH
end
end SigmaAffine
