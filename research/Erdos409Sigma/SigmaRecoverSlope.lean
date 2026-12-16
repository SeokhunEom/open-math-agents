import SigmaRecoverBarrier

/-! The transition polynomial and its derivative under a fixed third base. -/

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

lemma transition (e : ∀ᶠ i in u,Step (N i) (r i) (b i) (z i) (c i)) :
    eqn (variableAt u b*variableAt u r^2) (variableAt u r) =
      variableAt u r^2*variableAt u c*variableAt u z^2 := by
  have j := SigmaBracketBound.step e
  unfold eqn phi
  linear_combination -(variableAt u r)^2*j

lemma identity (m : D h=h+1) (j : x≠0) (p : eqn h x=x^2*y*t^2)
    (v : D t=0) :
    slope h (D x/x) x=t*((2*x*D x*y+x^2*D y)*t) := by
  have a := congrArg D p
  simp only [eqn,phi,map_add,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,
    m,v,Derivation.map_one_eq_zero] at a
  norm_num at a
  rw [slope,phi,mul_assoc _ x (D x/x),mul_div_cancel₀ _ j]
  linear_combination a

#print axioms transition
#print axioms identity
end
end SigmaRecover
