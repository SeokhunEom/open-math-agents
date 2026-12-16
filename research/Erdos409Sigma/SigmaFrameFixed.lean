import SigmaFrameChain

/-! A scaled coordinate with vanishing Jacobian residue cannot introduce a fresh scalar. -/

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
variable {u₁ u₂ : ℕ → ℕ} {P₂ Q₂ : Partial l}

lemma fixed (f : Window a q r b P Q) (h : F≤constants l)
    (s : IsAlgebraic (firstTwo F a q) (variableAt u r))
    (e : Window c z u₁ u₂ P₂ Q₂)
    (t : x∈constants l) (n : x≠0) (m : variableAt u c*variableAt u z^2∈three F a q r)
    (v : x*variableAt u z∈three F a q r)
    (j : jac P Q (variableAt u r) (variableAt u c*variableAt u z^2) (x*variableAt u z) ≠ 0)
    (d : zeroAt u u₁
      (jac P Q (variableAt u r) (variableAt u c*variableAt u z^2) (x*variableAt u z))) :
    IsAlgebraic F x := by
  by_contra w
  have k := dual (lower_axes f h) (mem_acl.mp (inside s m)) (mem_acl.mp (inside s v))
    (mem_acl.mp (inside s (bracket f h s m v))) (right_ne_zero_of_mul j)
  exact survives e.prime (joint e h t n w) k j d

#print axioms fixed
end
end SigmaFrame
