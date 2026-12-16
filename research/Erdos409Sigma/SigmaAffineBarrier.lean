import SigmaAffineMissing

/-! A specialization of any first integral cannot separate the two rational points above zero. -/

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

lemma free (e : Window b r z c P₁ Q₁) : Transcendental (constants l) (variableAt u r) := by
  intro a
  have h : Q₁ (variableAt u r)=1 := e.basis.2.2.2
  exact zero_ne_one ((deriv_zero_of_isAlgebraic Q₁ a).symm.trans h)

lemma barrier (f : Window a q r b P Q) (e : Window b r z c P₁ Q₁)
    {A B : Polynomial (constants l)} (m : x∈belongs l a q)
    (d : flow a q P Q x=0) (k : Link l r z x y)
    (s : aeval (variableAt u r) A=y*aeval (variableAt u r) B) :
    eval (-1) A*eval 0 B=eval (-1) B*eval 0 A := by
  by_contra j
  apply missing e
  apply SigmaSeparation.recovery (free e) A B j (lifted e) (imageH e)
    (show y∈lifted e from ⟨x,mem_acl.mpr (algebraic f m d),k⟩) _ s
  rw [add_comm]
  exact graph_eq r u

#print axioms free
#print axioms barrier
end
end SigmaAffine
