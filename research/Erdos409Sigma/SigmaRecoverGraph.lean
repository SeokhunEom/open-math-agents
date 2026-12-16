import SigmaRecoverLift

/-! A moving rational function of the middle base is transcendental over the table constants. -/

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

def graph {K : Type} [Field K] (r : K) := -(r^3*(r+1))/phi r

lemma nonzero (u : Ultrafilter ℕ) (r : ℕ → ℕ) : phi (variableAt u r) ≠ 0 := by
  have n : variableAt u (SigmaThreeMin.phi ∘ r) ≠ 0 :=
    mk_ne_zero.mpr (.of_forall fun _ => Nat.cast_ne_zero.mpr (by simp [SigmaThreeMin.phi]))
  rwa [SigmaTwoPartials.phi_lift] at n

lemma positive (p : ∀ᶠ i in u,(r i).Prime) :
    let R := variableAt u r
    R^2*(2*R^3+4*R^2+6*R+3)≠0 := by
  let R := fun i => (r i:ℚ)
  have h : liftQ u (R^2*(2*R^3+4*R^2+6*R+3)) ≠ 0 := by
    apply mk_ne_zero.mpr
    filter_upwards [p] with i h
    have a := h.pos
    change (r i:ℚ)^2*(2*(r i:ℚ)^3+4*(r i:ℚ)^2+6*(r i:ℚ)+3)≠0
    positivity
  simp only [map_pow,map_add,map_ofNat,map_mul] at h
  exact h

lemma graph_free (e : Window b r z c P₁ Q₁) :
    Transcendental (constants l) (graph (variableAt u r)) := by
  intro h
  have w : Q₁ (graph (variableAt u r))=0 := deriv_zero_of_isAlgebraic Q₁ h
  have n : Q₁ (variableAt u r)=1 := e.basis.2.2.2
  have s := div_mul_cancel₀ (-(variableAt u r^3*(variableAt u r+1))) (nonzero u r)
  change graph (variableAt u r)*phi (variableAt u r)=_ at s
  have k := congrArg Q₁ s
  unfold phi at s k
  simp only [map_neg,map_add,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,
    w,n,Derivation.map_one_eq_zero] at k
  norm_num at k
  apply positive (e.step.mono fun _ g => g.src.qp)
  linear_combination ((variableAt u r)^2+variableAt u r+1)*k-(2*variableAt u r+1)*s

#print axioms nonzero
#print axioms positive
#print axioms graph_free
end
end SigmaRecover
