import SigmaLogarithmChain

/-! A constant bracket ratio makes the logarithmic derivative exact. -/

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

def pot (q : ℕ → ℕ) (D : Partial l) (x w : U u) :=
  -(D x/x+w*x)/(2*variableAt u q+1)

lemma primitive (b : P (D x)=D (P x)-t*P x)
    (m : D (P x/x)= -(w*P x)) (a : P w=0)
    (p : P t=0) (n : t≠0) :
    P (-(D x/x+w*x)/t)=P x/x := by
  rw [div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,
    p,smul_zero,map_neg,map_add,Derivation.leibniz,a,log_chain b,m]
  simp only [smul_eq_mul]
  field_simp
  ring

lemma twice (u : Ultrafilter ℕ) (q : ℕ → ℕ) : 2*variableAt u q+1≠0 := by
  have j : liftQ u (2*(fun i => (q i:ℚ))+1)≠0 := by
    apply mk_ne_zero.mpr
    filter_upwards with i
    change 2*(q i:ℚ)+1≠0
    positivity
  simp only [map_add,map_mul,map_ofNat,map_one] at j
  exact j

#print axioms primitive
#print axioms twice
end
end SigmaLogarithm
