import SigmaLogarithmIndependent

/-! Compare the two orders of differentiation on a logarithmic derivative. -/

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

lemma chain (f : Window a q r b P Q) (m : Function.Commute P Q) (x : U u) :
    P (flow a q P Q x)=flow a q P Q (P x)-(2*variableAt u q+1)*P x := by
  have s : P (variableAt u a)=1 := f.basis.1
  have t : P (variableAt u q)=0 := f.basis.2.1
  simp only [flow,SigmaBranch.Φ,Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul,
    pow_two,map_add,map_sub,Derivation.leibniz,Derivation.map_one_eq_zero,
    show P (2 : U u)=0 by simpa only [map_ofNat] using P.map_algebraMap (2:constants l),s,t,m x]
  ring

lemma log_chain (b : P (D x)=D (P x)-t*P x) :
    P (D x/x)=D (P x/x)-t*(P x/x) := by
  simp only [div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,smul_eq_mul,b]
  ring

lemma log_step (z : x≠0) (n : y≠0) (c : D (x*(P y/y))=0)
    (a : D x=x*y*w) : D (P y/y)= -(w*P y) := by
  have e : x*D (P y/y)+P y/y*(x*y*w)=0 := by
    rw [←a]
    exact (D.leibniz x (P y/y)).symm.trans c
  apply mul_left_cancel₀ z
  rw [div_mul_eq_mul_div,show P y*(x*y*w)/y=x*(w*P y) from by field_simp] at e
  linear_combination e

#print axioms chain
#print axioms log_chain
#print axioms log_step
end
end SigmaLogarithm
