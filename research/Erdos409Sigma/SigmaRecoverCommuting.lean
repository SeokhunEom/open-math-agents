import SigmaRecoverInvariants

/-! Two commuting vector fields and a criterion for the logarithmic derivative to be invariant. -/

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

def scaleA (a : ℕ → ℕ) (P : Partial l) := (variableAt u a+1) • P

lemma commute (f : Window a q r b P Q) (m : Function.Commute P Q) (x : U u) :
    flow a q P Q (scaleA a P x)=scaleA a P (flow a q P Q x) := by
  have s : P (variableAt u a)=1 := f.basis.1
  have t : P (variableAt u q)=0 := f.basis.2.1
  have v : Q (variableAt u a)=0 := f.basis.2.2.1
  simp only [flow,SigmaBranch.Φ,scaleA,Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul,
    pow_two,map_add,map_sub,Derivation.leibniz,Derivation.map_one_eq_zero,
    show P (2 : U u)=0 by simpa only [map_ofNat] using P.map_algebraMap (2:constants l),s,t,v,m x]
  ring

lemma preserve_log (E D : Partial l) (m : Function.Commute D E)
    (v : x≠0) (j : D x=x*y) (t : E y=0) : D (E x/x)=0 := by
  rw [div_eq_mul_inv,Derivation.leibniz,m x,j,Derivation.leibniz,Derivation.leibniz_inv,j,t]
  simp only [smul_eq_mul]
  field_simp
  ring

#print axioms commute
#print axioms preserve_log
end
end SigmaRecover
