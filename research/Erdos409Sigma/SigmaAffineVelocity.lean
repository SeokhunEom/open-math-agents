import SigmaAffineSlope

/-! A two-term expression for the third base makes the rescaled velocity homogeneous. -/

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

lemma commute_log (E D : Partial l) (m : Function.Commute D E)
    (v : x≠0) (j : D x=x*y) : D (E x/x)=E y := by
  rw [Derivation.leibniz_div,m x,j,Derivation.leibniz]
  simp only [smul_eq_mul]
  field_simp
  ring

lemma velocity (E D : Partial l) (m : Function.Commute D E)
    (v : x≠0) (j : D x=x*(w*(y+β*x^n)))
    (a : E w=0) (b : E y=0) (c : E β=0) :
    D ((E x/x)/x^n)=(-((n:U u)*w)*y)*((E x/x)/x^n) := by
  have h := commute_log E D m v j
  have e : E (x^n)=((n:U u)*(E x/x))*x^n :=
    SigmaSeparation.powers (D:=E) (s:=E x/x) (div_mul_cancel₀ _ v).symm n
  rw [Derivation.leibniz,a,map_add,b,Derivation.leibniz,c,e] at h
  simp only [zero_add,smul_eq_mul] at h
  rw [Derivation.leibniz_div,h,SigmaSeparation.powers (show D x=w*(y+β*x^n)*x
    from j.trans (mul_comm ..))]
  simp only [smul_eq_mul]
  field_simp
  ring

#print axioms commute_log
#print axioms velocity
end
end SigmaAffine
