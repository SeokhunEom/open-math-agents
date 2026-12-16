import SigmaBranchFlow

/-! Both derivatives at the middle pair vanish modulo the third square prime. -/

namespace SigmaBranch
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

lemma flow_id (f : Window a q r b P Q) (x : U u) :
    flow a q P Q x = variableAt u r * jac P Q (variableAt u r) (variableAt u b) x +
      2*variableAt u b*jac P Q (variableAt u r) (variableAt u r) x := by
  have h := SigmaBracketBound.step f.step
  have j := congrArg P h
  have k := congrArg Q h
  have p : P (variableAt u a)=1 := f.basis.1
  have t : P (variableAt u q)=0 := f.basis.2.1
  have v : Q (variableAt u a)=0 := f.basis.2.2.1
  have w : Q (variableAt u q)=1 := f.basis.2.2.2
  simp only [pow_two,map_add,Derivation.leibniz,smul_eq_mul,Derivation.map_one_eq_zero,
    p,t] at j
  simp only [pow_two,map_add,Derivation.leibniz,smul_eq_mul,Derivation.map_one_eq_zero,
    v,w] at k
  simp only [flow,Φ,Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul,jac]
  linear_combination (P x)*k-(Q x)*j

def zeroAt (u : Ultrafilter ℕ) (z : ℕ → ℕ) (x : U u) :=
  ∃ g∈place u z,x=variableAt u z*g

lemma vanish (f : Window a q r b P Q) (e : Window b r z c P₁ Q₁) :
    zeroAt u z (flow a q P Q (variableAt u r)) ∧
    zeroAt u z (flow a q P Q (variableAt u b)) := by
  have p := factor_at f e
  have k : variableAt u z * factor P Q r b z = area P Q r b r :=
    mul_div_cancel₀ _ (prime_nz e.prime)
  constructor
  · refine ⟨_,mul_mem (nat_place u z r) p,?_⟩
    rw [flow_id f,mul_left_comm (variableAt u z),k,area,jac,jac]
    ring
  refine ⟨_,neg_mem (mul_mem (mul_mem (show (2:U u)∈place u z by simp)
    (nat_place u z b)) p),?_⟩
  rw [flow_id f,mul_neg,mul_left_comm (variableAt u z),k,area,jac,jac,jac]
  ring

#print axioms flow_id
#print axioms vanish
end
end SigmaBranch
