import SigmaBranchDetect

/-! No nonzero affine relation on all four primes is possible on two successive windows. -/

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
variable {K : Type} [Field K] {I : Type} [Fintype I]

lemma affine (f : Window a q r b P Q) (e : Window b r z c P₁ Q₁)
    (s : ∀ᶠ i in u,(r i).Coprime (b i))
    (d v t w g : constants l)
    (j : (d:U u)*variableAt u b+(v:U u)*variableAt u a+(t:U u)*variableAt u q+
        (w:U u)*variableAt u r+g=0) :
    d=0 ∧ v=0 ∧ t=0 ∧ w=0 ∧ g=0 := by
  have hd : d=0 := by
    by_contra k
    apply obstruction' (v:=v) (t:=Polynomial.C t) (w:=Polynomial.C w*X+Polynomial.C g) f e k
    rw [map_add,map_mul,aeval_C,aeval_C,aeval_X,aeval_C]
    change d.val*variableAt u b+v.val*variableAt u a+variableAt u q*t.val+
      (w.val*variableAt u r+g.val)=0
    linear_combination j
  simp only [hd,Subfield.coe_zero,zero_mul,zero_add] at j
  have hw : w=0 := by
    by_contra k
    apply f.ramified s
    have w₀ : (w:U u)≠0 := Subtype.coe_ne_coe.mpr k
    let F := Surface l (pair u a q)
    have a₀ : variableAt u a∈F := subset_adjoin _ _ (Set.mem_range_self true)
    have q₀ : variableAt u q∈F := subset_adjoin _ _ (Set.mem_range_self false)
    have h : variableAt u r=
        -((v:U u)*variableAt u a+(t:U u)*variableAt u q+g)/(w:U u) := by
      apply (eq_div_iff w₀).mpr
      linear_combination j
    rw [h]
    exact div_mem (neg_mem (add_mem (add_mem (mul_mem (F.algebraMap_mem v) a₀)
      (mul_mem (F.algebraMap_mem t) q₀)) (F.algebraMap_mem g))) (F.algebraMap_mem w)
  simp only [hw,Subfield.coe_zero,zero_mul,add_zero] at j
  have dv (E : Partial l) : (v:U u)*E (variableAt u a)+(t:U u)*E (variableAt u q)=0 := by
    have k := congrArg E j
    simpa only [map_add,Derivation.leibniz,smul_eq_mul,map_zero,
      show E v.val=0 from E.map_algebraMap v,show E t.val=0 from E.map_algebraMap t,
      show E g.val=0 from E.map_algebraMap g,mul_zero,add_zero] using k
  have hv : v=0 := Subtype.ext (by
    simpa only [show P (variableAt u a)=1 from f.basis.1,
      show P (variableAt u q)=0 from f.basis.2.1,mul_one,mul_zero,add_zero,Subfield.coe_zero] using dv P)
  have ht : t=0 := Subtype.ext (by
    simpa only [show Q (variableAt u a)=0 from f.basis.2.2.1,
      show Q (variableAt u q)=1 from f.basis.2.2.2,mul_one,mul_zero,zero_add,Subfield.coe_zero] using dv Q)
  exact ⟨hd,hv,ht,hw,Subtype.ext (by simpa only [hv,ht,Subfield.coe_zero,zero_mul,zero_add] using j)⟩

#print axioms affine
end
end SigmaBranch
