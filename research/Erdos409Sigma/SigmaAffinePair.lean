import SigmaAffineExclusion

/-! A positive power of the middle base lies outside the first line. -/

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

lemma left_pair (f : Window a q r b P Q) (α γ β : constants l) (n : ℕ)
    (p : (α:U u)*variableAt u q+γ+β*variableAt u r^(n+1)=0) :
    α=0 ∧ γ=0 ∧ β=0 := by
  have h : β=0 := by
    by_contra k
    have s : γ.val∈axis l q := (axis l q).algebraMap_mem γ
    have g : variableAt u r^(n+1)∈axis l q := by
      rw [(eq_div_iff (show β.val≠0 from Subtype.coe_ne_coe.mpr k)).mpr
        (show variableAt u r^(n+1)*β.val= -(α.val*variableAt u q+γ.val) by
          linear_combination p)]
      exact div_mem (neg_mem (add_mem (mul_mem ((axis l q).algebraMap_mem α)
        (subset_adjoin _ _ (Set.mem_singleton _))) s)) ((axis l q).algebraMap_mem β)
    have t := mul_mem (f.line (inv_mem g)) (pow_mem (nat_place u r r) n)
    apply no_inverse f.prime
    convert t using 1
    have d := prime_nz f.prime
    rw [pow_succ]
    field_simp
  simp only [h,Subfield.coe_zero,zero_mul,add_zero] at p
  have y := congrArg Q p
  have a : α=0 := Subtype.ext (by
    simpa only [map_add,Derivation.leibniz,show Q α.val=0 from Q.map_algebraMap α,
      show Q γ.val=0 from Q.map_algebraMap γ,mul_zero,add_zero,map_zero,smul_eq_mul,Subfield.coe_zero,
      show Q (variableAt u q)=1 from f.basis.2.2.2,mul_one] using y)
  exact ⟨a,Subtype.ext (by simpa [a] using p),h⟩

#print axioms left_pair
end
end SigmaAffine
