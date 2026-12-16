import SigmaBranchReduction

/-! The normal monomials are independent after reduction at the second square prime. -/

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

lemma project (f : Window a q r b P Q) (j : Normal n) :
    zeroAt u r (Φ (variableAt u q)^n * term (variableAt u a+1) (variableAt u q) j -
      aeval (variableAt u q) (basisAt (constants l) j)) := by
  let A := variableAt u a+1
  let q₀ := variableAt u q
  let p := Φ q₀
  have v := norm_mem u q r
  have h : A*p∈place u r := mul_mem (add_mem (nat_place u r a) (one_mem _)) v
  have e := (at_one f).pow h (left j)
  have s := e.mul (mul_mem (pow_mem v (n-left j)) (pow_mem (nat_place u r q) (right j)))
  have w : aeval q₀ (basisAt (constants l) j)=p^(n-left j)*q₀^right j := by
    simp only [basisAt,p,Φ,map_mul,map_add,map_pow,aeval_X,map_one]
  rw [w]
  change zeroAt u r (p^n*(A^left j*q₀^right j)-_)
  have d : left j≤n := Nat.le_of_lt_succ j.val.1.isLt
  have g : p^n=p^(n-left j)*p^left j := by rw [←pow_add,Nat.sub_add_cancel d]
  convert s using 1
  change p^n*(A^left j*q₀^right j)-p^(n-left j)*q₀^right j =
    p^(n-left j)*q₀^right j*((A*p)^left j-1)
  rw [g,mul_pow]
  ring

lemma detect (f : Window a q r b P Q) (m : Normal n → constants l)
    (k : zeroAt u r (∑ j,(m j:U u)*term (variableAt u a+1) (variableAt u q) j)) :
    m=0 := by
  have d := zeroAt.total (fun j => (project f j).mul (f.constant (m j).property))
  have v := (k.mul (pow_mem (norm_mem u q r) n)).sub d
  have t : zeroAt u r (aeval (variableAt u q) (expand m)) := by
    convert v using 1
    simp only [expand,map_sum,map_mul,aeval_C,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    change (m j : U u)*_=_
    ring
  apply expand_injective
  by_contra e
  apply f.avoid _ e
  obtain ⟨y,s,h⟩ := t
  rwa [h,mul_div_cancel_left₀ _ (prime_nz f.prime)]

#print axioms project
#print axioms detect
end
end SigmaBranch
