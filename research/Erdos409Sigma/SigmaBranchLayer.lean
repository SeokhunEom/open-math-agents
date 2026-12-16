import SigmaBranchPoints

/-! Prepending an independent layer of reduced monomials preserves linear independence. -/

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

def layer (a q r : K) (n : ℕ) (v : I → K) : Normal n ⊕ I → K :=
  Sum.elim (term (a+1) q) (fun i => r*v i)

omit [Fintype I] in
lemma layer_mem (u : Ultrafilter ℕ) (a q r : ℕ → ℕ)
    {y : I → U u} (v : ∀ i,y i∈place u r) (n : ℕ) :
    ∀ i,layer (variableAt u a) (variableAt u q) (variableAt u r) n y i∈place u r := by
  rintro (j|i)
  · exact term_mem u a q r j
  exact mul_mem (nat_place u r r) (v i)

lemma layer_free (f : Window a q r b P Q) {y : I → U u}
    (v : ∀ i,y i∈place u r) (w : LinearIndependent (constants l) y) (n : ℕ) :
    LinearIndependent (constants l)
      (layer (variableAt u a) (variableAt u q) (variableAt u r) n y) := by
  rw [Fintype.linearIndependent_iff]
  intro c h j
  let s := fun i : I => c (Sum.inr i)
  let m := fun i : Normal n => c (Sum.inl i)
  have k : (∑ i,(m i:U u)*term (variableAt u a+1) (variableAt u q) i) +
      variableAt u r*(∑ i,(s i:U u)*y i)=0 := by
    rw [Fintype.sum_sum_type] at h
    simpa only [s,m,layer,Sum.elim_inl,Sum.elim_inr,Algebra.smul_def,Finset.mul_sum,
      mul_left_comm (variableAt u r)] using! h
  have z := detect f m ⟨_,neg_mem (sum_mem (fun i _ => mul_mem (f.constant (s i).property)
    (v i))),by rw [mul_neg];exact eq_neg_of_add_eq_zero_left k⟩
  rcases j with l|i
  · exact congrFun z l
  rw [z] at k
  simp only [Pi.zero_apply,Subfield.coe_zero,zero_mul,Finset.sum_const_zero,zero_add] at k
  exact Fintype.linearIndependent_iff.mp w s ((mul_eq_zero.mp k).resolve_left (prime_nz f.prime)) i

#print axioms layer_mem
#print axioms layer_free
end
end SigmaBranch
