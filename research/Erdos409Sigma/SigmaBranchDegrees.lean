import SigmaBranchNormal

/-! Specializing a nontrivial reduced combination gives a nonzero polynomial. -/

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

lemma independent_coeffs (p : I → K[X]) (h : ∀ i,p i≠0)
    (d : Function.Injective fun i => (p i).natDegree) (c : I → K)
    (z : ∑ i,Polynomial.C (c i)*p i=0) : c=0 := by
  by_contra n
  obtain ⟨i,t⟩ := Function.ne_iff.mp n
  let S := univ.filter fun j => c j≠0
  obtain ⟨j,v,e⟩ := exists_max_image S (fun j => (p j).natDegree)
    (show S.Nonempty from ⟨i,mem_filter.mpr ⟨mem_univ _,t⟩⟩)
  apply mul_ne_zero (mem_filter.mp v).2 (leadingCoeff_ne_zero.mpr (h j))
  have m := congrArg (fun f : K[X] => f.coeff (p j).natDegree) z
  rw [finsetSum_coeff,Finset.sum_eq_single j] at m
  · rwa [coeff_C_mul,coeff_natDegree,coeff_zero] at m
  · intro a _ ne
    rw [coeff_C_mul]
    by_cases u : c a=0
    · rw [u,zero_mul]
    have l := lt_of_le_of_ne (e a (mem_filter.mpr ⟨mem_univ _,u⟩)) (fun f => ne (d f))
    rw [coeff_eq_zero_of_natDegree_lt l,mul_zero]
  exact fun a => (a (mem_univ _)).elim

def expand (c : Normal n → K) := ∑ j,Polynomial.C (c j)*basisAt K j

lemma expand_injective (c : Normal n → K) (e : expand c=0) : c=0 := by
  apply independent_coeffs (basisAt K) (basis_nz K) _ c e
  simp_rw [degree_basis]
  exact distinct_degrees

#print axioms independent_coeffs
#print axioms expand_injective
end
end SigmaBranch
