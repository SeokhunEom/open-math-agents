import SigmaBothPlacesQuadratic

/-! Extend independence by all powers of the new base through degree two. -/

namespace SigmaBothPlaces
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
open SigmaLogarithm (tangentAt)
open SigmaJacobianPlane (coord eval_coord)
open SigmaDouble
variable {F : IntermediateField (constants l) (U u)} {h₀ h₁ h₂ : Polynomial F}
open SigmaCofactor (start forward)
open SigmaSieve (Chain)
variable {A R : ℕ → ℕ → ℕ}
variable {I : Type} [Fintype I]

def three {K : Type} [Field K] (w : K) (v : I → K) (j : Fin 3 × I) :=
  w^j.1.val*v j.2

lemma free (f : Window a q r b P Q) (k : ∀ᶠ i in u,(r i).Coprime (b i)) {v : I → U u}
    (h : LinearIndependent (constants l) v) (d : ∀ i,v i∈Surface l (pair u a q)) :
    LinearIndependent (constants l) (three (variableAt u r) v) := by
  let G := Surface l (pair u a q)
  rw [Fintype.linearIndependent_iff]
  intro c t
  let s := fun j => ∑ i,c (j,i) • v i
  have m (j) : s j∈G := G.sum_mem fun i _ => G.smul_mem (d i)
  have e : s 0 + variableAt u r*s 1 + variableAt u r^2*s 2=0 := by
    rw [Fintype.sum_prod_type,Fin.sum_univ_three] at t
    simp only [s,Finset.mul_sum,Algebra.smul_def]
    simpa only [three,Fin.val_zero,Fin.val_one,show (2:Fin 3).val=2 from rfl,pow_zero,one_mul,pow_one,
      Algebra.smul_def,mul_left_comm (variableAt u r),mul_left_comm (variableAt u r^2)] using t
  have j : s 2=0 := by
    by_contra n
    apply no_quadratic f k (div_mem (m 0) (m 2)) (div_mem (m 1) (m 2))
    field_simp
    linear_combination e
  rw [j,mul_zero,add_zero] at e
  have z : s 1=0 := by
    by_contra n
    apply f.ramified k
    rw [(eq_div_iff n).mpr (eq_neg_of_add_eq_zero_right e)]
    exact div_mem (neg_mem (m 0)) (m 1)
  rw [z,mul_zero,add_zero] at e
  rintro ⟨t,i⟩
  have w : s t=0 := by fin_cases t <;> assumption
  exact Fintype.linearIndependent_iff.mp h (fun j => c (t,j)) w i

#print axioms free
end
end SigmaBothPlaces
