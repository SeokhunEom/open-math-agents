import SigmaBranchObstruction

/-! The reduced monomials acquire pairwise different degrees on the next-base zero divisor. -/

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

abbrev Normal (n : ℕ) := {p : Fin (n+1) × Fin (n+1) // p.1.val=0 ∨ p.2.val≤1}
abbrev left (j : Normal n) := j.val.1.val
abbrev right (j : Normal n) := j.val.2.val

def basisAt (K : Type) [Field K] (j : Normal n) : K[X] :=
  Φ X ^ (n-left j)*X^right j

lemma distinct_degrees : Function.Injective (fun j : Normal n => 2*(n-left j)+right j) := by
  rintro ⟨⟨i,j⟩,s⟩ ⟨⟨m,k⟩,t⟩ e
  simp only [left,right] at e
  apply Subtype.ext
  change i.val=0 ∨ j.val≤1 at s
  change m.val=0 ∨ k.val≤1 at t
  change (i,j)=(m,k)
  exact Prod.ext (Fin.ext (show i.val=m.val by omega)) (Fin.ext (show j.val=k.val by omega))

lemma degree_basis (K : Type) [Field K] (j : Normal n) :
    (basisAt K j).natDegree=2*(n-left j)+right j := by
  have g : Φ (X : K[X]) ≠ 0 := by
    intro h
    have e := degree_phi (K:=K)
    rw [h,natDegree_zero] at e
    contradiction
  rw [basisAt,natDegree_mul (pow_ne_zero _ g) (pow_ne_zero _ X_ne_zero),
    natDegree_pow,degree_phi,natDegree_X_pow,mul_comm]

lemma basis_nz (K : Type) [Field K] (j : Normal n) : basisAt K j≠0 := by
  apply mul_ne_zero _ (pow_ne_zero _ X_ne_zero)
  apply pow_ne_zero
  intro h
  have e := degree_phi (K:=K)
  rw [h,natDegree_zero] at e
  contradiction

#print axioms distinct_degrees
#print axioms degree_basis
#print axioms basis_nz
end
end SigmaBranch
