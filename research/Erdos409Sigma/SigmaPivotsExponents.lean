import SigmaPivotsEquation
import SigmaRunEquation

/-! Represent the degree box of a two-variable equation by a square matrix of rational coefficients. -/

namespace SigmaPivots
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
open MvPolynomial
open SigmaLong (MatrixAt eqn eqn_bi)
open SigmaGenericPair (atPoint)
open SigmaMoving (monoValue)
open SigmaAtlas (Bidegree ZeroAt)
open SigmaSieve (Chain)
variable {d N : ℕ} {P : MvPolynomial Bool ℚ} {p : Marks}

abbrev Grid (d : ℕ) := Fin (d+1) × Fin (d+1)

def exps (i : Grid d) : Bool →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun b => if b then i.2.val else i.1.val)

lemma exps_injective : Function.Injective (exps (d:=d)) := by
  intro i j h
  exact Prod.ext (Fin.ext (congrArg (fun z : Bool →₀ ℕ => z false) h))
    (Fin.ext (congrArg (fun z : Bool →₀ ℕ => z true) h))

lemma support (h : P ∈ restrictDegree Bool ℚ d) :
    P.support ⊆ univ.image (exps (d:=d)) := by
  intro z hz
  have a := (mem_restrictDegree _ _ _).mp h z hz
  refine mem_image.mpr ⟨(⟨z false,Nat.lt_succ_of_le (a false)⟩,
    ⟨z true,Nat.lt_succ_of_le (a true)⟩),mem_univ _,?_⟩
  ext b
  cases b <;> rfl

def matrix (d : ℕ) (P : MvPolynomial Bool ℚ) : MatrixAt (d+1) :=
  fun i => P.coeff (exps i)

lemma matrix_ne (h : P ∈ restrictDegree Bool ℚ d) (l : P ≠ 0) : matrix d P ≠ 0 := by
  obtain ⟨z,f⟩ := exists_coeff_ne_zero l
  obtain ⟨i,_,rfl⟩ := mem_image.mp (support h (mem_support_iff.mpr f))
  exact fun e => f (congrFun e i)

#print axioms exps_injective
#print axioms support
#print axioms matrix_ne
end
end SigmaPivots
