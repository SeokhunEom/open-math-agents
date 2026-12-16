import SigmaBothPlacesProducts

/-! Power products in the two inputs and first three powers of the next base. -/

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

abbrev Index (d : ℕ) := Fin 3 × Powers d

def row {K : Type} [Field K] (x : Bool → K) (y : K) (d : ℕ) : Index d → K :=
  three y (mon x)

lemma full_row (l : Tendsto N u atTop) (s : ∀ᶠ i in u,region (N i) (A i) (R i))
    (v : Broad u N (start R A 0)) (d : ℕ) :
    LinearIndependent (lookup l plain) (row (pair u (atIndex A 0) (atIndex R 0))
      (variableAt u (atIndex R 1)) d) := by
  let x := pair u (atIndex A 0) (atIndex R 0)
  obtain ⟨P,Q,f⟩ := window l s v
  have h : AlgebraicIndependent (constants l) x := SigmaTables.original (SigmaPlace.independent l s v)
  have t : LinearIndependent (constants l) (mon (d:=d) x) :=
    (IntermediateField.ai_iff_li_monomials.mp h).comp _ Subtype.val_injective
  have m (i : Index d) : row x (variableAt u (atIndex R 1)) d i ∈ (Surface l x).acl := by
    apply mul_mem
    · exact pow_mem f.next _
    exact (Surface l x).le_acl (member i.2)
  exact SigmaTables.transport f.free (fun i => mem_acl.mp (m i))
    (free f (distinct s) t member)

#print axioms full_row
end
end SigmaBothPlaces
