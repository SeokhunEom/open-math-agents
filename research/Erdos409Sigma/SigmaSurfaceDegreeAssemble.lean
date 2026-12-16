import SigmaSurfaceDegreeRelations

/-! Write a rational three-variable polynomial with these weights and recover each coefficient. -/

namespace SigmaSurfaceDegree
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
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {a q r x y p : ℕ → ℕ} {f g : ℕ → Param 2} {d k m n : ℕ} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}
open SigmaCell (Budget Framed Scale plus rem quot)
open SigmaLinear (residue reduce_pair Batch)
variable {b z d₀ : ℕ → ℕ}
open SigmaSharp (near)
variable {M : ℕ}
variable {R S : ℕ → ℕ → Prop}
open SigmaTables (Partial)
open SigmaSharp (Walk belongs)
open SigmaGenericPair (pair)
variable {P Q : Partial l} {A T : ℕ → ℕ → ℕ}
set_option exponentiation.threshold 1100
open SigmaCertificates (base height_bound)
open SigmaPlaneDet (columns Room room)
variable {L : Fin 18 → ℕ → ℕ}

variable {F : Subfield (U u)}
open SigmaLabels (Known scalars le_tables)
open SigmaFrame (firstTwo)
open SigmaTilt (Power weight)
variable {Z : Finset Power}
open MvPolynomial
open SigmaBranch (Form inputAt)

def exponent (t : Power) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![t (some true),t (some false),t none]

lemma separate : Function.Injective exponent := by
  intro s t h
  ext i
  rcases i with _|b
  · exact DFunLike.congr_fun h 2
  cases b
  · exact DFunLike.congr_fun h 1
  exact DFunLike.congr_fun h 0

def assemble (b : Z → ℚ) : Form :=
  ∑ t : Z,MvPolynomial.monomial (exponent t.val) (b t)

lemma assemble_coeff (b : Z → ℚ) (j : Z) :
    (assemble b).coeff (exponent j.val)=b j := by
  change MvPolynomial.coeffAddMonoidHom (exponent j.val) (assemble b)=_
  rw [assemble,map_sum,sum_eq_single j]
  · simp
  · intro t _ e
    simp [separate.ne (Subtype.val_injective.ne e)]
  · simp

lemma assemble_degree (w : ∀ t∈Z,weight t≤17) (b : Z → ℚ) :
    (assemble b).totalDegree ≤ 17 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  apply (MvPolynomial.totalDegree_monomial_le _ _).trans
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_three]
  change i.val (some true) + i.val (some false) + i.val none ≤ 17
  have h := w _ i.property
  unfold weight at h
  omega

#print axioms separate
#print axioms assemble_coeff
#print axioms assemble_degree
end
end SigmaSurfaceDegree
