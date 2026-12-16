import SigmaSurfaceDegreeRead

/-! Produce nonzero rational equations determined by the level and label. -/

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

def vanishes (p : Form) (a q r : ℕ) :=
  p.totalDegree ≤ 17 ∧ p≠0 ∧ MvPolynomial.eval (inputAt a q r) p=0

theorem realize (w : ∀ t∈Z,weight t≤17)
    (h : ¬LinearIndependent (scalars l c) (term (Z:=Z) u a q r)) :
    ∃ f : ℕ → Form,Known u N c f ∧ ∀ᶠ i in u,vanishes (f i) (a i) (q i) (r i) := by
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨b,s,j,k⟩ := h
  have n : liftQ u (b j).val.rep ≠ 0 := by
    rw [show liftQ u (b j).val.rep=(b j).val from mk_rep _]
    exact fun t => k (Subtype.ext t)
  refine ⟨_,known_poly b,?_⟩
  filter_upwards [mk_ne_zero.mp n,mk_eq_zero.mp ((readback_eval b).trans s)] with i a v
  refine ⟨assemble_degree w _,?_,v⟩
  intro e
  apply a
  change readback b i j=_
  rw [←assemble_coeff (readback b i) j,e]
  simp

#print axioms realize
end
end SigmaSurfaceDegree
