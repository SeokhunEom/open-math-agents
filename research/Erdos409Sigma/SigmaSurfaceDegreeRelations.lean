import SigmaSurfaceDegreeDescend

/-! Apply descent to the support of the primitive equation. -/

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
open SigmaTilt (entry Form put Plane inflate)
variable {F : Subfield (U u)}
open SigmaLabels (Known scalars le_tables)
open SigmaFrame (firstTwo)
open SigmaTilt (Power weight)
variable {Z : Finset Power}

def term (u : Ultrafilter ℕ) (a q r : ℕ → ℕ) (t : Z) :=
  SigmaTilt.value (variableAt u a) (variableAt u q) (variableAt u r) t.val

lemma monomial_mem (h : IsAlgebraic (firstTwo F a q) (variableAt u r)) (t : Z) :
    term u a q r t ∈ (firstTwo F a q).acl := by
  have x : variableAt u a ∈ (firstTwo F a q).acl :=
    le_acl _ (subset_adjoin _ _ (by simp))
  have y : variableAt u q ∈ (firstTwo F a q).acl :=
    le_acl _ (subset_adjoin _ _ (by simp))
  exact mul_mem (mul_mem (pow_mem x _) (pow_mem y _)) (pow_mem (mem_acl.mpr h) _)

lemma relations (l : Tendsto N u atTop)
    (s : ∀ᶠ i in u,Chain (N i) 3 (A i) (T i)) (b : Broad u N (start T A 0))
    (n : ∀ j≤2,narrow u N A T j) (k : Small u N plain c)
    (h : IsAlgebraic (firstTwo (scalars l c) (atIndex A 0) (atIndex T 0))
      (variableAt u (atIndex T 1))) :
    ∃ Z : Finset Power,(∀ t∈Z,weight t ≤ 17) ∧ ¬LinearIndependent (scalars l c)
      (term (Z:=Z) u (atIndex A 0) (atIndex T 0) (atIndex T 1)) := by
  obtain ⟨p,v,e,g⟩ := surface l s b n
  obtain ⟨Z,m,w⟩ := SigmaTilt.support _ _ v e g
  have j := SigmaSharp.independent l s b (j:=0) (by decide) (n _ (by decide))
  exact ⟨Z,m,fun r => w (descend_columns k j (monomial_mem h) r)⟩

#print axioms monomial_mem
#print axioms relations
end
end SigmaSurfaceDegree
