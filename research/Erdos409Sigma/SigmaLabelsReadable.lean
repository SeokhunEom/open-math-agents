import SigmaLabelsDisjoint
import SigmaLabelsFormula

/-! Read a rational expression over the smaller constants without additional labels. -/

namespace SigmaLabels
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
open SigmaGenericPair (variableAt)
open SigmaFrame SigmaSharp Polynomial
variable {u : Ultrafilter ℕ} {N a q r z : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y : U u} {I J R S : Type} {d k m : ℕ}
variable {c : ℕ → J} {f : ℕ → R} {g : ℕ → S}

lemma readable (h : x ∈ three (scalars l c) a q r) : Formula u N a q r c x := by
  induction h using IntermediateField.adjoin_induction with
  | mem y hy =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact proj 0
    · exact proj 1
    exact proj 2
  | algebraMap y =>
    have b := scalar (a:=a) (q:=q) (r:=r) y.val.rep
      (show Known u N c y.val.rep from y.property.2)
    unfold liftQ at b
    rw [mk_rep] at b
    exact b
  | add _ _ _ _ a b => exact a.add b
  | mul _ _ _ _ a b => exact a.mul b
  | inv _ _ a => exact a.inv


lemma rule (h : variableAt u z∈three (scalars l c) a q r) :
    ∃ (m : ℕ) (f : ℕ → Rule),Known u N c f ∧
      ∀ᶠ i in u,Fits m (f i) ∧ Predicts (f i) (a i) (q i) (r i) (z i) := by
  obtain ⟨m,f,p,b,e,h⟩ := readable h
  refine ⟨m,f,b,?_⟩
  filter_upwards [h,mk_eq_mk.mp e] with i s t
  rw [t] at s
  exact s

#print axioms readable
#print axioms rule
end
end SigmaLabels
