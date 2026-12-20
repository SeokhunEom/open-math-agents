import SigmaBoxSpan

/-! Each cell in the common field supplies two natural entries and a successor in that field. -/

namespace SigmaBox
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
open SigmaTables (Broad constants plain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {d k m n : ℕ} {z : Fin d → ℕ → ℕ} {r x y p : ℕ → ℕ} {f g : ℕ → Param d} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}
open SigmaLinear (Plane Batch Box GoodAt Works limit degreeSum rootIndex heightIndex index_pos allowance rational)
variable {R S : ℕ → ℕ → Prop} {d₀ : ℕ} {w : ℕ → I → ℕ} {c₀ : I → ℕ → Prop}
variable {g₀ : ℕ}
variable {S₀ : Set (U u)}
open SigmaTri (field Series Closed source val)
variable {T : Set (U u)} {L r₀ : ℕ → ℕ} {Q A Y₀ B : I → ℕ → ℕ}

lemma cell_locus (h : Series u N L r₀ Q A Y₀ B) (e : Closed l r₀ Q A Y₀ B T)
    {j : I} (w : source u Q A j ∈ field l T) :
    SigmaTri.val u A j ∈ locus l T ∧ SigmaTri.val u Q j ∈ locus l T ∧
    source u Y₀ B j ∈ field l T := by
  obtain ⟨q,a,k⟩ := e.step _ w
  refine ⟨⟨a,A j,?_,rfl⟩,⟨q,Q j,?_,rfl⟩,k⟩
  · filter_upwards [h.cell j,h.high] with i f d
    exact (Nat.le_mul_of_pos_right _ (pow_pos f.px.pos 2)).trans
      (f.cap.trans (Nat.pow_le_pow_left d _))
  filter_upwards [h.cell j,h.high] with i f d
  exact (SigmaTri.rootBound f).trans (Nat.pow_le_pow_left d _)

lemma combination {Z : J → U u} (h : ∀ j,Z j ∈ locus l T)
    (e : X∈Submodule.span (constants l) (Set.range Z)) : X∈field l T := by
  have s : Submodule.span (constants l) (Set.range Z) ≤ (field l T).toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (h j).1
  exact s e

lemma state {q a : U u} (h : q ∈ field l T) (i : a ∈ field l T) :
    a*q^2 ∈ field l T := by
  rw [sq]
  exact mul_mem i (mul_mem h h)

#print axioms cell_locus
#print axioms combination
#print axioms state
end
end SigmaBox
