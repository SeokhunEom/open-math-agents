import SigmaBoxFinite

/-! Enumerate a finite set of integral generators without changing its relative algebraic closure. -/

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

def Natural (u : Ultrafilter ℕ) (N : ℕ → ℕ) (x : U u) :=
  ∃ f : ℕ → ℕ,(∀ᶠ i in u,f i≤ N i^5) ∧ variableAt u f=x

lemma enumerate {T : Set (U u)} (fin : T.Finite) (m : ∀ x∈T,Natural u N x) :
    ∃ z : Fin T.ncard → ℕ → ℕ,Set.range (variableAt u ∘ z)=T ∧
      (∀ j,∀ᶠ i in u,z j i≤ N i^5) := by
  let := fin.fintype
  have h : Fintype.card T=T.ncard := by
    rw [Set.ncard_eq_toFinset_card',Set.toFinset_card]
  let e : Fin T.ncard ≃ T := (Fintype.equivFinOfCardEq h).symm
  choose f g p using fun j => m _ (e j).property
  refine ⟨f,Set.ext fun x => ⟨?_,?_⟩,g⟩
  · rintro ⟨j,rfl⟩
    rw [Function.comp_apply,p j]
    exact (e j).property
  intro hx
  obtain ⟨j,w⟩ := e.surjective ⟨x,hx⟩
  exact ⟨j,(p j).trans (congrArg Subtype.val w)⟩

#print axioms enumerate
end
end SigmaBox
