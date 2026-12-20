import SigmaBoxColumns

/-! The integral part of bounded height in a finite algebraic closure spans a finite-dimensional space under preservation. -/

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

theorem finite {S : Set (U u)} (l : Tendsto N u atTop)
    (mz : ∀ j,variableAt u (z j)∈small (rate_top l))
    (r : Preserves l S k) (inside : ∀ x∈S,x∈(BasisField l z).acl)
    (b₀ : ∀ x∈S,∃ f : ℕ → ℕ,(∀ᶠ i in u,f i≤ N i^5) ∧ variableAt u f=x) :
    FiniteDimensional (constants l) (Submodule.span (constants l) S) := by
  obtain ⟨B,e,s,b⟩ := exists_linearIndependent (constants l) S
  rw [←s]
  apply Module.Finite.span_of_finite
  by_contra t
  have : Infinite B := Set.infinite_coe_iff.mpr t
  let ι : Fin (limit d k 5) → B := fun i => Infinite.natEmbedding B i.val
  have inj : Function.Injective ι := (Infinite.natEmbedding B).injective.comp Fin.val_injective
  have hit (i) : (ι i).val∈S := e (ι i).property
  choose f g h using fun i => b₀ _ (hit i)
  have p : (fun j => variableAt u (f j))=Subtype.val ∘ ι := funext h
  have m (i) : variableAt u (f i)∈S := by rw [h];exact hit i
  apply columns l mz r f m (fun i => inside _ (m i)) g
  rw [p]
  exact b.comp _ inj

#print axioms finite
end
end SigmaBox
