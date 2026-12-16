import SigmaSurfaceDegreeGood

/-! A coarse equation in the starting value and first two bases suffices to determine the new equation. -/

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
variable {a q r x y p : ℕ → ℕ}  {d k m n : ℕ} {X Y : U u}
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
variable {f g : ℕ → Form}
open SigmaStateRules (onForm defined_over count cost many asState add_errors entries_eq margin)

theorem identified (l : Tendsto N u atTop)
    (s : ∀ᶠ i in u,Chain (N i) 3 (A i) (T i)) (b : Broad u N (start T A 0))
    (n : ∀ j≤2,narrow u N A T j)
    (k : Small u N plain c) {p : ℕ → SigmaStateRules.Form} (a : Known u N c p)
    (e : ∀ᶠ i in u,onForm d (p i) (A i 0) (T i 0) (T i 1)) :
    ∃ f : ℕ → Form,Known u N c f ∧ ∀ᶠ i in u,good (f i) (A i 0) (T i 0) (T i 1) := by
  obtain ⟨P,Q,g⟩ := SigmaPlace.window l ((SigmaRecover.district s n l).mono
    fun _ y => SigmaBranch.first y) b
  have j := defined_over g k a (n 0 (by decide)).1 (n 0 (by decide)).2 (n 1 (by decide)).2 e
  exact improve l s b n k j

#print axioms identified
end
end SigmaSurfaceDegree
