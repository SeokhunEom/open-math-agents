import SigmaReverseCover

/-! A fixed degree bound for the state equation gives uniform bounds on the number and degrees of the plans. -/

namespace SigmaReverse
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
open SigmaProjection (Slopes tuple)
open SigmaSurfaceDegree (array layers Index)
variable {k₀ : Fin 18} {j₀ : Bool}
open SigmaFrame (firstTwo three)
open SigmaCofactor (shift forward)
open SigmaLabels (Known scalars le_tables)
variable {F : Subfield (U u)} {j : ℕ}
open SigmaStateRules (onForm defined_over count cost many asState add_errors entries_eq margin)
open SigmaPlace (Window window liftFamily)
open SigmaSurfaceDegree (Tile)
open SigmaSurfaceRank (propagation restrict_pair)
variable {G H : IntermediateField F (U u)} {v : I → U u}

open SigmaMenus (uniform)

theorem equations (m k : ℕ) :
    ∃ d : ℕ,0<d ∧ ∀ᶠ N : ℕ in atTop,∀ p : SigmaStateRules.Form,∃ (E : Finset (ℕ × ℕ)) (V : Finset (Plan m)),
      E.card^(d+1) ≤ N^d ∧ V.card ≤ d ∧
      ∀ a q,Chain N (m+3) a q → (∀ j ≤ m+2,a j^9 ≤ N^10 ∧ q j^9 ≤ N^10) →
        onForm k p (a 0) (q 0) (q 1) →
        (q 0,a 0)∈E ∨ ∃ F∈V,works d (record m a q) F := by
  obtain ⟨d,p,h⟩ := uniform (occurs m k) (coverage m k)
  refine ⟨d,p,?_⟩
  filter_upwards [h] with N n
  intro P
  obtain ⟨E,V,e,v,c⟩ := n P
  refine ⟨E,V,e,v,?_⟩
  intro a q s l h
  rcases c _ ⟨a,q,s,l,h,rfl⟩ with t|⟨F,t,_,r,z⟩
  · exact Or.inl t
  exact Or.inr ⟨F,t,works_mono r z⟩

#print axioms equations
end
end SigmaReverse
