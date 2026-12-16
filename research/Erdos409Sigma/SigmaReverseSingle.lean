import SigmaReverseTower
import SigmaReversePrograms

/-! Rational prediction in both directions away from exceptional indices. -/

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

lemma single (l : Tendsto N u atTop)
    (s : ∀ᶠ i in u,Chain (N i) (m+3) (A i) (T i)) (b : Broad u N (start T A 0))
    (n : ∀ j ≤ m+2,narrow u N A T j)
    (k : Small u N plain c)
    (a : IsAlgebraic (firstTwo (scalars l c) (atIndex A 0) (atIndex T 0))
      (variableAt u (atIndex T 1))) (j : Fin m) :
    ∃ (d : ℕ) (p : ℕ → Rule × Rule),Known u N c p ∧
      ∀ᶠ i in u,atStep d (j.val∉lost (scalars l c) A T 0 m) (segment (A i) (T i) j.val) (p i) := by
  obtain ⟨e,f,t,w⟩ := SigmaLabels.rule (down l s b n k a j.val j.isLt).1
  by_cases h : j.val∈lost (scalars l c) A T 0 m
  · refine ⟨e,_,t.pair t,?_⟩
    filter_upwards [w] with i y
    exact ⟨y,fun g => (g h).elim⟩
  have g : variableAt u (atIndex T j.val)∈field (scalars l c) A T (j.val+1) := by
    by_contra v
    exact h (mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _,j.isLt⟩,v⟩)
  obtain ⟨d,r,y,z⟩ := SigmaLabels.rule g
  refine ⟨max e d,_,t.pair y,?_⟩
  filter_upwards [w,z] with i s t
  exact ⟨⟨fits_mono (le_max_left _ _) s.1,s.2⟩,fun _ => ⟨fits_mono (le_max_right _ _) t.1,t.2⟩⟩

#print axioms single
end
end SigmaReverse
