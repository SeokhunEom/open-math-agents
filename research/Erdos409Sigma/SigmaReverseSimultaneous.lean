import SigmaReverseSingle

/-! For one state equation, both directions of prediction at every required position can be labelled together. -/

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

theorem simultaneous (l : Tendsto N u atTop)
    (s : ∀ᶠ i in u,Chain (N i) (m+3) (A i) (T i)) (b : Broad u N (start T A 0))
    (n : ∀ j ≤ m+2,narrow u N A T j)
    (k : Small u N plain c)
    (a : IsAlgebraic (firstTwo (scalars l c) (atIndex A 0) (atIndex T 0))
      (variableAt u (atIndex T 1))) :
    ∃ (d : ℕ) (p : ℕ → Plan m),Known u N c p ∧
      ∀ᶠ i in u,works d (record m (A i) (T i)) (p i) := by
  choose e f w y using single l s b n k a
  let p := fun i j => f j i
  have g : Known u N c p := SigmaLabels.tuple w
  refine ⟨univ.sup e,p,g,?_⟩
  filter_upwards [eventually_all.mpr y] with i t
  refine ⟨_,at_most_two l s b n k a,?_⟩
  exact fun j => atStep_mono (le_sup (mem_univ j)) (t j)

theorem fixed (l : Tendsto N u atTop)
    (s : ∀ᶠ i in u,Chain (N i) (m+3) (A i) (T i)) (b : Broad u N (start T A 0))
    (n : ∀ j ≤ m+2,narrow u N A T j)
    (k : Small u N plain c) {p : ℕ → SigmaStateRules.Form} (a : Known u N c p)
    (e : ∀ᶠ i in u,onForm d (p i) (A i 0) (T i 0) (T i 1)) :
    ∃ (d : ℕ) (p : ℕ → Plan m),Known u N c p ∧
      ∀ᶠ i in u,works d (record m (A i) (T i)) (p i) := by
  have t : ∀ᶠ i in u,Chain (N i) 3 (A i) (T i) :=
    s.mono fun _ w => ⟨fun j _ => w.1 j (by omega),fun j _ => w.2 j (by omega)⟩
  have y : ∀ j≤2,narrow u N A T j := fun j _ => n j (by omega)
  obtain ⟨P,Q,g⟩ := window l ((SigmaRecover.district t y l).mono fun _ r => SigmaBranch.first r) b
  exact simultaneous l s b n k (defined_over g k a (y 0 (by decide)).1 (y 0 (by decide)).2
    (y 1 (by decide)).2 e)

#print axioms simultaneous
#print axioms fixed
end
end SigmaReverse
