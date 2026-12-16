import SigmaReverseSimultaneous

/-! Pass from the label field to a constant number of plans outside a short list of pairs. -/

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

open SigmaMenus (Covers menus)

def occurs (m d N : ℕ) (p : SigmaStateRules.Form) (t : Sample m) := ∃ a q,Chain N (m+3) a q ∧
  (∀ j ≤ m+2,a j^9 ≤ N^10 ∧ q j^9 ≤ N^10) ∧ onForm d p (a 0) (q 0) (q 1) ∧
  record m a q = t

lemma coverage (m d : ℕ) (B : ℕ → SigmaStateRules.Form) :
    Covers (fun n => occurs m d n (B n)) Prod.fst works := by
  apply menus
  intro u N g l d₀ t
  choose! A Q s b j e using fun i (p : occurs m d (N i) (B (N i)) (g i)) => p
  have w : Broad u N (start Q A 0) := by
    intro h E p
    filter_upwards [d₀ h E p,t] with i r v
    exact fun y => r (by rw [Function.comp_apply,←e i v];exact y)
  have n : ∀ j ≤ m+2,narrow u N A Q j := by
    intro j hj
    exact ⟨t.mono fun i v => ⟨((s i v).1 j (by omega)).1.pos,(b i v j hj).1⟩,
      t.mono fun i v => ⟨((s i v).1 j (by omega)).2.1.pos,(b i v j hj).2⟩⟩
  have k : Small u N plain plain := table u N plain (fun _ _ => ())
  have y : SigmaLabels.Known u N plain (B ∘ N) := ⟨fun n _ => B n,.of_forall fun _ => rfl⟩
  obtain ⟨d,f,c,r⟩ := fixed l (t.mono fun i v => s i v) w n k y
    (d:=d) (t.mono fun i v => j i v)
  refine ⟨d,f,c,?_⟩
  filter_upwards [r,t] with i a v
  rw [←e i v]
  exact a

#print axioms coverage
end
end SigmaReverse
