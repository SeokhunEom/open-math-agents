import SigmaReverseFields

/-! Each missing earlier base doubles the independent family along a descending tower. -/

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

def lost (F : Subfield (U u)) (A T : ℕ → ℕ → ℕ) (j m : ℕ) :=
  (Ico j m).filter fun i => variableAt u (atIndex T i)∉field F A T (i+1)

lemma grow (v : ∀ i < m,field F A T (i+1) ≤ field F A T i)
    (n : ∀ i < m,near u N (atIndex T i))
    (z : Rich l (field F A T m) a q 3) :
    ∀ j ≤ m, Rich l (field F A T j) a q (2^(lost F A T j m).card*3) := by
  intro j h
  induction h using Nat.decreasingInduction with
  | self => simpa [lost] using z
  | of_succ j h ih =>
    have e : Ico j m = insert j (Ico (j+1) m) := by
      ext i
      simp only [mem_insert,mem_Ico]
      omega
    by_cases t : variableAt u (atIndex T j)∉field F A T (j+1)
    · have b : (lost F A T j m).card=(lost F A T (j+1) m).card+1 := by
        simp [lost,e,filter_insert,t]
      rw [b,pow_succ',mul_assoc]
      exact ih.double (v j h) (input F A T j) t (n j h)
    have b : lost F A T j m=lost F A T (j+1) m := by
      simp only [lost,e,filter_insert,t,↓reduceIte]
    rw [b]
    exact ih.mono (v j h)

#print axioms grow
end
end SigmaReverse
