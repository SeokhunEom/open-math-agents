import SigmaSurfaceRankSpanning

/-! The short algebraic observations on a broad surface span at most nineteen dimensions. -/

namespace SigmaSurfaceRank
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

def observations (l : Tendsto N u atTop) (a q : ℕ → ℕ) : Set (U u) :=
  {w | w∈belongs l a q ∧ ∃ x : ℕ → ℕ,near u N x ∧ variableAt u x=w}

theorem bound (l : Tendsto N u atTop) (s : ∀ᶠ i in u,Chain (N i) 3 (A i) (T i))
    (d : Broad u N (start T A 0)) (n : ∀ j≤2,narrow u N A T j) :
    ∃ W : Finset (U u),W.card ≤ 19 ∧
      (∀ z∈W,z∈observations l (atIndex A 0) (atIndex T 0)) ∧
      observations l (atIndex A 0) (atIndex T 0) ⊆ Submodule.span (constants l) (W : Set (U u)) := by
  have g := room l s d n
  have a := SigmaSharp.independent l s d (j:=0) (by decide) (n 0 (by decide))
  refine spanning (x:=pair u (atIndex A 0) (atIndex T 0)) a ?_ ?_ ?_
  · refine ⟨one_mem _,fun _ => 1,?_,?_⟩
    · filter_upwards [l.eventually (eventually_ge_atTop 1)] with i h
      simpa using one_le_pow₀ h (n:=10)
    simp [variableAt,liftQ]
    rfl
  · intro i
    refine ⟨SigmaSharp.source_mem _ _ _ i,?_⟩
    cases i
    · exact ⟨_,g.2.1,rfl⟩
    exact ⟨_,g.1,rfl⟩
  intro f h e
  choose y w v using fun i => (h i).2
  obtain ⟨j,c⟩ := e
  have b := nineteen (L:=y) g a (fun i => (v i).symm ▸ (h i).1) w ((v j).trans c)
  rwa [show (fun i => variableAt u (y i))=f from funext v] at b

#print axioms bound
end
end SigmaSurfaceRank
