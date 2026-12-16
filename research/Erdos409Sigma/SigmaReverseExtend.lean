import SigmaBothPlacesEquations
import SigmaBothPlacesCongruences

/-! Comparing the label field and the table field at the same pair. -/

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

lemma lower [Fintype I] (h : F≤constants l) (s : LinearIndependent (constants l) v) :
    LinearIndependent F v := by
  let B := (constants l).toIntermediateField (K:=F) (fun x => h x.2)
  have w : LinearIndependent B v := s
  exact w.restrict_scalars (show Function.Injective (fun r : F => r • (1:B)) by
    simpa [Algebra.smul_def] using (algebraMap F B).injective)

lemma widen (h : F≤constants l) (v : X ∈ (firstTwo F a q).acl) :
    X ∈ belongs l a q := by
  let B := (constants l).toIntermediateField (K:=F) (fun x => h x.2)
  let G := firstTwo F a q
  let H := adjoin B ({variableAt u a,variableAt u q} : Set (U u))
  have m : G ≤ H.restrictScalars F := by
    apply adjoin_le_iff.mpr
    intro x e
    exact subset_adjoin B _ e
  let f : G →+* H := (inclusion m).toRingHom
  let e : Algebra G H := f.toAlgebra
  have t : IsScalarTower G H (U u) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have r : IsAlgebraic H X := (mem_acl.mp v).tower_top H
  unfold belongs SigmaTables.Surface
  rw [SigmaTwoPartials.range]
  exact mem_acl.mpr r

#print axioms lower
#print axioms widen
end
end SigmaReverse
