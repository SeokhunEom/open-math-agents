import SigmaSurfaceRankSpace

/-! The covering flat can be chosen over the label field. -/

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
open SigmaFrame (firstTwo three)
open SigmaCofactor (shift forward)
open SigmaLabels (Known scalars le_tables)
variable {F : Subfield (U u)} {j : ℕ}

theorem specialize [Fintype I] [Nonempty I] {v : ℕ → I → ℕ}
    (k : Small u N plain c) (w : AlgebraicIndependent (constants l) (pair u a q))
    (h : ∀ i,variableAt u (fun n => v n i) ∈ (firstTwo (scalars l c) a q).acl)
    (m : ∀ i,variableAt u (fun n => v n i) ∈ observations l a q)
    (e : ∃ W : Finset (U u),W.card ≤ 19 ∧ (∀ z∈W,z∈observations l a q) ∧
      observations l a q ⊆ Submodule.span (constants l) (W : Set (U u))) :
    ∃ V : ℕ → Flat I,Known u N c V ∧
      ∀ᶠ n in u,finrank ℚ (V n) ≤ 19 ∧ (fun i => (v n i:ℚ)) ∈ V n := by
  obtain ⟨W,r,_,p⟩ := e
  let y := fun i => variableAt u (fun n => v n i)
  have b {K : Type} [Fintype K] (g : K → I)
      (t : LinearIndependent (scalars l c) (y ∘ g)) : Fintype.card K ≤ 19 :=
    size r (fun i => p (m (g i)))
      (SigmaSurfaceDegree.descend_columns k w (fun i => h (g i)) t)
  obtain ⟨g,B,d⟩ := generate (F:=scalars l c) (v:=y) b
  have f : Known u N c (readback B) :=
    SigmaLabels.tuple fun i => SigmaLabels.tuple fun j => (B i j).property.2
  refine ⟨_,f.map space,?_⟩
  have j := eventually_all.mpr (fun i => mk_eq_mk.mp ((readback_eval B g v i).trans (d i)))
  filter_upwards [j] with n a
  exact ⟨dimension _,in_space (g:=g) a⟩

#print axioms specialize
end
end SigmaSurfaceRank
