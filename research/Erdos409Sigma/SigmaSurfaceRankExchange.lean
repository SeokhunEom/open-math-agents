import SigmaSurfaceRankBound

/-! Any independent pair on the same surface has the same algebraic closure. -/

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

lemma exchange {x y : Bool → U u}
    (g : AlgebraicIndependent F y) (h : ∀ i,y i ∈ (adjoin F (Set.range x)).acl) :
    (adjoin F (Set.range y)).acl = (adjoin F (Set.range x)).acl := by
  have p : dSpan F (Set.range y) ≤ dSpan F (Set.range x) := by
    apply dSpan_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  have w : dSpan F (Set.range y) = dSpan F (Set.range x) := by
    simp only [dSpan,←Set.range_comp] at p ⊢
    have := Module.Finite.span_of_finite (U u) (Set.finite_range (D F (U u) ∘ x))
    apply Submodule.eq_of_le_of_finrank_le p
    rw [finrank_span_eq_card (ai_iff_li_differential.mp g)]
    exact finrank_range_le_card _
  ext z
  rw [←mem_dSpan,w,mem_dSpan]

lemma restrict_pair {x : Bool → U u} (h : F ≤ constants l)
    (g : AlgebraicIndependent (constants l) x) : AlgebraicIndependent F x := by
  let B := (constants l).toIntermediateField (K:=F) (fun t => h t.2)
  have a : AlgebraicIndependent B x := g
  exact a.restrictScalars (algebraMap F B).injective

#print axioms exchange
#print axioms restrict_pair
end
end SigmaSurfaceRank
