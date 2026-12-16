import SigmaSurfaceRankPropagation

/-! Select at most nineteen entries spanning the entire string. -/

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

lemma size [Fintype I] {v : I → U u} {W : Finset (U u)}
    (e : W.card ≤ 19) (b : ∀ i,v i∈Submodule.span (constants l) (W : Set (U u)))
    (t : LinearIndependent (constants l) v) : Fintype.card I ≤ 19 := by
  let V := Submodule.span (constants l) (W : Set (U u))
  have : FiniteDimensional (constants l) V :=
    FiniteDimensional.span_of_finite _ (Finset.finite_toSet W)
  let y : I → V := fun i => ⟨v i,b i⟩
  have j : LinearIndependent (constants l) y := LinearIndependent.of_comp V.subtype t
  refine j.fintype_card_le_finrank.trans ?_
  have h := finrank_range_le_card (R:=constants l) (fun r : W => (r.val : U u))
  rw [show Set.range (fun r : W => (r.val : U u))=(W : Set (U u)) from
    Subtype.range_val (s:=(W : Set (U u)))] at h
  simpa [V,Set.finrank] using (h.trans (show Fintype.card W ≤ 19 by simpa))

lemma generate [Fintype I] [Nonempty I] {v : I → U u}
    (t : ∀ {J : Type} [Fintype J] (g : J → I),LinearIndependent F (v ∘ g) → Fintype.card J ≤ 19) :
    ∃ (g : Fin 19 → I) (B : I → Fin 19 → F),∀ i,∑ j,B i j • v (g j)=v i := by
  obtain ⟨κ,p,a,e,b⟩ := exists_linearIndependent' F v
  let : Fintype κ := Fintype.ofInjective p a
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le (α:=κ) (β:=Fin 19)
    (by simpa using t p b)
  let g := Function.extend r p (fun _ => Classical.arbitrary I)
  have h : Submodule.span F (Set.range v) ≤ Submodule.span F (Set.range (v ∘ g)) := by
    rw [←e]
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨r j,congrArg v (congrFun (Function.extend_comp r.injective p _) j)⟩
  have c (i : I) := (Submodule.mem_span_range_iff_exists_fun F).mp
    (h (Submodule.subset_span (Set.mem_range_self i (f:=v))))
  choose B k using c
  exact ⟨g,B,k⟩

#print axioms size
#print axioms generate
end
end SigmaSurfaceRank
