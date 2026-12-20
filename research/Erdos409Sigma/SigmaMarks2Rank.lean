import SigmaMarks2Forward

/-! A nonconstant function of a dependent pair determines the pair up to algebraic closure. -/

namespace SigmaTrack3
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
open SigmaTables (exps expansion witness)
open SigmaCoding3 (Quad)
open SigmaWidePath (Tables suffix indexed select)
open SigmaConvert3 (Idx State transform)
open SigmaGenericPair (pair)
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
open SigmaTripleStep (space chart Free Independent Cap Limited)
open SigmaJac3 (triple)
open SigmaTables (coords)
open SigmaThreeMin (Step)
variable {v w : ℤ}
open SigmaSharp (belongs)
open SigmaPackBox (Low Fit width controlled)
open SigmaTables (ringAt)
variable {t : Track u N} {W : Submodule (constants l) (U u)}
variable {x y s Y : U u} {i : ℤ}
open SigmaRigidPaths (Seen Matches OnAny charts)
open SigmaTurning (Frame total)
open Polynomial
variable {L : ℕ → Finset (ℕ → Frame)} {Z : ℕ → ℕ → Frame}
variable {X Y' : ℕ → ℕ} {J₀ : Type} {c : ℕ → J₀}

variable {F : Subfield (U u)} {j₀ : Bool → U u}

lemma below (a : ¬AlgebraicIndependent F j₀) :
    Module.finrank (U u) (dSpan F (Set.range j₀))≤1 := by
  by_contra! b
  apply a
  apply ai_iff_li_differential.mpr
  apply linearIndependent_iff_card_le_finrank_span.mpr
  rw [Fintype.card_bool]
  change 2 ≤ finrank (U u) (Submodule.span (U u) (Set.range (D F (U u) ∘ j₀)))
  rw [Set.range_comp]
  exact b

lemma pin (a : ¬AlgebraicIndependent F j₀)
    (h : Transcendental F x) (m : x∈(adjoin F (Set.range j₀)).acl) :
    (adjoin F (Set.range j₀)).acl=(adjoin F {x}).acl := by
  have g : AlgebraicIndependent F (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr h
  have j : Set.range (fun _ : Unit => x)=({x} : Set (U u)) := Set.range_const
  rw [←j]
  have t : dSpan F (Set.range (fun _ : Unit => x)) ≤ dSpan F (Set.range j₀) := by
    apply dSpan_le_iff.mpr
    rintro _ ⟨_,rfl⟩
    exact m
  have e : dSpan F (Set.range (fun _ : Unit => x)) = dSpan F (Set.range j₀) := by
    simp only [dSpan,←Set.range_comp] at t ⊢
    have := Module.Finite.span_of_finite (U u) (Set.finite_range (D F (U u) ∘ j₀))
    apply Submodule.eq_of_le_of_finrank_le t
    rw [finrank_span_eq_card (ai_iff_li_differential.mp g),Fintype.card_unit]
    rw [Set.range_comp]
    exact below a
  ext z
  rw [←mem_dSpan,←e,mem_dSpan]

#print axioms below
#print axioms pin
end
end SigmaTrack3
