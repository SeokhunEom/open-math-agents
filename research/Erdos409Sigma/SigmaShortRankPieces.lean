import SigmaShortRankBound

/-! A bounded piece of a finite presentation has finite rank without a genericity assumption. -/

namespace SigmaShortRank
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
open SigmaLinear hiding rational
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (constants plain)
open SigmaWidePath (Tables)
variable {I J T B : Type} {c : ℕ → J} {b : ℕ → B} {d k m r : ℕ}
variable {z : T → U u} {x : I → U u} {S : Set (U u)}

open SigmaOrbit (piece)
variable {H : ℕ → ℝ} {A : Set (U u)} {w : Bool → U u}

lemma finite_piece (f : A.Finite) (i : A ⊆ (constants l : Set (U u)) ∪ Set.range w)
    (h : ∀ᶠ i in u,H i≤ m*rate N i) :
    FiniteDimensional (constants l) (Submodule.span (constants l) (piece l H A)) := by
  have : FiniteDimensional (U u) (dSpan ℚ A) :=
    Module.Finite.span_of_finite _ (f.image _)
  obtain ⟨k,g⟩ := robust (l:=l) (S:=piece l H A) (z:=w)
    (fun _ hx => mem_acl.mpr (SigmaTables.within i hx.1))
  refine finite_span (W := dSpan ℚ A) g (Nat.succ_pos m)
    (fun _ hx => mem_dSpan.mpr hx.1) ?_ ?_
  · intro x hx
    refine mem_bddHeight.mpr ⟨(m:ℝ)+1,?_⟩
    filter_upwards [h,hx.2.2 1 zero_lt_one] with n b e
    linarith
  intro I _ x e
  exact SigmaOrbit.box l x (fun j => (e j).2.1)
    (fun j => (SigmaOrbit.boundedHeight_mono (H:=fun i => m*rate N i) h (e j).2).2)

#print axioms finite_piece
end
end SigmaShortRank
