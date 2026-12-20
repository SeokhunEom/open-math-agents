import SigmaTrack3Types

/-! A dependent generating family can be shortened without changing its relative algebraic closure. -/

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

def Spans (F : Subfield (U u)) (S : Set (U u)) (z : T → U u) :=
  ∀ x∈S, x∈(adjoin F (Set.range z)).acl

variable {F H : Subfield (U u)}

lemma reduce [Fintype T] (s : Spans F S z) (h : ¬AlgebraicIndependent F z) :
    ∃ (J : Type) (_ : Fintype J) (w : J → U u),Fintype.card J<Fintype.card T ∧
      Spans F S w := by
  let y := D F (U u) ∘ z
  obtain ⟨J,p,a,e,b⟩ := exists_linearIndependent' (U u) y
  let f := Fintype.ofInjective p a
  refine ⟨J,f,z ∘ p,?_,?_⟩
  · by_contra! k
    apply h
    apply ai_iff_li_differential.mpr
    apply linearIndependent_iff_card_le_finrank_span.mpr
    change Fintype.card T ≤ finrank (U u) (Submodule.span (U u) (Set.range y))
    rw [←e,finrank_span_eq_card b]
    exact k
  have E : dSpan F (Set.range (z ∘ p))=dSpan F (Set.range z) := by
    simp only [dSpan,←Set.range_comp]
    exact e
  intro x m
  rw [←mem_dSpan,E,mem_dSpan]
  exact s x m

lemma Spans.extend (g : F ≤ H) (s : Spans F S z) : Spans H S z := by
  intro x m
  let B := H.toIntermediateField (K:=F) (fun t => g t.2)
  let V := adjoin B (Set.range z)
  let G := adjoin F (Set.range z)
  have h : G ≤ V.restrictScalars F := by
    apply adjoin_le_iff.mpr
    intro y e
    exact subset_adjoin B _ e
  let f : G →+* V := (inclusion h).toRingHom
  let _ : Algebra G V := f.toAlgebra
  let _ : IsScalarTower G V (U u) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have c : IsAlgebraic V x := (mem_acl.mp (s x m)).tower_top V
  exact mem_acl.mpr c

#print axioms reduce
#print axioms Spans.extend
end
end SigmaShortRank
