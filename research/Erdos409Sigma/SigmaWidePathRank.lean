import SigmaWidePathPath

/-! The rank-nineteen bound yields all hypotheses of recurrence and continuation. -/

namespace SigmaWidePath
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
open SigmaCorrespondence (Triple Path)
open SigmaBranch (Form inputAt)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
variable {p : ℕ → Form} {f : ℕ → Rule}
variable (t : Track u N) (v : ℤ)

lemma Track.near (v : ℤ) :
    SigmaSharp.near u N (t.A v) ∧ SigmaSharp.near u N (t.Q v) := by
  have a := t.cap v 0 (by decide)
  simpa only [narrow,indexed,Nat.cast_zero,add_zero] using a

lemma Track.space (l : Tendsto N u atTop) :
    ∃ W : Submodule (constants l) (U u),FiniteDimensional (constants l) W ∧
      finrank (constants l) W ≤ 19 ∧ ∀ w : ℤ,v ≤ w →
        SigmaCorrespondence.Inside (t.path l) W w := by
  have a := SigmaSurfaceRank.bound l (t.three v) (t.pairs v) (t.cap v)
  simp only [indexed,Nat.cast_zero,add_zero] at a
  obtain ⟨W,b,_,k⟩ := a
  refine ⟨_,FiniteDimensional.span_of_finite (constants l) W.finite_toSet,?_,?_⟩
  · exact (finrank_span_finset_le_card (R:=constants l) W).trans b
  intro w h
  have m (i : Bool) : SigmaGenericPair.pair u (t.A w) (t.Q w) i ∈ t.surface v l := by
    rw [←t.same v l w h]
    exact SigmaSharp.source_mem l _ _ _
  exact ⟨k ⟨m true,_,(t.near w).1,rfl⟩,k ⟨m false,_,(t.near w).2,rfl⟩⟩

theorem Track.structured (l : Tendsto N u atTop) :
    SigmaCorrespondence.Structured (t.path l) := by
  refine ⟨⟨19,?_⟩,t.types l⟩
  intro m
  obtain ⟨W,h,r,b⟩ := t.space (-(m:ℤ)) l
  exact ⟨-(m:ℤ),by omega,W,h,r,SigmaCorrespondence.hull_le fun i s _ => b i s⟩

#print axioms Track.near
#print axioms Track.space
#print axioms Track.structured
end
end SigmaWidePath
