import SigmaTrack3Rank

/-! An independent successive triple gives a simultaneous recurrence and extension through the origin. -/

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
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
open SigmaTripleStep (space chart Free Independent Cap Limited)
open SigmaJac3 (triple)
open SigmaTables (coords)
open SigmaThreeMin (Step)
variable {v w : ℤ}
open SigmaPlace (prime_nz place table_mem)
open SigmaTables (ringAt)
variable {t : Track u N} (g : t.Full l) (v : ℤ)

lemma Track.Full.space (g : t.Full l) :
    ∃ W : Submodule (constants l) (U u),FiniteDimensional (constants l) W ∧
      ∀ i,variableAt u (t.A i)∈W ∧ variableAt u (t.Q i)∈W := by
  obtain ⟨k,e₀⟩ := g.robust
  let y := fun j => variableAt u (pick t j)
  let W := Submodule.span (constants l) (Set.range y)
  refine ⟨W,?_,fun i => ⟨Submodule.subset_span ⟨(i,true),rfl⟩,
    Submodule.subset_span ⟨(i,false),rfl⟩⟩⟩
  obtain ⟨κ,p,_,s,h⟩ := exists_linearIndependent' (constants l) y
  have : Finite κ := by
    by_contra! bad
    let f : Fin (rankLimit k) → κ := fun i => Infinite.natEmbedding κ i.val
    have inj : Function.Injective f := (Infinite.natEmbedding κ).injective.comp Fin.val_injective
    exact t.dependent e₀ (p ∘ f) (h.comp _ inj)
  unfold W
  rw [←s]
  exact Module.Finite.span_of_finite _ (Set.finite_range _)

theorem Track.Full.structured (g : t.Full l) :
    SigmaMatch3.Structured (g.path) := by
  obtain ⟨W,h,k⟩ := g.space
  refine ⟨⟨Module.finrank (constants l) W,?_⟩,g.types⟩
  intro m
  exact ⟨-(m:ℤ),by omega,W,h,le_rfl,SigmaMatch3.hull_le fun i _ _ => k i⟩

theorem Track.Full.forward (g : t.Full l) :
    ∃ m : ℕ,∃ c : Fin (m+1) → constants l,∀ i : ℕ,SigmaMatch3.Both c (g.path) i :=
  (g.structured).forward

theorem Track.Full.extend (g : t.Full l) {c : Fin (k+1) → constants l}
    (h : ∀ i : ℤ,i<0 → SigmaMatch3.Both c g.path i) : SigmaMatch3.Both c g.path 0 :=
  g.structured.extend h

#print axioms Track.Full.space
#print axioms Track.Full.structured
#print axioms Track.Full.forward
#print axioms Track.Full.extend
end
end SigmaTrack3
