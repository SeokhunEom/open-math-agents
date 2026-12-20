import SigmaFourthCapRank

/-! A single finite-dimensional space over the constants contains all coordinates of the two-sided word. -/

namespace SigmaFourthCap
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
open SigmaCorrespondence (Triple)
open SigmaWidePath (Tables suffix indexed select)
open SigmaStateRules (input Form onForm)
open SigmaConvert (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
variable {p : ℕ → Form}
open SigmaCapacity (Window level)
open SigmaSharp (belongs)
open SigmaBand (cap margin slack)
open SigmaGenericPair (pair)
open SigmaTables (Partial bounded)
variable {P Q : Partial l} {v w : ℤ}
variable (t : Track d e u N) (v : ℤ)
open SigmaLocalization (fractions)
open SigmaPlace (place)
open SigmaTables (ringAt)
open SigmaControlled (Route)

lemma Track.space (l : Tendsto N u atTop) :
    ∃ W : Submodule (constants l) (U u),FiniteDimensional (constants l) W ∧
      ∀ i,variableAt u (t.A i)∈W ∧ variableAt u (t.Q i)∈W := by
  let y := fun j => variableAt u (pick t j)
  let W := Submodule.span (constants l) (Set.range y)
  refine ⟨W,?_,fun i => ⟨Submodule.subset_span ⟨(i,true),rfl⟩,
    Submodule.subset_span ⟨(i,false),rfl⟩⟩⟩
  obtain ⟨κ,p,_,s,h⟩ := exists_linearIndependent' (constants l) y
  have : Finite κ := by
    by_contra! k
    let f : Fin (rankLimit e) → κ := fun i => Infinite.natEmbedding κ i.val
    have inj : Function.Injective f := (Infinite.natEmbedding κ).injective.comp Fin.val_injective
    exact t.dependent l (p ∘ f) (h.comp _ inj)
  unfold W
  rw [←s]
  exact Module.Finite.span_of_finite _ (Set.finite_range _)

#print axioms Track.space
end
end SigmaFourthCap
