import SigmaTrack2Charts
import SigmaTrack2Coordinates

/-! All prime coordinates lie in one finite-dimensional space inside the common surface. -/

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

def Track.hull (t : Track u N) (l : Tendsto N u atTop) :=
  Submodule.span (constants l) t.set

lemma Track.mem (t : Track u N) (l : Tendsto N u atTop) (i : ℤ) :
    variableAt u (t.A i)∈t.hull l ∧ variableAt u (t.Q i)∈t.hull l :=
  ⟨Submodule.subset_span ⟨(i,true),rfl⟩,Submodule.subset_span ⟨(i,false),rfl⟩⟩

lemma Track.Plane.sub (g : t.Plane l) : ∀ x∈t.set,x∈t.surface 0 l := by
  rintro _ ⟨w,rfl⟩
  change variableAt u (pick t w)∈t.surface 0 l
  by_cases h : w.2=true
  · rw [show pick t w=t.A w.1 by funext i;simp [pick,h]]
    exact g.inside 0 w.1 true
  rw [show pick t w=t.Q w.1 by funext i;simp [pick,h]]
  exact g.inside 0 w.1 false

lemma Track.Plane.contain (g : t.Plane l) : ∀ x∈t.hull l,x∈t.surface 0 l := by
  have w : t.hull l ≤ (t.surface 0 l).toSubalgebra.toSubmodule := Submodule.span_le.mpr fun _ h => g.sub _ h
  exact fun _ h => w h

lemma Track.Plane.finite (g : t.Plane l) :
    FiniteDimensional (constants l) (t.hull l) := by
  obtain ⟨k,e₀⟩ := SigmaShortRank.robust (z:=pair u (t.A 0) (t.Q 0)) (l:=l) (S:=t.set) g.sub
  let y := fun j => variableAt u (pick t j)
  obtain ⟨κ,p,_,s,h⟩ := exists_linearIndependent' (constants l) y
  have : Finite κ := by
    by_contra! bad
    let f : Fin (rankLimit k) → κ := fun i => Infinite.natEmbedding κ i.val
    have inj : Function.Injective f := (Infinite.natEmbedding κ).injective.comp Fin.val_injective
    exact t.dependent e₀ (p ∘ f) (h.comp _ inj)
  change FiniteDimensional (constants l) (Submodule.span (constants l) (Set.range y))
  rw [←s]
  exact Module.Finite.span_of_finite _ (Set.finite_range _)

#print axioms Track.mem
#print axioms Track.Plane.sub
#print axioms Track.Plane.contain
#print axioms Track.Plane.finite
end
end SigmaTrack3
