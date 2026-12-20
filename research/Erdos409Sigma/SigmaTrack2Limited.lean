import SigmaTrack2Coordinates

/-! Add an arbitrary linear constraint to both sides of the triangular box criterion. -/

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

lemma limited_mem {B : ℕ → ℕ} (W : Submodule (constants l) (U u)) (p : k≠0)
    (b : ∀ᶠ i in u,B i≤N i^5) :
    SigmaControlled.Limited (constants l) (fun x => Low u B x ∧ x∈W)
      (fun x => Fit u B (width k N) x ∧ x∈W) := by
  intro I h
  obtain ⟨d,c,t⟩ := SigmaPackBox.limited l p b I
  refine ⟨d,c,?_⟩
  intro f s v a b g e
  apply t f s v a (fun j i => (b j i).1) (fun j i u => (g j i u).1)
  intro j x
  apply e j
  have s₀ : Submodule.span (constants l) (Set.range s) ≤ W.comap (f j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (b i j).2
  exact ⟨x,s₀ (a j)⟩

#print axioms limited_mem
end
end SigmaTrack3
