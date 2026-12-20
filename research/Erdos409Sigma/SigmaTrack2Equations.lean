import SigmaTrack2Route

/-! A finite list of equations for consecutive triples gives both recurrence and continuation. -/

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

open SigmaCorrespondence (Triple)

def Track.Menu (t : Track u N) (l : Tendsto N u atTop) :=
  ∃ (m : ℕ) (w : Fin m → Triple (Tables l)),∀ i : ℤ,∃ j,w j ≠ 0 ∧
    MvPolynomial.aeval ![variableAt u (t.A i),variableAt u (t.Q i),variableAt u (t.Q (i+1))] (w j)=0

lemma Track.Plane.types (g : t.Plane l) (h : t.Menu l) : SigmaControlled.Types g.path := by
  obtain ⟨m,w,b⟩ := h
  exact SigmaControlledEncoding.types (B:=t.upper 0 l) (SigmaTables.plain_le l plain) w
    (fun i => g.free i) b (fun i => g.common i 0)

theorem Track.Plane.forward (g : t.Plane l) (h : t.Menu l) :
    ∃ m : ℕ,∃ c : Fin (m+1) → constants l,∀ i : ℕ,SigmaControlled.Both c g.path i :=
  (g.structured (g.types h)).forward

theorem Track.Plane.extend (g : t.Plane l) (h : t.Menu l)
    {c : Fin (k+1) → constants l}
    (v : ∀ i : ℤ,i<0 → SigmaControlled.Both c g.path i) : SigmaControlled.Both c g.path 0 :=
  (g.structured (g.types h)).extend v

#print axioms Track.Plane.types
#print axioms Track.Plane.forward
#print axioms Track.Plane.extend
end
end SigmaTrack3
