import SigmaWideLog
import SigmaWideChange
import SigmaWideBounds

/-! A scale factor exists at every position. It is computed from three consecutive bases. -/

namespace SigmaWide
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
open SigmaPlace (region Window)
open SigmaSharp (belongs)
open SigmaBand (cap margin slack)
open SigmaGenericPair (pair)
open SigmaTables (Partial bounded)
variable {P Q : Partial l} {v w : ℤ}
variable (t : Track d e u N) (v : ℤ)

lemma Track.segment (l : Tendsto N u atTop) :
    ∃ D E : Partial l,SigmaBand.Segment (t.A v) (t.Q v) (t.Q (v+1)) (t.A (v+1))
      (t.Q (v+2)) (t.A (v+2)) D E := by
  obtain ⟨D,E,f⟩ := t.window v l
  obtain ⟨_,_,g⟩ := t.window (v+1) l
  rw [show v+1+1=v+2 by omega] at g
  exact ⟨D,E,f,g.step,t.inside v l (v+2) false⟩

def Track.left (l : Tendsto N u atTop) := (t.segment v l).choose
def Track.right (l : Tendsto N u atTop) := (t.segment v l).choose_spec.choose

lemma Track.charts (l : Tendsto N u atTop) :
    SigmaBand.Segment (t.A v) (t.Q v) (t.Q (v+1)) (t.A (v+1))
      (t.Q (v+2)) (t.A (v+2)) (t.left v l) (t.right v l) :=
  (t.segment v l).choose_spec.choose_spec

def Track.factor (l : Tendsto N u atTop) :=
  SigmaSharp.factor (t.left v l) (t.right v l) (t.Q (v+1)) (t.A (v+1)) (t.Q (v+2))

lemma Track.nonzero (l : Tendsto N u atTop) : t.factor v l≠0 :=
  (t.charts v l).nonzero (t.independent (v+1) l)

lemma Track.short (l : Tendsto N u atTop) :
    SigmaBand.narrowAt u N (SigmaWide.width d e) (t.factor v l) := by
  have b := (t.margins (v+1) l).1
  rw [show v+1+1=v+2 by omega] at b
  exact (t.charts v l).height_bound (room t.width).1 (t.margins v l).1 b (t.nonzero v l)

#print axioms Track.segment
#print axioms Track.charts
#print axioms Track.nonzero
#print axioms Track.short
end
end SigmaWide
