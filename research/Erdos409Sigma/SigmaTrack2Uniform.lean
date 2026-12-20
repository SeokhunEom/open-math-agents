import SigmaTrack2Span
import SigmaTrack2Limited

/-! One fixed positive root width works for every integer offset of this track. -/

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

def Track.Rigid (t : Track u N) (l : Tendsto N u atTop) (k : ℕ) :=
  ∀ (v : ℤ) (f g h : U u), h∈constants l → f∈t.hull l → g∈t.hull l →
    SigmaStack.Test (t.A v) (t.Q v) t.box (width k N) f g h → h=1

theorem Track.Plane.rigid (g : t.Plane l) : ∃ k : ℕ,t.Rigid l (k+1) := by
  by_contra e
  unfold Track.Rigid at e
  push Not at e
  choose j x y h m a b c d using e
  have := g.finite
  exact SigmaStack.diagonal (b:=fun i => t.A (j i+1)) (c:=fun i => t.A (j i+1+1))
    (V:=pair u (t.A 0) (t.Q 0)) g.contain (fun i => (t.mem l (j i)).1)
    (fun i => (t.mem l (j i)).2) (fun i => g.free (j i))
    (fun i => (t.mem l (j i+1)).2) (fun i => (t.mem l (j i+1+1)).2)
    (fun i => t.step (j i)) (fun i => t.step (j i+1))
    (fun i => (t.single (j i+1+1)).mono fun _ s => s.2.2.2.2.2)
    (fun i => t.cap (j i+1)) (fun i => t.many (j i)) (t.bound_box l)
    (fun i => (t.boxed (j i) l).mono fun _ s => s.2.2)
    (fun i => SigmaTables.plain_le l plain (m i)) a b c d

#print axioms Track.Plane.rigid
end
end SigmaTrack3
