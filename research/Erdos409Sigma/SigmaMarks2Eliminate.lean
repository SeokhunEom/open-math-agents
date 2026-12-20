import SigmaMarks2Graph

/-! An independent pair cannot lie anywhere on a rigid path with a short enough label. -/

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
open SigmaRigidPaths (Seen Matches OnAny charts)
open SigmaTurning (Frame total)
open Polynomial
variable {L : ℕ → Finset (ℕ → Frame)} {Z : ℕ → ℕ → Frame}
variable {X Y' : ℕ → ℕ} {J₀ : Type} {c : ℕ → J₀}

lemma graph_alternative (p : Matches n k (Z m) X Y') (h : j ≤ k) :
    ((charts (Z m) j).2.natDegree < 4 ∧
      (charts (Z m) j).2.eval (X j:ℚ)=(Y' j:ℚ)) ∨
    ((charts (Z m) j).1.natDegree < 4 ∧
      (charts (Z m) j).1.eval (Y' j:ℚ)=(X j:ℚ)) := by
  have b := p.2.1.nonlinear j h
  obtain ⟨r,s⟩ := b.record (p.1.fits j h)
  change (charts (Z m) j).1.eval _=_ at r
  change (charts (Z m) j).2.eval _=_ at s
  rcases (show SigmaTurning.Model (charts (Z m) j) from b.model) with ⟨e,t⟩|⟨e,t⟩
  · rw [e,eval_X] at r
    left
    exact ⟨by omega,by rw [←r];exact s⟩
  rw [e,eval_X] at s
  right
  exact ⟨by omega,by rw [←s];exact r⟩

lemma eliminate {h : ℕ}
    (p : ∀ᶠ i in u,Matches (N i) k (Z i) (T i) (A i))
    (m : SigmaLookup.Short h u N Z) (v : j ≤ k)
    (g : SigmaLookup.Generic l h (pair u (atIndex A j) (atIndex T j))) : False := by
  have t := p.mono fun i b => graph_alternative (Z:=Z) (m:=i) b v
  rcases Ultrafilter.eventually_or.mp t with b|b
  · exact on_graph l (q:=atIndex T j) (a:=atIndex A j) Z (fun z => (charts z j).2)
      (b.mono fun _ e => e.1) (b.mono fun _ e => e.2) (SigmaCofactor.flipped g Z m)
  exact on_graph l (q:=atIndex A j) (a:=atIndex T j) Z (fun z => (charts z j).1)
    (b.mono fun _ e => e.1) (b.mono fun _ e => e.2) (g Z m)

#print axioms graph_alternative
#print axioms eliminate
end
end SigmaTrack3
