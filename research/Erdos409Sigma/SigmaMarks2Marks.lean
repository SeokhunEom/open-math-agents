import SigmaMarks2SmallBase
import SigmaMarks2Eliminate

/-! A dependent pair admits arbitrarily cheap plane markers. An independent pair is robust under one fixed label cost. -/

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

lemma not_short (w : ¬Small u N plain q) : ∃ k,¬Short k u N q := by
  by_contra! e
  apply w
  intro k
  obtain ⟨V,f,h⟩ := e k
  exact ⟨fun n _ => V n,f.mono fun _ x _ => x,h⟩

lemma Track.marked (l : Tendsto N u atTop) (w : ¬t.pure l v) (k : ℕ) :
    SigmaCofactor.Marked u N (t.Q v) (t.A v) k := by
  have p : ¬SigmaCofactor.Away u N (t.Q v) (t.A v) k :=
    fun h => w (SigmaTables.original (SigmaCofactor.flipped (SigmaCofactor.generic l h)))
  unfold SigmaCofactor.Away at p
  push Not at p
  obtain ⟨n,D,h,m,f⟩ := p
  exact ⟨n,D,h,m,f⟩

lemma Track.pure.label (w : t.pure l v) :
    ∃ k,SigmaLookup.Generic l k (pair u (t.A v) (t.Q v)) := by
  obtain ⟨k,g⟩ := SigmaShortRank.generic l (pair u (t.A v) (t.Q v))
  exact ⟨k,g _ (fun i => SigmaSharp.source_mem l _ _ i) (SigmaTripleStep.base_full w (t.step v))⟩

lemma Track.pure.fresh (w : t.pure l v) : ¬Small u N plain (t.Q (v+1)) := by
  have d : Limited u N (suffix t.A v) (suffix t.Q v) 1 := by
    simpa only [Limited,indexed,Nat.cast_one] using! t.cap (v+1)
  have h (A : ℤ → ℕ → ℕ) : atIndex (suffix A v) 0=A v := by funext i;simp [atIndex,suffix]
  have x : AlgebraicIndependent (constants l) (pair u (atIndex (suffix t.A v) 0)
      (atIndex (suffix t.Q v) 0)) := by rw [h,h];exact w
  have e := SigmaTripleStep.fresh (t.run v 2) (t.pairs v) (t.limited v) d x
  rwa [show atIndex (suffix t.Q v) 1=t.Q (v+1) by funext i;simp [atIndex,suffix]] at e

#print axioms not_short
#print axioms Track.marked
#print axioms Track.pure.label
#print axioms Track.pure.fresh
end
end SigmaTrack3
