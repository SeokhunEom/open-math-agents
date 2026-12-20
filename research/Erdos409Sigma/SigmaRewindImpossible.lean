import SigmaRewindTwo
import SigmaRewindOrigin
import SigmaRewindTranslate

/-! The first failure would send three earlier independent coordinates into the algebraic closure of two. -/

namespace SigmaRewind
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
open SigmaWidePath (Tables suffix)
open SigmaRecurrence (atStep Follows companion block)
open SigmaTrack (read read_iff atZ Interior word word_suffix size tail failure)
open SigmaCorrespondence (Linear)
open SigmaTrack3 (Track)
open SigmaTripleStep (Cap)
open SigmaGenericPair (pair)
variable {d e m n j k : ℕ} {M p b q a r : ℕ → ℕ} {A Q : ℕ → ℕ → ℕ}
variable {c : Fin (d+1) → constants l} {v w : ℤ}
variable {x y : U u} {t : Track u N}
variable {s : Series u N}

lemma Break.past (z : Break s p b c) (h : Center s p 5)
    (g : (s.track (h.up (by decide : 5≤6))).Full l) : False := by
  have f := z.center h
  obtain ⟨v,e,r⟩ := two (z.fails f) d
  have k : Small u N plain b := s.distance (z.2.mono fun _ m => m.1.le)
  have a := restore (B:=(s.track f).upper v l) (A:=s.A) (p:=p) (c:=c) z.1 k
    (z.2.mono fun _ m j t => (m.2.2 j t).1) (by omega : v<0) (fun i => (r i).1) 0
  have q := restore (B:=(s.track f).upper v l) (A:=s.Q) (p:=p) (c:=c) z.1 k
    (z.2.mono fun _ m j t => (m.2.2 j t).2) (by omega : v<0) (fun i => (r i).2)
  apply three (x:=pair u ((s.track f).A v) ((s.track f).Q v)) (g.ai ((d+1:ℕ):ℤ))
  intro i
  fin_cases i
  · simp only [Nat.cast_zero,add_zero] at a
    exact a
  · have m := q 0
    simp only [Nat.cast_zero,add_zero] at m
    exact m
  exact q 1

theorem no_full (h : Center s p 5) (l : Tendsto N u atTop) :
    ¬(s.track (h.up (by decide : 5≤6))).Full l := by
  intro g
  obtain ⟨d,c,m⟩ := initial _ g
  obtain ⟨b,k,w⟩ := first_after m (breaks h c)
  exact Break.past (show Break s p b c from ⟨k,w⟩) h g

#print axioms Break.past
#print axioms no_full
end
end SigmaRewind
