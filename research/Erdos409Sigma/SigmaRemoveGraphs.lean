import SigmaRemoveMark

/-! A dependent pair with unlisted minimum marks a quartic on a uniformly short list. -/

namespace SigmaRemove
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
open SigmaRewind (Series Center Middle)
variable {s : Series u N}
open SigmaTurning (Frame total)
open SigmaRigidPaths (Matches)
variable {h : ℕ} {L : Finset (ℕ → Frame)} {T Y : ℕ → ℕ} {K : ℕ → ℕ}

lemma graph (t : Track u N) (v : ℤ) (l : Tendsto N u atTop) (d : ¬t.pure l v)
    (f : ¬Small u N plain (t.lowest v)) :
    ∃ L : ℕ → Finset (ℕ → Frame),(∀ᶠ n in atTop,(L n).card^480≤n) ∧
      ∀ᶠ i in u,SigmaRigidPaths.Seen (N i) 3 (L (N i)) (suffix t.Q v i) (suffix t.A v i) := by
  obtain ⟨k,b⟩ := SigmaTrack3.not_short f
  let h := k+160
  have x (A : ℤ → ℕ → ℕ) : atIndex (suffix A v) 0=A v := by funext i;simp [atIndex,suffix]
  have g : SigmaCofactor.Marked u N (atIndex (suffix t.Q v) 0) (atIndex (suffix t.A v) 0) (12*h) :=
    by rw [x,x];exact SigmaTrack3.Track.marked l d (12*h)
  rcases SigmaTrack3.packet l (by dsimp [h];omega : 5≤h) le_rfl g (t.pairs v) (t.run v 3)
    with a|⟨Z,c,p⟩
  · exfalso
    apply b
    have q := SigmaShortRank.down (k:=k) a (by dsimp [h];omega)
    simpa only [suffix,Nat.cast_zero,add_zero] using! q
  obtain ⟨L,m,j⟩ := SigmaShortRank.down (k:=480) c (by dsimp [h];omega)
  refine ⟨L,m,?_⟩
  filter_upwards [j,p] with i r t
  exact ⟨_,r,t⟩

#print axioms graph
end
end SigmaRemove
