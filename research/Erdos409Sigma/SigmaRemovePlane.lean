import SigmaRemoveValues
import SigmaRemoveExclude

/-! Only the two-dimensional case survives all fixed signed shifts in the central range. -/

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

lemma independent (l : Tendsto N u atTop) (r : Enough s) (h : Center s p 6) (v : ℤ) :
    (s.track h).pure l v := by
  by_contra d
  have a (w : ℤ) (e : v≤w) : Small u N plain ((s.track h).lowest w) := by
    by_contra f
    obtain ⟨W,b,y⟩ := values _ w l (SigmaTrack3.Track.drop l d e) f
    exact exclude l r h w b y
  exact (s.track h).no_three v l (a _ le_rfl) (a _ (by omega)) (a _ (by omega))

theorem plane (l : Tendsto N u atTop) (r : Enough s) (h : Middle s p) :
    (s.track h.center).Plane l :=
  ⟨independent l r h.center,h.dep l⟩

#print axioms independent
#print axioms plane
end
end SigmaRemove
