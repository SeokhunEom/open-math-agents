import SigmaReachObservation

/-! Whenever a position belongs to the initial relative closure, the next one does too. -/

namespace SigmaReach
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
open SigmaPackBox (Low Fit width controlled)
variable {B K : ℕ → ℕ} {I J : Type} {Z : I → U u}


open SigmaProbes
open SigmaCorrespondence (Step)
open SigmaRewind (Series Middle Center)
open SigmaForecast (point state Duo Vec readAt Law InBox Tested Source Rigid Program)
open SigmaSharp (belongs)
variable {s : Series u N} {G H : ℕ → ℕ}

abbrev planeAt (s : Series u N) (p b : ℕ → ℕ) (l : Tendsto N u atTop) :=
  belongs l (observe s.A p b) (observe s.Q p b)

abbrev ground (s : Series u N) (p : ℕ → ℕ) (l : Tendsto N u atTop) :=
  planeAt s p 0 l

def Held (s : Series u N) (p : ℕ → ℕ) (l : Tendsto N u atTop) (b : ℕ → ℕ) :=
  (row s p b).1∈ground s p l ∧ (row s p b).2∈ground s p l

lemma initial (s : Series u N) (p : ℕ → ℕ) (l : Tendsto N u atTop) : Held s p l 0 :=
  ⟨SigmaSharp.source_mem l _ _ true,SigmaSharp.source_mem l _ _ false⟩

lemma Held.subset (a : Held s p l b) : planeAt s p b l≤ground s p l := by
  unfold ground planeAt belongs
  conv_rhs => rw [←acl_acl]
  apply acl_mono
  refine adjoin_le_iff.mpr ?_
  rintro _ ⟨i,rfl⟩
  cases i
  · exact a.2
  exact a.1

lemma Held.succ (a : Held s p l b) (st : Stage s p) (eb : Early u N b) :
    Held s p l (b+1) := by
  have e : planeAt s p (b+1) l=planeAt s p b l := by
    simpa only [Track.surface,Series.track,zero_add,startAt,nextAt] using! (st.plane l eb).exchange 0
  have h := e.le.trans a.subset
  exact ⟨h (SigmaSharp.source_mem l _ _ true),h (SigmaSharp.source_mem l _ _ false)⟩

#print axioms initial
#print axioms Held.subset
#print axioms Held.succ
end
end SigmaReach
